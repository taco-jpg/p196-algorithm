#!/usr/bin/env python3
"""Bound source-only preparation for Phase11, Carry05 and SixthProfile02, three modules and ten endpoints over actual622.
Restores the original accepted input; native-result dispatch is separately source-reviewed.
No intake main, compiler/checker, predicate, query, data generation or accepted-source replay.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-phase-eleven-alpha05-source-prepare01"
WORKFLOW = ".github/workflows/research-e8-phase-eleven-alpha05-source-prepare01.yml"
SCHEMA = "e8-phase-eleven-carry-sixth-hosted-source-prepare-plan-v1"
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
C11 = "research/ci/e8_phase_eleven_alpha05_source_prepare01_v1"
ACCEPTED = {
    "pairs": 622,
    "source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
    "intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3",
    "modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0"
}
STATIC_INPUTS = {
    "path": "research/ci/e8_phase_eleven_alpha05_source_prepare01_v1/STATIC_FILES.json",
    "sha256": "4216c139e0bbac981a4f2b2a2e7f502bc67ae9327395504ceaffa2ae72ae2957",
    "bytes": 16860
}
INPUT_CHECKPOINT = "research/checkpoints/e8-phase-eleven-alpha05-source-prepare01"
STAGING = {
    "input_checkpoint_prefix": "research/checkpoints/e8-phase-eleven-alpha05-source-prepare01",
    "static_inputs": {
        "path": "research/ci/e8_phase_eleven_alpha05_source_prepare01_v1/STATIC_FILES.json",
        "sha256": "4216c139e0bbac981a4f2b2a2e7f502bc67ae9327395504ceaffa2ae72ae2957",
        "bytes": 16860
    },
    "source_branch": "e8-native-source/e8-phase-eleven-carry-sixth-alpha05",
    "source_plan_path": "research/ci/e8_prefix_certificate_recovery/phase_eleven_carry_sixth_alpha05_source_pins.json",
    "proof_plan": {
        "path": "research/checkpoints/e8-phase-eleven-alpha05-source-prepare01/bundle/proof_plan.json",
        "sha256": "0474c6b7d5b8b0712f48e5ac0eb9281e56744a11f032a1bb913c12b67f6e0e43",
        "bytes": 365307
    },
    "evidence_copies": [
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/packets/PhaseEleven02.SOURCE_PACKET.json",
            "sha256": "fd7e7105ed2f6c46c5190ea169aecb9f86f14df79b9f5798baabfe33a4a96586",
            "bytes": 8496,
            "bundle_path": "packets/PhaseEleven02.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/packets/Carry.SOURCE_PACKET.json",
            "sha256": "932855e878cd2ad05f9b77836302a7d41e282b8e0f2d2a9c8ea0d03fbf58ef8b",
            "bytes": 6592,
            "bundle_path": "packets/Carry.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/contracts/PhaseEleven02.json",
            "sha256": "23d0abc2e53e0d2877fd30b8eeaa45bf4cf9380cd72346bdd0af7b1ad3abecc8",
            "bytes": 4984,
            "bundle_path": "contracts/PhaseEleven02.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/contracts/Carry.json",
            "sha256": "18a7b69aede46194b3da5f4a8ea5bc1f62f6e538a46eb9c1720a75c336a57c27",
            "bytes": 7794,
            "bundle_path": "contracts/Carry.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/inverses/PhaseEleven.json",
            "sha256": "2acf3828aeb80018ed4b0631f973d6957de5f8c5be76e226e25a59a5901ff3e9",
            "bytes": 44345,
            "bundle_path": "inverses/PhaseEleven.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/inverses/Carry.json",
            "sha256": "aee62aa207539e3bc3aac9b6efff4e4c151db18235a925b85959f9bda4c303dd",
            "bytes": 93065,
            "bundle_path": "inverses/Carry.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/api/PhaseEleven.json",
            "sha256": "6c798de7709077463d9acf60c8ba40ab7c3f2dd09d04d2e868f6a765076ad24e",
            "bytes": 43910,
            "bundle_path": "api/PhaseEleven.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/api/Carry.json",
            "sha256": "bc43da8fb26081b530b3ee80ca529fb7b8b8041b668de5c81c281819702904e3",
            "bytes": 69572,
            "bundle_path": "api/Carry.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/dependencies/PhaseEleven02.ACCEPTED_DEPENDENCIES.json",
            "sha256": "71efc0b1f1a76ba91357d4c7d41dd5ccafc67466bff6e62cacdad997c82a9d1e",
            "bytes": 149126,
            "bundle_path": "dependencies/PhaseEleven02.ACCEPTED_DEPENDENCIES.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/dependencies/Carry.ACCEPTED_DEPENDENCIES.json",
            "sha256": "8619c8516f4aa3433ef6ea62ab901424bde25e6ffd828fed16c37ad043ea78a5",
            "bytes": 147065,
            "bundle_path": "dependencies/Carry.ACCEPTED_DEPENDENCIES.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/PhaseEleven.original.lean",
            "sha256": "aa491c1815b8cdb9495a56aae49603c08655e0727380fe6a886bf1d29bba0309",
            "bytes": 38139,
            "bundle_path": "history/PhaseEleven.original.lean"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/Carry.original.lean",
            "sha256": "10e444e03a2f5f617e31997a90c8adcd76ae0cb49e8d9d991bf1e1b486bc7528",
            "bytes": 80477,
            "bundle_path": "history/Carry.original.lean"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/packets/PhaseEleven.SOURCE_PACKET.json",
            "sha256": "2b93c0b9cd14db977d78e4315c6463fd087e50c263386be6622d9da779381e3f",
            "bytes": 5651,
            "bundle_path": "packets/PhaseEleven.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/Carry.original.SOURCE_PACKET.json",
            "sha256": "be182c67d563069b0bd29eb15f5732cdb0c1f61b4edb15897760c58b048b2c2f",
            "bytes": 11159,
            "bundle_path": "history/Carry.original.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/PhaseEleven.frontier_audit.json",
            "sha256": "9b56883b15970c6aa0a82d3b73d82143b90c1ba35fc58a48b45f4af47b3487d9",
            "bytes": 39633,
            "bundle_path": "reviews/PhaseEleven.frontier_audit.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/Carry.original_math_peer.json",
            "sha256": "bae2ae2d4acc122cb898bef5ce922b45e6b1c11f383379c0acb6f0a2b1f07c12",
            "bytes": 26164,
            "bundle_path": "reviews/Carry.original_math_peer.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/actual_binding/ACTUAL_FIXED622_BINDING.json",
            "sha256": "260fb15e18adef8cf9ce7d95e1a3dc43ca4e595346e3b0ca16f6af253f6bb5dd",
            "bytes": 10968,
            "bundle_path": "actual_binding/ACTUAL_FIXED622_BINDING.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/dependencies/COMPLETE_ORIGINAL102.json",
            "sha256": "05cd2c180d3b369750d1ec7f7d1877d12608cf8400784dcd6bc137401c33b3b3",
            "bytes": 174451,
            "bundle_path": "dependencies/COMPLETE_ORIGINAL102.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/fixed_input/SOURCE_PACKET.fixed622.json",
            "sha256": "cf512a0a70089c9910fba4dbf775b5e14f9c482e810eae741dae7e5774121610",
            "bytes": 12568,
            "bundle_path": "fixed_input/SOURCE_PACKET.fixed622.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/fixed_input/SOURCE_REVIEW.fixed622.json",
            "sha256": "04517f0202943d2add3139a4d16f67b53ff4fa5c15527fab0679dc6a1b301514",
            "bytes": 12404,
            "bundle_path": "fixed_input/SOURCE_REVIEW.fixed622.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/packets/after622.SOURCE_PACKET.json",
            "sha256": "a8fe120f912c25ac89b0158dd8e8f626db57373a1b1d09540090127dd9a3a4f1",
            "bytes": 5980,
            "bundle_path": "packets/after622.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/packets/fixed622_native_dispatch.SOURCE_PACKET.json",
            "sha256": "62307124a26c3031869e97fcb440aaef5a8246ce9db4aec25cfeef6d290cb34b",
            "bytes": 16598,
            "bundle_path": "packets/fixed622_native_dispatch.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/after622.source_peer.json",
            "sha256": "efe08e5c41f1e1211374a239e32d90cb0b82c0d46435bae30e29c535c3555c29",
            "bytes": 8274,
            "bundle_path": "reviews/after622.source_peer.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/fixed622_native_dispatch.root.json",
            "sha256": "a684147fc0cd015221da05289d3704c6dd658729bb840e052f25183fd41b6e8a",
            "bytes": 5956,
            "bundle_path": "reviews/fixed622_native_dispatch.root.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/specification/FIXED622_NATIVE_DISPATCH.json",
            "sha256": "aec88b8428fbd5bb427c2fe3de641688325e515d0826cef7f51b5d2ccadd2364",
            "bytes": 5267,
            "bundle_path": "specification/FIXED622_NATIVE_DISPATCH.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/contracts/PhaseEleven.json",
            "sha256": "329f9c5c1261cd01b1681183ef38a274e2c6a3dd3447da342f57a5e3c0b07ab7",
            "bytes": 6224,
            "bundle_path": "contracts/PhaseEleven.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/dependencies/PhaseEleven.ACCEPTED_DEPENDENCIES.json",
            "sha256": "4aa38cf4c05e3b3447caa78cbfbd381c959df3909f20558a6fa45a08ef5ceaa2",
            "bytes": 145003,
            "bundle_path": "dependencies/PhaseEleven.ACCEPTED_DEPENDENCIES.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/normalization.periodic.json",
            "sha256": "7d630b8bae2016039b0c5c144247805554db8ecb59220e9af300671675a979f0",
            "bytes": 22127,
            "bundle_path": "reviews/normalization.periodic.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/specification/PHASE_ELEVEN_CARRY_TARGET_DESCRIPTOR.json",
            "sha256": "eae44f8ac42a4207f23adc4538ee93c7572cf9662d91ee113521aa50f18fd9d6",
            "bytes": 195166,
            "bundle_path": "specification/PHASE_ELEVEN_CARRY_TARGET_DESCRIPTOR.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/Carry04.lean",
            "sha256": "f7e3ce41bce8e323cf62a0be3561bfa02b0922a045ba1ee0b11c4b52af6a0607",
            "bytes": 87299,
            "bundle_path": "history/Carry04.lean"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/packets/Carry05.SOURCE_PACKET.json",
            "sha256": "b7e77124bf0a1a16391ebaaac984e85c9c132d312f6f321b0c47c7eb5ac33fd7",
            "bytes": 11991,
            "bundle_path": "packets/Carry05.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/contracts/Carry05.json",
            "sha256": "169869d5a716bc3dfa5c93b40c6ff94c91d08c2a68d0c851aba01447679ce917",
            "bytes": 3113,
            "bundle_path": "contracts/Carry05.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/inverses/Carry05.json",
            "sha256": "c1c9111b661dc8854291bfe68aac28be028a6c4851292936510911904e1070fe",
            "bytes": 6118,
            "bundle_path": "inverses/Carry05.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/api/Carry05.json",
            "sha256": "8f3b939140a0736232e8017275bda5a3aca404c54953eb326fe00025dbe019d1",
            "bytes": 15536,
            "bundle_path": "api/Carry05.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/dependencies/Carry05.ACCEPTED_DEPENDENCIES.json",
            "sha256": "d53c731837968bc32804b991f1d88e781542b21597771e25d3a81697f792809f",
            "bytes": 147273,
            "bundle_path": "dependencies/Carry05.ACCEPTED_DEPENDENCIES.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/Carry05.frontier_audit.json",
            "sha256": "d642260e35738851bf2a392f4161473fb5fb2426f7b17d4943b1e02e75d2f07d",
            "bytes": 22486,
            "bundle_path": "reviews/Carry05.frontier_audit.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/packets/Sixth02.SOURCE_PACKET.json",
            "sha256": "0976f1c263df1f80a6bc15ad8a723e332c379215861103e1110ba21b27eef354",
            "bytes": 12807,
            "bundle_path": "packets/Sixth02.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/contracts/Sixth02.json",
            "sha256": "7ba06e2600e1f815570193206b06a46e55ead885b581e9a1299c512815a57f7a",
            "bytes": 5607,
            "bundle_path": "contracts/Sixth02.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/inverses/Sixth02.json",
            "sha256": "a6bdefa1fa72b2b15b6946d69c1638a2dca9e8754cead82788f3700c421af08f",
            "bytes": 2491,
            "bundle_path": "inverses/Sixth02.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/api/Sixth02.json",
            "sha256": "8dc1eb09bba10f58d55df4f72b73aa0766a7ceea076224fd297e28b7cf54f19f",
            "bytes": 33319,
            "bundle_path": "api/Sixth02.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/dependencies/Sixth02.ACCEPTED_DEPENDENCIES.json",
            "sha256": "c52986975447127a0f996cc5d561dc5c960580d55c3f8569b1d0379c47aecc26",
            "bytes": 149268,
            "bundle_path": "dependencies/Sixth02.ACCEPTED_DEPENDENCIES.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/Sixth02.frontier_audit.json",
            "sha256": "2191bba2629e5e136e4a43115fc8b0eafbf070827756fd96ae0726409a58a780",
            "bytes": 22555,
            "bundle_path": "reviews/Sixth02.frontier_audit.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/Sixth.original_root_peer.json",
            "sha256": "7106a3f5a9db3fe82a97cf9ee989527bbd09bab9f4a2a0ad81f0cfdcd8ca93da",
            "bytes": 9444,
            "bundle_path": "reviews/Sixth.original_root_peer.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/Sixth01.lean",
            "sha256": "ce4c9727a88b7ed28e86ad7454ab44b4b83226bf64eb4740e9827572ce6f36d4",
            "bytes": 19602,
            "bundle_path": "history/Sixth01.lean"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/Sixth01.SOURCE_PACKET.json",
            "sha256": "17355ec4bc2284e6ff0a63b34c3cbd3e8bda7e7f8c3151732beda71824bb2c3c",
            "bytes": 12387,
            "bundle_path": "history/Sixth01.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/api/Lean419Classical.lean",
            "sha256": "850a3be386c6000ebd2c61814ce1ef3bd973ed3da312283b5d77645c9ae5e1ef",
            "bytes": 9051,
            "bundle_path": "api/Lean419Classical.lean"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/PhaseEleven02.failed.lean",
            "sha256": "d31b0d877157883a52c4a0eb174403670427c11548d79c5e51a28bf313087070",
            "bytes": 41240,
            "bundle_path": "history/PhaseEleven02.failed.lean"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/packets/PhaseEleven03.SOURCE_PACKET.json",
            "sha256": "f043d5c747350e704351f470ead78d27ff3fe5cbe6b11e525084f02eebf6c5d4",
            "bytes": 10561,
            "bundle_path": "packets/PhaseEleven03.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/contracts/PhaseEleven03.json",
            "sha256": "ef1a88eba542b078f225becb4485d0330fcba702a25185229a7a0367b631f21b",
            "bytes": 4971,
            "bundle_path": "contracts/PhaseEleven03.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/inverses/PhaseEleven03.json",
            "sha256": "b89cbd7014fa35c88d91f309b0ad726949e70b1f606a50c5e5b9bc8f6e8f80e7",
            "bytes": 38897,
            "bundle_path": "inverses/PhaseEleven03.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/api/PhaseEleven03.json",
            "sha256": "6ab3c5d94ed54e7369235daf114776529943b158af0959a2b44899ce615f2689",
            "bytes": 58940,
            "bundle_path": "api/PhaseEleven03.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/dependencies/PhaseEleven03.ACCEPTED_DEPENDENCIES.json",
            "sha256": "d00e18550afde0717e2095da65f48cf38ca7da67b1d54d65a092a2f61489cfd6",
            "bytes": 149139,
            "bundle_path": "dependencies/PhaseEleven03.ACCEPTED_DEPENDENCIES.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/PhaseEleven03.periodic.json",
            "sha256": "e7dc2b8f11b115e3bc7f55015c2ebc9e9b8467b76b094aeb63f77cb2b52a1ee7",
            "bytes": 16188,
            "bundle_path": "reviews/PhaseEleven03.periodic.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/PhaseEleven03.failed.lean",
            "sha256": "970f570f9c035f9913d70c6d64dd73efe019f24b30d7d2eb558fc52e112f99fc",
            "bytes": 56982,
            "bundle_path": "history/PhaseEleven03.failed.lean"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/packets/PhaseEleven04.SOURCE_PACKET.json",
            "sha256": "013395883758441170f3ee4ee07e602c25d57a57fccf7f503a0b7dc672f25217",
            "bytes": 11167,
            "bundle_path": "packets/PhaseEleven04.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/contracts/PhaseEleven04.json",
            "sha256": "f121f7a59899a26cf8ed9121922794e956205849e76f26a1c1c8a670667f2540",
            "bytes": 3919,
            "bundle_path": "contracts/PhaseEleven04.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/inverses/PhaseEleven04.json",
            "sha256": "644f5dcbd2997c84343dc4cf5b0fa8d4332693921d02433024e467918d9efd43",
            "bytes": 127678,
            "bundle_path": "inverses/PhaseEleven04.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/api/PhaseEleven04.json",
            "sha256": "9c4f5129aa2bec12b5fb81b92ff234383603e82e4dc79243598dd43ba49f44cb",
            "bytes": 49587,
            "bundle_path": "api/PhaseEleven04.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/dependencies/PhaseEleven04.ACCEPTED_DEPENDENCIES.json",
            "sha256": "4c1518c6bcf9504adbbc1aecad7596321c4a7d7bb30f8ead8fd55a7fc8e0534a",
            "bytes": 149139,
            "bundle_path": "dependencies/PhaseEleven04.ACCEPTED_DEPENDENCIES.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/PhaseEleven04.root.json",
            "sha256": "a4eec905db1f31038a9332f5ab03b483034eafb3665d1b2db1a8b6eb8d261d06",
            "bytes": 8015,
            "bundle_path": "reviews/PhaseEleven04.root.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/PhaseEleven03.OOM_CONTEXT.json",
            "sha256": "5258b8af8d256aa31d1d3adf35f37b11c0644bf35e09f082c2722ad4e2c6a781",
            "bytes": 1409,
            "bundle_path": "history/PhaseEleven03.OOM_CONTEXT.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/assessment/PhaseEleven04.json",
            "sha256": "a53cafa73dadfb51cfb59594c074775e7ed88602a9c4804c7c61ba0649ae9da3",
            "bytes": 5671,
            "bundle_path": "assessment/PhaseEleven04.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/PhaseEleven04.failed.lean",
            "sha256": "8c4453e020de22265fc1b513e5a6cc6985c816b9c651c87907a7fcc642023386",
            "bytes": 62034,
            "bundle_path": "history/PhaseEleven04.failed.lean"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/packets/PhaseEleven05.SOURCE_PACKET.json",
            "sha256": "edf5ded3340cb7019f5ab30b19c4327cbe00bb3e507abae493acaa5aa008e531",
            "bytes": 11925,
            "bundle_path": "packets/PhaseEleven05.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/contracts/PhaseEleven05.json",
            "sha256": "40ab0c00ccd6a0d789e9c1b2bc819342b726b005661ec6d36aef9cbb62da96e2",
            "bytes": 3904,
            "bundle_path": "contracts/PhaseEleven05.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/inverses/PhaseEleven05.json",
            "sha256": "a5d9d1ef74f3bacf6eb2d9973b0f90a48ed7ef8f8c488a20bf636bfdfe3fac5d",
            "bytes": 22448,
            "bundle_path": "inverses/PhaseEleven05.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/api/PhaseEleven05.json",
            "sha256": "b485a13062522359f2b2dbd3815f44c75ea0da207804042e9957bad41eb81c1d",
            "bytes": 103659,
            "bundle_path": "api/PhaseEleven05.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/dependencies/PhaseEleven05.ACCEPTED_DEPENDENCIES.json",
            "sha256": "28e93e83c93c3c70f41f0dae7ac938e802d7bbd1ea4bb115ef4cd6e29284decd",
            "bytes": 149138,
            "bundle_path": "dependencies/PhaseEleven05.ACCEPTED_DEPENDENCIES.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/inverses/PhaseEleven05.dependencies.json",
            "sha256": "76af02638c36522fe7f117d9fe125a1b386115e9110105ca8d332e8c22f86f31",
            "bytes": 1422,
            "bundle_path": "inverses/PhaseEleven05.dependencies.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/PhaseEleven05.root.json",
            "sha256": "bbbf8f9ce60c3106f28f99614502d0b4e6dbd9db229d0d67890adaf17173a453",
            "bytes": 10005,
            "bundle_path": "reviews/PhaseEleven05.root.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/PhaseEleven04.OOM_CONTEXT.json",
            "sha256": "18bb35a4a791cbfb95451403ba7f3cbc3d7d986c71bc1990912539304fc40476",
            "bytes": 1987,
            "bundle_path": "history/PhaseEleven04.OOM_CONTEXT.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/assessment/PhaseEleven05.json",
            "sha256": "552ad7824ef09a4fdd6e7c44fb3a8a403297c92d740a24646da2d3ffd6973ce9",
            "bytes": 16504,
            "bundle_path": "assessment/PhaseEleven05.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/PhaseEleven05.failed.lean",
            "sha256": "d2bf65425d4370d7b77950d88cf1407a4b5dd0837b259a8874c0a60876218e23",
            "bytes": 74073,
            "bundle_path": "history/PhaseEleven05.failed.lean"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/packets/PhaseEleven.alpha05.SOURCE_PACKET.json",
            "sha256": "3a89a5ef97f070399fd10e05051c523595cfa870c1521de7a2cc8c357a924df5",
            "bytes": 10641,
            "bundle_path": "packets/PhaseEleven.alpha05.SOURCE_PACKET.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/contracts/PhaseEleven.alpha05.json",
            "sha256": "ccdac4f1c5d37f8dea26cbbd8d2b53ff6139485fa97d0503c034f5f3ecff7175",
            "bytes": 3379,
            "bundle_path": "contracts/PhaseEleven.alpha05.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/inverses/PhaseEleven.alpha05.json",
            "sha256": "0d11bcc55f7ea31acef0e54806be3bc2e68117d168f86e6e46d2d754c9eb299e",
            "bytes": 21018,
            "bundle_path": "inverses/PhaseEleven.alpha05.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/api/PhaseEleven.alpha05.json",
            "sha256": "88c8630db7f15e4bcf0ef114e27cdb9a1424d8631e1fd326c943391c10a194fb",
            "bytes": 165537,
            "bundle_path": "api/PhaseEleven.alpha05.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/dependencies/PhaseEleven.alpha05.ACCEPTED_DEPENDENCIES.json",
            "sha256": "5126abed81616b2cd3be0b8412acc189df5aa952b05e6f18be493cb8695cd29e",
            "bytes": 149133,
            "bundle_path": "dependencies/PhaseEleven.alpha05.ACCEPTED_DEPENDENCIES.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/inverses/PhaseEleven.alpha05.dependencies.json",
            "sha256": "8ace45098ec645590ce0b2f953a841fa8c623557ccb8a78ef98e65806a96bf04",
            "bytes": 1356,
            "bundle_path": "inverses/PhaseEleven.alpha05.dependencies.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/diagnostics/PhaseEleven.alpha05.mapping.json",
            "sha256": "8bb6bba9329b3dee9a2539c21f35f9b240717d7f2f7b9e4becceb2a2d2c14a5d",
            "bytes": 30163,
            "bundle_path": "diagnostics/PhaseEleven.alpha05.mapping.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/PhaseEleven.native04.FAILURE_CONTEXT.json",
            "sha256": "18c76d085ca974c8eb6aa4ad5fa0acdd017a8d7c50f5700be523a70e42f040a2",
            "bytes": 2766,
            "bundle_path": "history/PhaseEleven.native04.FAILURE_CONTEXT.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/history/PhaseEleven.native04.strict-build-0.log",
            "sha256": "945b0692f811e47f74197a29439b24f3a63db449cd2d368435e0053425e5895a",
            "bytes": 14157,
            "bundle_path": "history/PhaseEleven.native04.strict-build-0.log"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/PhaseEleven.alpha05.spatial.json",
            "sha256": "5ca2d9dd22b2baf54b371f6caaf7a23bfcbc63fe9474de07c19e617148654bec",
            "bytes": 13330,
            "bundle_path": "reviews/PhaseEleven.alpha05.spatial.json"
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/reviews/PhaseEleven.alpha05.spatial.CHECKS.json",
            "sha256": "750daeb6ecf86206d384dbbb210ca9699eb3dae3873e72ed4c9d4b0a98c3d38a",
            "bytes": 258858,
            "bundle_path": "reviews/PhaseEleven.alpha05.spatial.CHECKS.json"
        }
    ],
    "actual_metadata": [
        {
            "filename": "source_pins.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/actual_accepted_input_source_pins.json",
            "sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
            "bytes": 6699
        },
        {
            "filename": "intake_receipt.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/actual_accepted_input_receipt.json",
            "sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3",
            "bytes": 3571
        },
        {
            "filename": "modules.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1/actual_accepted_input_modules.json",
            "sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0",
            "bytes": 1811540
        }
    ],
    "required_project_dependency_count": 102,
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
    "printed_endpoints": 10,
    "original_bundle_members": 88,
    "fresh_write_count": 98,
    "original_intake_main_invocations": 0,
    "tools_tree": "7a2212e642c70d6c13ef32511f0817390b646618",
    "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE",
    "source_modules": [
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseElevenTailRestriction.lean",
            "sha256": "4859805ab8489a05fd4b015dba57ed7c128ff4dcfb648b2eb556c15c368c0fac",
            "bytes": 74115,
            "imports": [
                "P196.NeutralNineCap.EightBulkLocalColumns",
                "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
                "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
            ],
            "endpoints": [
                "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eleven_tail_obstruction",
                "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_nine_fifth_last_not_two",
                "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eight_sixth_last_not_one_or_ten"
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
            "git_blob": "b0c35af58af18e8bf6a5e464c279b07ca7e276fb",
            "actual_acceptance": False,
            "intended_types": [
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eleven_tail_obstruction",
                    "source_header": "theorem returning_phase_eleven_tail_obstruction\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length)\n    (hb : capCell k R 11 3=5)\n    (hc : capCell k R 11 2=2)\n    (hd : capCell k R 11 1=5) :\n    capCell k R 11 4≠8 ∧ capCell k R 11 4≠9 :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_nine_fifth_last_not_two",
                    "source_header": "theorem returning_phase_nine_fifth_last_not_two\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 5≤(R 0).length)\n    (ha : capCell k R 9 4=6)\n    (hb : capCell k R 9 3=10)\n    (hc : capCell k R 9 2=10)\n    (hd : capCell k R 9 1=6) :\n    capCell k R 9 5≠2 :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eight_sixth_last_not_one_or_ten",
                    "source_header": "theorem returning_phase_eight_sixth_last_not_one_or_ten\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length)\n    (hz : capCell k R 8 5=1 ∨ capCell k R 8 5=10)\n    (hpair : capCell k R 8 4=capCell k R 8 3)\n    (ha : capCell k R 8 3=5 ∨ capCell k R 8 3=14)\n    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14)\n    (hd : capCell k R 8 1=10) :\n    capCell k R 8 6≠1 ∧ capCell k R 8 6≠10 :="
                }
            ],
            "required_project_dependency_count": 102,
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
                "P196.NeutralNineCap.EightBulkLocalColumns",
                "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
                "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
            ],
            "source_packet": {
                "git_blob": "8e355908c15e702770e1e8ef816eedeb5bf5975a",
                "sha256": "3a89a5ef97f070399fd10e05051c523595cfa870c1521de7a2cc8c357a924df5",
                "bytes": 10641
            },
            "declaration_endpoint_order": [
                "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eleven_tail_obstruction",
                "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_nine_fifth_last_not_two",
                "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eight_sixth_last_not_one_or_ten"
            ],
            "pending_internal_imports": []
        },
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseNineCarryRefinement.lean",
            "sha256": "8560eb243bdae7dff05d6880c24b0aa50ff994980633fc9b01c1f70beb626b74",
            "bytes": 87625,
            "imports": [
                "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction"
            ],
            "endpoints": [
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_late_twenty_restrictions",
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_late_twenty_relation",
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_head_bound",
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_value_restriction",
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_tail_obstruction",
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_carry_restriction"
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
            "git_blob": "029554367239603534f07c1882406fd03278c5d3",
            "actual_acceptance": False,
            "intended_types": [
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_late_twenty_restrictions",
                    "source_header": "theorem returning_phase_eleven_late_twenty_restrictions\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length)\n    (hc : capCell k R 11 2=2) (hd : capCell k R 11 1=5) :\n    (capCell k R 11 3=5 → capCell k R 11 4≠12) ∧\n    (capCell k R 11 3=6 →\n      (capCell k R 11 4=0 ∧ fourthLastLowAtEleven k R=0) ∨\n      (capCell k R 11 4=2 ∧ fourthLastLowAtEleven k R=0) ∨\n      (capCell k R 11 4=4 ∧ fourthLastLowAtEleven k R=1) ∨\n      (capCell k R 11 4=6 ∧ fourthLastLowAtEleven k R=1)) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_late_twenty_relation",
                    "source_header": "theorem returning_phase_nine_fifth_last_late_twenty_relation\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 5≤(R 0).length)\n    (ha : capCell k R 9 4=6)\n    (hb : capCell k R 9 3=10)\n    (hc : capCell k R 9 2=10)\n    (hd : capCell k R 9 1=6) :\n    (fifthLastLowAtNine k R=0 ∧\n      ((capCell k R 9 5≤9 ∧ capCell k R 9 5≠2 ∧\n        capCell k R 9 5≠4 ∧ capCell k R 9 5≠7) ∨ capCell k R 9 5=15)) ∨\n    (fifthLastLowAtNine k R=1 ∧\n      ((capCell k R 9 5≤10 ∧ capCell k R 9 5≠2 ∧\n        capCell k R 9 5≠6 ∧ capCell k R 9 5≠8) ∨ capCell k R 9 5=14)) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_head_bound",
                    "source_header": "theorem returning_phase_eleven_six_head_bound\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length)\n    (hb : capCell k R 11 3=6)\n    (hc : capCell k R 11 2=2)\n    (hd : capCell k R 11 1=5) :\n    capCell k R 11 4≤7 :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_value_restriction",
                    "source_header": "theorem returning_phase_nine_fifth_last_value_restriction\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 5≤(R 0).length)\n    (ha : capCell k R 9 4=6)\n    (hb : capCell k R 9 3=10)\n    (hc : capCell k R 9 2=10)\n    (hd : capCell k R 9 1=6) :\n    capCell k R 9 5≤15 ∧ capCell k R 9 5≠12 ∧ capCell k R 9 5≠13 ∧\n    (capCell k R 9 5=14 → fifthLastLowAtNine k R=1) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_tail_obstruction",
                    "source_header": "theorem returning_phase_eleven_six_tail_obstruction\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length)\n    (hb : capCell k R 11 3=6)\n    (hc : capCell k R 11 2=2)\n    (hd : capCell k R 11 1=5) :\n    capCell k R 11 4≠5 ∧ capCell k R 11 4≠8 :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_carry_restriction",
                    "source_header": "theorem returning_phase_nine_fifth_last_carry_restriction\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 5≤(R 0).length)\n    (ha : capCell k R 9 4=6)\n    (hb : capCell k R 9 3=10)\n    (hc : capCell k R 9 2=10)\n    (hd : capCell k R 9 1=6) :\n    (capCell k R 9 5=6 → fifthLastLowAtNine k R=0) ∧\n    (capCell k R 9 5=7 → fifthLastLowAtNine k R=1) ∧\n    (capCell k R 9 5=10 → fifthLastLowAtNine k R=1) ∧\n    (capCell k R 9 5=11 → fifthLastLowAtNine k R=0) :="
                }
            ],
            "required_project_dependency_count": 102,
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
                "P196.NeutralNineCap.EightBulkLocalColumns",
                "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
                "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
            ],
            "source_packet": {
                "git_blob": "f480d15338a998d284af3fbf0894e3c8ee879594",
                "sha256": "b7e77124bf0a1a16391ebaaac984e85c9c132d312f6f321b0c47c7eb5ac33fd7",
                "bytes": 11991
            },
            "declaration_endpoint_order": [
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_tail_obstruction",
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_carry_restriction",
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_head_bound",
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_value_restriction",
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_late_twenty_restrictions",
                "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_late_twenty_relation"
            ],
            "pending_internal_imports": [
                "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction"
            ]
        },
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseNineSixthProfile.lean",
            "sha256": "ed49ddf4a660d58ca09698ed5cbe8976667c0e2367548f2131438b8b45d8d455",
            "bytes": 19698,
            "imports": [
                "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
            ],
            "endpoints": [
                "NeutralNineCap.EightBulkPhaseNineSixthProfile.returning_phase_nine_upper_sixth_profile"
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
            "git_blob": "2770c3fcd05a0c40e27e5f008e7fb45f835fa6f0",
            "actual_acceptance": False,
            "intended_types": [
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseNineSixthProfile.returning_phase_nine_upper_sixth_profile",
                    "source_header": "theorem returning_phase_nine_upper_sixth_profile\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length)\n    (ha : capCell k R 9 4=6)\n    (hb : capCell k R 9 3=10)\n    (hc : capCell k R 9 2=10)\n    (hd : capCell k R 9 1=6) :\n    UpperSixthProfile\n      (capCell k R 9 5) (fifthLastLowAtNine k R)\n      (capCell k R 9 6) (sixthLastLowAtNine k R)\n      (sixthLastLowAtTen k R) (fifthLastLowAtEleven k R) :="
                }
            ],
            "required_project_dependency_count": 102,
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
                "P196.NeutralNineCap.EightBulkLocalColumns",
                "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
                "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
            ],
            "source_packet": {
                "git_blob": "557ab3d64748f002e5948cb801f6249e9dba6123",
                "sha256": "0976f1c263df1f80a6bc15ad8a723e332c379215861103e1110ba21b27eef354",
                "bytes": 12807
            },
            "declaration_endpoint_order": [
                "NeutralNineCap.EightBulkPhaseNineSixthProfile.returning_phase_nine_upper_sixth_profile"
            ],
            "pending_internal_imports": [
                "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
            ]
        }
    ],
    "target_order": [
        "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
        "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
        "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"
    ],
    "endpoint_counts": [
        3,
        6,
        1
    ],
    "same_cohort_imports": [
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
            "imports": [
                "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction"
            ]
        },
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",
            "imports": [
                "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
            ]
        }
    ],
    "closed_source_descriptor": {
        "path": "specification/PHASE_ELEVEN_CARRY_TARGET_DESCRIPTOR.json",
        "git_blob": "77e2e5bdd54e5b5bd47c35822f6b53884051af67",
        "sha256": "eae44f8ac42a4207f23adc4538ee93c7572cf9662d91ee113521aa50f18fd9d6",
        "bytes": 195166
    },
    "actual_binding_contract": {
        "path": "actual_binding/ACTUAL_FIXED622_BINDING.json",
        "git_blob": "79523a16805fa29ec2f6c085e555b3d7d0ed9f13",
        "sha256": "260fb15e18adef8cf9ce7d95e1a3dc43ca4e595346e3b0ca16f6af253f6bb5dd",
        "bytes": 10968
    },
    "per_source_project_dependency_counts": {
        "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction": 102,
        "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement": 102,
        "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile": 102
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
    "complete102_binding": {
        "path": "dependencies/COMPLETE_ORIGINAL102.json",
        "git_blob": "e89d2142473d9202818b6eb46eafc87a3afad300",
        "sha256": "05cd2c180d3b369750d1ec7f7d1877d12608cf8400784dcd6bc137401c33b3b3",
        "bytes": 174451
    },
    "mathematical_review": {
        "module": "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
        "path": "reviews/PhaseEleven.frontier_audit.json",
        "git_blob": "7e80dd3ee65e21ae8f687412981e93233efa3472",
        "sha256": "9b56883b15970c6aa0a82d3b73d82143b90c1ba35fc58a48b45f4af47b3487d9",
        "bytes": 39633,
        "schema": "e8-phase-eleven-tail-independent-source-review-v1",
        "status": "PASS_SOURCE_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
        "source": {
            "git_blob": "a2f1b906cde8aa4009b0c3dacbf08b9da9344109",
            "sha256": "aa491c1815b8cdb9495a56aae49603c08655e0727380fe6a886bf1d29bba0309",
            "bytes": 38139
        },
        "source_packet": {
            "git_blob": "d73e102c4ad9e1838117e325495ee8dc901e11b4",
            "sha256": "2b93c0b9cd14db977d78e4315c6463fd087e50c263386be6622d9da779381e3f",
            "bytes": 5651
        },
        "checks": {
            "git_blob": "dfde9d3c05f86d344f1df3ca533f2896d4b72566",
            "sha256": "e8a2c213d7c2b280df6f1336ca259df14c5e6cd63274e90a0a75597b7cb0695e",
            "bytes": 145321
        }
    },
    "carry_mathematical_review": {
        "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
        "path": "reviews/Carry.original_math_peer.json",
        "git_blob": "506f995e512d6bb27bf5ab92df557c9e352565fb",
        "sha256": "bae2ae2d4acc122cb898bef5ce922b45e6b1c11f383379c0acb6f0a2b1f07c12",
        "bytes": 26164,
        "schema": "e8-phase-nine-carry-refinement-source03-independent-review-v1",
        "status": "PASS_SOURCE_API_INSERTION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
        "source": {
            "git_blob": "39fe43d4babc23dc319ea2f1a57fb0181fe27295",
            "sha256": "10e444e03a2f5f617e31997a90c8adcd76ae0cb49e8d9d991bf1e1b486bc7528",
            "bytes": 80477
        },
        "source_packet": {
            "git_blob": "c235cc4d4bd9a6074086e002f11838baaa3a8b51",
            "sha256": "be182c67d563069b0bd29eb15f5732cdb0c1f61b4edb15897760c58b048b2c2f",
            "bytes": 11159
        },
        "checks": {
            "git_blob": "0be57e38c62d1c2c168baad90fbd6dd8f64842e8",
            "sha256": "00c27b158beb840804990622711bd579025584a9429e95d962f091934aac092e",
            "bytes": 457272
        },
        "reused_prior_reviews": {
            "source02": {
                "source": {
                    "git_blob": "7ba0eec1f928abdf76e3d0b0be5139bb5825867c",
                    "sha256": "edb4eb28d96348258cff4810f291778ab120063ec3f5b210546d8cfd412024e2",
                    "bytes": 48568
                },
                "packet": {
                    "git_blob": "243f71ef7da32cd7e4052b7d19b2945a7a4466c7",
                    "sha256": "bfcf28cfae26eabea7f9dead2aa6107aaf4b8b05725e69a768df2193fd332cf5",
                    "bytes": 9385
                },
                "report": {
                    "git_blob": "af667490970b8d35bbdf0e9a2b447120cc283a26",
                    "sha256": "5099879dbc44df7f5cda61cfbf34f85a53ec758859d0077564a34a7f50f6c7aa",
                    "bytes": 9848
                },
                "checks": {
                    "git_blob": "cf746ba52d02679d3bed2ae076a53f766d271b57",
                    "sha256": "5299adaad677676e5fe49437d139a340c786f74b7f57fe46beaea8a1bda321c3",
                    "bytes": 184360
                },
                "check_count": 544,
                "library_custody": {
                    "git_blob": "73b9572a77c78d5c7a23af391e3d258e4d1e61ab",
                    "sha256": "bb591c706c9315c04b051d58e39adf40b85ef7a23c8e363cacbf317de312380d",
                    "bytes": 4461
                },
                "library_page": "page_69304b068d6c8191bb89004e5d9ec4f1",
                "review_status": "PASS_SOURCE_API_INSERTION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
                "use": "Unchanged source02 proofs and original102-record closure; no duplicate mathematical review claimed."
            },
            "source01": {
                "report": {
                    "git_blob": "37d705d2a84f68004921d352ddef4c333c71cc75",
                    "sha256": "4ed6df163795e8d048cd41f382319208c70e4e4bb4dc7496897d9b5b6a81fcd2",
                    "bytes": 25378
                },
                "checks": {
                    "git_blob": "d52238b4a049545445e8be4953bb92c3f64680a1",
                    "sha256": "6eae002c477343c5012e6ac62ba4aedb051f065715b89f737d6e5434bbefd1a0",
                    "bytes": 271681
                },
                "check_count": 610,
                "use": "Earlier unchanged source01 proof authority, inherited through the source02 peer."
            }
        }
    },
    "normalization_sources": [
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
            "source": {
                "git_blob": "9188c37f67c681df973a4827f090f992bc60ca39",
                "sha256": "d31b0d877157883a52c4a0eb174403670427c11548d79c5e51a28bf313087070",
                "bytes": 41240
            },
            "original_source": {
                "git_blob": "a2f1b906cde8aa4009b0c3dacbf08b9da9344109",
                "sha256": "aa491c1815b8cdb9495a56aae49603c08655e0727380fe6a886bf1d29bba0309",
                "bytes": 38139
            },
            "packet_path": "packets/PhaseEleven02.SOURCE_PACKET.json",
            "contract_path": "contracts/PhaseEleven02.json",
            "inverse_path": "inverses/PhaseEleven.json",
            "api_path": "api/PhaseEleven.json",
            "dependencies_path": "dependencies/PhaseEleven02.ACCEPTED_DEPENDENCIES.json",
            "original_path": "history/PhaseEleven.original.lean",
            "endpoints": 3,
            "normalized_facts": 99,
            "physical_expressions": 3,
            "inverse_regions": 102,
            "packet_pin": {
                "git_blob": "732e482fca6b2c3f2b8e245f226de5aca09e2bb6",
                "sha256": "fd7e7105ed2f6c46c5190ea169aecb9f86f14df79b9f5798baabfe33a4a96586",
                "bytes": 8496
            },
            "contract_pin": {
                "git_blob": "cf02676442ff8638b96bd25ee7775feba7bec253",
                "sha256": "23d0abc2e53e0d2877fd30b8eeaa45bf4cf9380cd72346bdd0af7b1ad3abecc8",
                "bytes": 4984
            },
            "inverse_pin": {
                "git_blob": "d429ed8ffb46997e65b40157bb2d957a61ef363b",
                "sha256": "2acf3828aeb80018ed4b0631f973d6957de5f8c5be76e226e25a59a5901ff3e9",
                "bytes": 44345
            },
            "api_pin": {
                "git_blob": "102fcf13fd41916dc27c36c9cd33b2e271afe4da",
                "sha256": "6c798de7709077463d9acf60c8ba40ab7c3f2dd09d04d2e868f6a765076ad24e",
                "bytes": 43910
            },
            "dependencies_pin": {
                "git_blob": "d2290c8a9401c887b38023b0d1f053f54aa8546b",
                "sha256": "71efc0b1f1a76ba91357d4c7d41dd5ccafc67466bff6e62cacdad997c82a9d1e",
                "bytes": 149126
            }
        },
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
            "source": {
                "git_blob": "042a0959cbc49a1637f997eb24ea7f1738108b9f",
                "sha256": "f7e3ce41bce8e323cf62a0be3561bfa02b0922a045ba1ee0b11c4b52af6a0607",
                "bytes": 87299
            },
            "original_source": {
                "git_blob": "39fe43d4babc23dc319ea2f1a57fb0181fe27295",
                "sha256": "10e444e03a2f5f617e31997a90c8adcd76ae0cb49e8d9d991bf1e1b486bc7528",
                "bytes": 80477
            },
            "packet_path": "packets/Carry.SOURCE_PACKET.json",
            "contract_path": "contracts/Carry.json",
            "inverse_path": "inverses/Carry.json",
            "api_path": "api/Carry.json",
            "dependencies_path": "dependencies/Carry.ACCEPTED_DEPENDENCIES.json",
            "original_path": "history/Carry.original.lean",
            "endpoints": 6,
            "normalized_facts": 204,
            "physical_expressions": 9,
            "inverse_regions": 213,
            "packet_pin": {
                "git_blob": "3e1a14df1b54e458fa13e27f24d16721e74eaa33",
                "sha256": "932855e878cd2ad05f9b77836302a7d41e282b8e0f2d2a9c8ea0d03fbf58ef8b",
                "bytes": 6592
            },
            "contract_pin": {
                "git_blob": "56a256168066a112a278f33fee294b7f95bc778c",
                "sha256": "18a7b69aede46194b3da5f4a8ea5bc1f62f6e538a46eb9c1720a75c336a57c27",
                "bytes": 7794
            },
            "inverse_pin": {
                "git_blob": "d96b9ecba055e5a52d842402e87e8f5e59c947ed",
                "sha256": "aee62aa207539e3bc3aac9b6efff4e4c151db18235a925b85959f9bda4c303dd",
                "bytes": 93065
            },
            "api_pin": {
                "git_blob": "a35066c34699360637a3cb25889868d0de1aecff",
                "sha256": "bc43da8fb26081b530b3ee80ca529fb7b8b8041b668de5c81c281819702904e3",
                "bytes": 69572
            },
            "dependencies_pin": {
                "git_blob": "2acc957dff12b1497b01ed9ac94880cea50f04b8",
                "sha256": "8619c8516f4aa3433ef6ea62ab901424bde25e6ffd828fed16c37ad043ea78a5",
                "bytes": 147065
            }
        }
    ],
    "normalization_review": {
        "path": "reviews/normalization.periodic.json",
        "git_blob": "6ce1383c5c24dc6c1bed875bfce437fec4ec0ae7",
        "sha256": "7d630b8bae2016039b0c5c144247805554db8ecb59220e9af300671675a979f0",
        "bytes": 22127,
        "schema": "e8-phase-eleven-carry-normalization-independent-source-review-v1",
        "status": "PASS_SOURCE_API_NORMALIZATION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
        "subjects": [
            {
                "role": "PENDING_PROVIDER",
                "candidate": "4686e90456bf66368aa427cbb4f0f5b4d3fa547e",
                "tree": "9dec3d12661030c9e10b9d05a9bdc2c7df96d75a",
                "parent": "1c3bb19777bd11034057823d95d295a28112cbd1",
                "parent_tree": "66ed90be3a0b496d9654d18e87091b3a6eac0c82",
                "checkpoint": "research/checkpoints/e8-phase-eleven-tail-source02",
                "source_packet": {
                    "git_blob": "732e482fca6b2c3f2b8e245f226de5aca09e2bb6",
                    "sha256": "fd7e7105ed2f6c46c5190ea169aecb9f86f14df79b9f5798baabfe33a4a96586",
                    "bytes": 8496
                },
                "source": {
                    "module": "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
                    "path": "source/EightBulkPhaseElevenTailRestriction.lean",
                    "git_blob": "9188c37f67c681df973a4827f090f992bc60ca39",
                    "sha256": "d31b0d877157883a52c4a0eb174403670427c11548d79c5e51a28bf313087070",
                    "bytes": 41240
                },
                "author": {
                    "git_blob": "6658d061dc7f9ba4e057d2d822c230e0d4733b72",
                    "sha256": "37a676a3892e8d34781467b8b8b6c5ca1a8d8f026cbaaa2b1d538b5e57cb9a18",
                    "bytes": 10973
                }
            },
            {
                "role": "PENDING_CONSUMER",
                "candidate": "d6087da73c917599010fdac902a56b372c53457d",
                "tree": "8751350b2db3e1c6b542ec6b1edd03dfdbd9607f",
                "parent": "4ba80e4df3af965b799fdda39d678caad9c43a9b",
                "parent_tree": "ced64f8e8b7947b17f2fe2b2f3cee9144d5757c5",
                "checkpoint": "research/checkpoints/e8-phase-nine-carry-refinement-source04",
                "source_packet": {
                    "git_blob": "3e1a14df1b54e458fa13e27f24d16721e74eaa33",
                    "sha256": "932855e878cd2ad05f9b77836302a7d41e282b8e0f2d2a9c8ea0d03fbf58ef8b",
                    "bytes": 6592
                },
                "source": {
                    "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
                    "path": "source/EightBulkPhaseNineCarryRefinement.lean",
                    "git_blob": "042a0959cbc49a1637f997eb24ea7f1738108b9f",
                    "sha256": "f7e3ce41bce8e323cf62a0be3561bfa02b0922a045ba1ee0b11c4b52af6a0607",
                    "bytes": 87299
                },
                "author": {
                    "git_blob": "433e0a1cb1d277bef31097a3962082e78a254a42",
                    "sha256": "161a234046381a54357a67b75ec1d1a75f769bef9535ddc0728e6b3c21906a49",
                    "bytes": 10220
                }
            }
        ],
        "source_files": [
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
                "path": "source/EightBulkPhaseElevenTailRestriction.lean",
                "git_blob": "9188c37f67c681df973a4827f090f992bc60ca39",
                "sha256": "d31b0d877157883a52c4a0eb174403670427c11548d79c5e51a28bf313087070",
                "bytes": 41240
            },
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
                "path": "source/EightBulkPhaseNineCarryRefinement.lean",
                "git_blob": "042a0959cbc49a1637f997eb24ea7f1738108b9f",
                "sha256": "f7e3ce41bce8e323cf62a0be3561bfa02b0922a045ba1ee0b11c4b52af6a0607",
                "bytes": 87299
            }
        ],
        "source_packets": [
            {
                "git_blob": "732e482fca6b2c3f2b8e245f226de5aca09e2bb6",
                "sha256": "fd7e7105ed2f6c46c5190ea169aecb9f86f14df79b9f5798baabfe33a4a96586",
                "bytes": 8496
            },
            {
                "git_blob": "3e1a14df1b54e458fa13e27f24d16721e74eaa33",
                "sha256": "932855e878cd2ad05f9b77836302a7d41e282b8e0f2d2a9c8ea0d03fbf58ef8b",
                "bytes": 6592
            }
        ],
        "reused_prior_reviews": [
            {
                "role": "original provider mathematics and physical adapter",
                "git_blob": "7e80dd3ee65e21ae8f687412981e93233efa3472",
                "sha256": "9b56883b15970c6aa0a82d3b73d82143b90c1ba35fc58a48b45f4af47b3487d9",
                "bytes": 39633,
                "status": "PASS_SOURCE_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
                "checks": 298,
                "source": {
                    "module": "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
                    "path": "source/EightBulkPhaseElevenTailRestriction.lean",
                    "git_blob": "a2f1b906cde8aa4009b0c3dacbf08b9da9344109",
                    "sha256": "aa491c1815b8cdb9495a56aae49603c08655e0727380fe6a886bf1d29bba0309",
                    "bytes": 38139
                }
            },
            {
                "role": "original consumer source03 mathematics, actual19/20 insertion and custody",
                "git_blob": "506f995e512d6bb27bf5ab92df557c9e352565fb",
                "sha256": "bae2ae2d4acc122cb898bef5ce922b45e6b1c11f383379c0acb6f0a2b1f07c12",
                "bytes": 26164,
                "status": "PASS_SOURCE_API_INSERTION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
                "checks": 666,
                "source": {
                    "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
                    "path": "source/EightBulkPhaseNineCarryRefinement.lean",
                    "git_blob": "39fe43d4babc23dc319ea2f1a57fb0181fe27295",
                    "sha256": "10e444e03a2f5f617e31997a90c8adcd76ae0cb49e8d9d991bf1e1b486bc7528",
                    "bytes": 80477
                }
            }
        ],
        "source_derivation": [
            {
                "part": "phase11",
                "original": {
                    "git_blob": "a2f1b906cde8aa4009b0c3dacbf08b9da9344109",
                    "sha256": "aa491c1815b8cdb9495a56aae49603c08655e0727380fe6a886bf1d29bba0309",
                    "bytes": 38139
                },
                "current": {
                    "git_blob": "9188c37f67c681df973a4827f090f992bc60ca39",
                    "sha256": "d31b0d877157883a52c4a0eb174403670427c11548d79c5e51a28bf313087070",
                    "bytes": 41240
                },
                "regions": 102,
                "typed_regions": 99,
                "physical_regions": 3,
                "declaration_count": 9,
                "full_forward_exact": True,
                "full_inverse_exact": True
            },
            {
                "part": "carry",
                "original": {
                    "git_blob": "39fe43d4babc23dc319ea2f1a57fb0181fe27295",
                    "sha256": "10e444e03a2f5f617e31997a90c8adcd76ae0cb49e8d9d991bf1e1b486bc7528",
                    "bytes": 80477
                },
                "current": {
                    "git_blob": "042a0959cbc49a1637f997eb24ea7f1738108b9f",
                    "sha256": "f7e3ce41bce8e323cf62a0be3561bfa02b0922a045ba1ee0b11c4b52af6a0607",
                    "bytes": 87299
                },
                "regions": 213,
                "typed_regions": 204,
                "physical_regions": 9,
                "declaration_count": 12,
                "full_forward_exact": True,
                "full_inverse_exact": True
            }
        ],
        "checks": {
            "git_blob": "10d3d48bfe828c5dbd7858b50a0b8479a987ea37",
            "sha256": "81ba45cb1acc551f75ecad9cc0fefdcdf96ef6b0f3fe1c8b02fed8e6c64fc156",
            "bytes": 1433812
        },
        "check_count": 1482
    },
    "same_batch_predecessors_require_successful_strict_gates": True,
    "core_tactic_repairs": [
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
            "source": {
                "git_blob": "029554367239603534f07c1882406fd03278c5d3",
                "sha256": "8560eb243bdae7dff05d6880c24b0aa50ff994980633fc9b01c1f70beb626b74",
                "bytes": 87625
            },
            "original_source": {
                "git_blob": "042a0959cbc49a1637f997eb24ea7f1738108b9f",
                "sha256": "f7e3ce41bce8e323cf62a0be3561bfa02b0922a045ba1ee0b11c4b52af6a0607",
                "bytes": 87299
            },
            "original_path": "history/Carry04.lean",
            "sites": 10,
            "endpoints": 6,
            "packet_path": "packets/Carry05.SOURCE_PACKET.json",
            "contract_path": "contracts/Carry05.json",
            "inverse_path": "inverses/Carry05.json",
            "api_path": "api/Carry05.json",
            "dependency_path": "dependencies/Carry05.ACCEPTED_DEPENDENCIES.json",
            "review_path": "reviews/Carry05.frontier_audit.json",
            "packet_pin": {
                "git_blob": "f480d15338a998d284af3fbf0894e3c8ee879594",
                "sha256": "b7e77124bf0a1a16391ebaaac984e85c9c132d312f6f321b0c47c7eb5ac33fd7",
                "bytes": 11991
            },
            "contract_pin": {
                "git_blob": "c154e2aee12ab09b622ba34d172ad1bdbecd1c03",
                "sha256": "169869d5a716bc3dfa5c93b40c6ff94c91d08c2a68d0c851aba01447679ce917",
                "bytes": 3113
            },
            "inverse_pin": {
                "git_blob": "b2c3512c7884bf796cf38d9a429c24fb73175283",
                "sha256": "c1c9111b661dc8854291bfe68aac28be028a6c4851292936510911904e1070fe",
                "bytes": 6118
            },
            "api_pin": {
                "git_blob": "de0ff3ae0fa69796f54d24e42b7306328372d564",
                "sha256": "8f3b939140a0736232e8017275bda5a3aca404c54953eb326fe00025dbe019d1",
                "bytes": 15536
            },
            "dependency_pin": {
                "git_blob": "2a3bf5bb794a196f0b57422c78c713006f864b91",
                "sha256": "d53c731837968bc32804b991f1d88e781542b21597771e25d3a81697f792809f",
                "bytes": 147273
            },
            "review_pin": {
                "git_blob": "fde6efaa0b16d30ad73fea8542a54931ac995fb1",
                "sha256": "d642260e35738851bf2a392f4161473fb5fb2426f7b17d4943b1e02e75d2f07d",
                "bytes": 22486
            },
            "review_schema": "e8-phase-nine-carry05-independent-source-review-v1",
            "review_status": "PASS_SOURCE_API_CORE_TACTIC_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
            "review_checks": {
                "git_blob": "643dbc8d808f9aa082af771dae55109c445e8670",
                "sha256": "bc8a095bf0b702fa25a9e895ba4c06537d736e86bcd9c39397d0417ac3a618b2",
                "bytes": 355280,
                "count": 607,
                "groups": {
                    "full-source": 2,
                    "exact-inverse": 33,
                    "core-repair": 11,
                    "unchanged-blocks": 11,
                    "declarations": 17,
                    "public-API": 6,
                    "core-API": 3,
                    "API-spans": 20,
                    "dependencies": 108,
                    "actual-input": 102,
                    "Library-chunks": 74,
                    "Library-files": 17,
                    "Library-summary": 1,
                    "tree-preimages": 12,
                    "tree-unchanged": 171,
                    "tree-summary": 1,
                    "author-report-custody": 3,
                    "manual-core-type": 12,
                    "limitations": 1,
                    "subject": 2
                }
            },
            "packet_schema": "e8-phase-nine-carry05-source-packet-v1",
            "packet_status": "SOURCE_ONLY_UNCOMPILED_PENDING_NARROW_INDEPENDENT_PEER",
            "contract_schema": "e8-phase-nine-carry05-contract-v1",
            "contract_status": "SOURCE_ONLY_UNCOMPILED_PENDING_NARROW_INDEPENDENT_PEER",
            "inverse_schema": "e8-phase-nine-carry05-exact-source-inverse-v1",
            "inverse_status": "EXACT_TEXT_FORWARD_AND_INVERSE",
            "api_schema": "e8-phase-nine-carry05-core-contradiction-api-v1",
            "api_status": "SOURCE_API_REPAIR_ONLY_UNCOMPILED",
            "dependency_schema": "e8-phase-nine-carry05-source-dependencies-v1",
            "dependency_status": "SOURCE_ONLY_UNCOMPILED_CORE_PROOF_REPAIR"
        },
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",
            "source": {
                "git_blob": "2770c3fcd05a0c40e27e5f008e7fb45f835fa6f0",
                "sha256": "ed49ddf4a660d58ca09698ed5cbe8976667c0e2367548f2131438b8b45d8d455",
                "bytes": 19698
            },
            "original_source": {
                "git_blob": "087c6a051e78748b309cedc623f4ae1321883550",
                "sha256": "ce4c9727a88b7ed28e86ad7454ab44b4b83226bf64eb4740e9827572ce6f36d4",
                "bytes": 19602
            },
            "original_path": "history/Sixth01.lean",
            "sites": 3,
            "endpoints": 1,
            "packet_path": "packets/Sixth02.SOURCE_PACKET.json",
            "contract_path": "contracts/Sixth02.json",
            "inverse_path": "inverses/Sixth02.json",
            "api_path": "api/Sixth02.json",
            "dependency_path": "dependencies/Sixth02.ACCEPTED_DEPENDENCIES.json",
            "review_path": "reviews/Sixth02.frontier_audit.json",
            "packet_pin": {
                "git_blob": "557ab3d64748f002e5948cb801f6249e9dba6123",
                "sha256": "0976f1c263df1f80a6bc15ad8a723e332c379215861103e1110ba21b27eef354",
                "bytes": 12807
            },
            "contract_pin": {
                "git_blob": "57173c0817a22d69084b3a57f4c08e6b4928fbdd",
                "sha256": "7ba06e2600e1f815570193206b06a46e55ead885b581e9a1299c512815a57f7a",
                "bytes": 5607
            },
            "inverse_pin": {
                "git_blob": "3209fa7e1f1a6f9efa42ef463352a38feb5e42f4",
                "sha256": "a6bdefa1fa72b2b15b6946d69c1638a2dca9e8754cead82788f3700c421af08f",
                "bytes": 2491
            },
            "api_pin": {
                "git_blob": "76832e0cf108a8c2e101aa478da55b534d81a4a1",
                "sha256": "8dc1eb09bba10f58d55df4f72b73aa0766a7ceea076224fd297e28b7cf54f19f",
                "bytes": 33319
            },
            "dependency_pin": {
                "git_blob": "f306a70bf75fb43e461563edd5e6d3e5d8ee9e34",
                "sha256": "c52986975447127a0f996cc5d561dc5c960580d55c3f8569b1d0379c47aecc26",
                "bytes": 149268
            },
            "review_pin": {
                "git_blob": "984213b6cbad1452ee6c5477afe5bbccfc236b96",
                "sha256": "2191bba2629e5e136e4a43115fc8b0eafbf070827756fd96ae0726409a58a780",
                "bytes": 22555
            },
            "review_schema": "e8-phase-nine-sixth-profile-source02-independent-review-v1",
            "review_status": "PASS_SOURCE_API_CORE_TACTIC_REPAIR_PROVIDER_BINDING_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
            "review_checks": {
                "git_blob": "74c79eef6d3d467b792d3b65f3888e28a4e6d4f5",
                "sha256": "b179ac5233119068fdc22680cd6d2f1b95c111657490bc2a22dd711457a0c166",
                "bytes": 343992,
                "count": 555,
                "groups": {
                    "Library-chunks": 114,
                    "Library-files": 31,
                    "Library-summary": 1,
                    "exact-inverse": 12,
                    "core-repair": 4,
                    "declarations": 15,
                    "public-API": 1,
                    "core-API": 2,
                    "source-API": 60,
                    "dependencies": 110,
                    "manual-core-type": 3,
                    "prior-review": 1,
                    "author-custody": 3,
                    "accepted-API": 10,
                    "subject": 1,
                    "tree-preimages": 14,
                    "tree-unchanged": 172,
                    "tree-summary": 1
                }
            },
            "packet_schema": "e8-phase-nine-sixth-profile-source02-packet-v1",
            "packet_status": "SOURCE_ONLY_CORE_PROOF_REPAIR_UNCOMPILED_PENDING_INDEPENDENT_PEER",
            "contract_schema": "e8-phase-nine-sixth-profile-source02-contract-v1",
            "contract_status": "SOURCE_ONLY_CORE_PROOF_REPAIR_UNCOMPILED_PENDING_INDEPENDENT_PEER",
            "inverse_schema": "e8-phase-nine-sixth-profile-source02-exact-inverse-v1",
            "inverse_status": "EXACT_THREE_SITE_FORWARD_INVERSE",
            "api_schema": "e8-phase-nine-sixth-profile-source02-api-v1",
            "api_status": "SOURCE_API_STATIC_BINDING_ONLY_UNCOMPILED",
            "dependency_schema": "e8-phase-nine-sixth-profile-source02-dependencies-v1",
            "dependency_status": "SOURCE_ONLY_UNCOMPILED_WITH_TWO_PENDING_PROVIDERS"
        }
    ],
    "sixth_mathematical_review": {
        "path": "reviews/Sixth.original_root_peer.json",
        "git_blob": "9fa73b202241972eb2d71036b2895913ba4bab71",
        "sha256": "7106a3f5a9db3fe82a97cf9ee989527bbd09bab9f4a2a0ad81f0cfdcd8ca93da",
        "bytes": 9444,
        "schema": "e8-root-sixth-profile-independent-source-peer-v1",
        "status": "SOURCE_PEER_PASS_UNCOMPILED"
    },
    "core_authority": {
        "path": "api/Lean419Classical.lean",
        "git_blob": "f00e1b34ef8631939a71f6852b4ad473ff3cb652",
        "sha256": "850a3be386c6000ebd2c61814ce1ef3bd973ed3da312283b5d77645c9ae5e1ef",
        "bytes": 9051,
        "release": "v4.19.0",
        "declaration": "theorem byContradiction {p : Prop} (h : ¬p → False) : p"
    },
    "source_cpu_decomposition": {
        "module": "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
        "source": {
            "git_blob": "e7be8aeaec86dc2542bf7aef656f7270458abb53",
            "sha256": "970f570f9c035f9913d70c6d64dd73efe019f24b30d7d2eb558fc52e112f99fc",
            "bytes": 56982
        },
        "original_source": {
            "git_blob": "9188c37f67c681df973a4827f090f992bc60ca39",
            "sha256": "d31b0d877157883a52c4a0eb174403670427c11548d79c5e51a28bf313087070",
            "bytes": 41240
        },
        "original_path": "history/PhaseEleven02.failed.lean",
        "packet_path": "packets/PhaseEleven03.SOURCE_PACKET.json",
        "packet_pin": {
            "git_blob": "e766d04defad17e86abc7eec28daa738e61b4f3f",
            "sha256": "f043d5c747350e704351f470ead78d27ff3fe5cbe6b11e525084f02eebf6c5d4",
            "bytes": 10561
        },
        "contract_path": "contracts/PhaseEleven03.json",
        "contract_pin": {
            "git_blob": "422d698c0fd4f12934a3d65c93cbe62a26901168",
            "sha256": "ef1a88eba542b078f225becb4485d0330fcba702a25185229a7a0367b631f21b",
            "bytes": 4971
        },
        "inverse_path": "inverses/PhaseEleven03.json",
        "inverse_pin": {
            "git_blob": "c7f08f4dc857d0cd543a961c4e9775c15dccf423",
            "sha256": "b89cbd7014fa35c88d91f309b0ad726949e70b1f606a50c5e5b9bc8f6e8f80e7",
            "bytes": 38897
        },
        "api_path": "api/PhaseEleven03.json",
        "api_pin": {
            "git_blob": "d7d5186fc1bd996e79d0f26f87a61c0fe1da08b9",
            "sha256": "6ab3c5d94ed54e7369235daf114776529943b158af0959a2b44899ce615f2689",
            "bytes": 58940
        },
        "dependencies_path": "dependencies/PhaseEleven03.ACCEPTED_DEPENDENCIES.json",
        "dependencies_pin": {
            "git_blob": "005919160e68d36ed187270393bbd9c180f50e97",
            "sha256": "d00e18550afde0717e2095da65f48cf38ca7da67b1d54d65a092a2f61489cfd6",
            "bytes": 149139
        },
        "review_path": "reviews/PhaseEleven03.periodic.json",
        "review_pin": {
            "git_blob": "815b07f603bdfe816a0c2036cae9c8683738b245",
            "sha256": "e7dc2b8f11b115e3bc7f55015c2ebc9e9b8467b76b094aeb63f77cb2b52a1ee7",
            "bytes": 16188
        },
        "review_schema": "e8-phase-eleven-tail-source03-independent-source-review-v1",
        "review_status": "PASS_SOURCE_API_DECOMPOSITION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
        "exact_source_regions": 33,
        "old_declaration_types": 9,
        "public_endpoints": 3,
        "new_private_helpers": 30,
        "original_native_limits": {
            "cpu_seconds": 1200,
            "wall_seconds": 1210,
            "address_space_bytes": 8589934592,
            "threads": 1,
            "cpu_affinity_count": 1
        },
        "measured_performance": None,
        "review_subject": {
            "candidate": "ebfe2eed5000591446219f55ce28513f1d589af1",
            "tree": "257862faee2e33682b2e71135d1e29aceaf1f01a",
            "parent": "c483ec98580d1dfa23af0ec196000f4f11c8544e",
            "parent_tree": "4d84fca5a3626a318b1e54e1ee9e636b09b5e185",
            "checkpoint": "research/checkpoints/e8-phase-eleven-tail-source03-cpu-decomposition",
            "source_packet": {
                "git_blob": "e766d04defad17e86abc7eec28daa738e61b4f3f",
                "sha256": "f043d5c747350e704351f470ead78d27ff3fe5cbe6b11e525084f02eebf6c5d4",
                "bytes": 10561
            }
        },
        "review_checks": {
            "git_blob": "92ce94103fbfee2dd1948d1540f79a91ce423ba3",
            "sha256": "030770198d66fdd5e849834b0c419bae4420701a5078e36c16cfc5fa0f92b65e",
            "bytes": 142789
        },
        "review_check_count": 911
    },
    "source_revision_compatibility": {
        "schema": "e8-phase-eleven-source04-same-cohort-interface-binding-v1",
        "original_provider": {
            "git_blob": "9188c37f67c681df973a4827f090f992bc60ca39",
            "sha256": "d31b0d877157883a52c4a0eb174403670427c11548d79c5e51a28bf313087070",
            "bytes": 41240
        },
        "current_provider": {
            "git_blob": "d7cac8b392832887f2e75ebb6b211277e3417c11",
            "sha256": "8c4453e020de22265fc1b513e5a6cc6985c816b9c651c87907a7fcc642023386",
            "bytes": 62034
        },
        "preserved_provider_public_types": [
            {
                "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eleven_tail_obstruction",
                "source_header": "theorem returning_phase_eleven_tail_obstruction\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length)\n    (hb : capCell k R 11 3=5)\n    (hc : capCell k R 11 2=2)\n    (hd : capCell k R 11 1=5) :\n    capCell k R 11 4≠8 ∧ capCell k R 11 4≠9 :="
            },
            {
                "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_nine_fifth_last_not_two",
                "source_header": "theorem returning_phase_nine_fifth_last_not_two\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 5≤(R 0).length)\n    (ha : capCell k R 9 4=6)\n    (hb : capCell k R 9 3=10)\n    (hc : capCell k R 9 2=10)\n    (hd : capCell k R 9 1=6) :\n    capCell k R 9 5≠2 :="
            },
            {
                "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eight_sixth_last_not_one_or_ten",
                "source_header": "theorem returning_phase_eight_sixth_last_not_one_or_ten\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length)\n    (hz : capCell k R 8 5=1 ∨ capCell k R 8 5=10)\n    (hpair : capCell k R 8 4=capCell k R 8 3)\n    (ha : capCell k R 8 3=5 ∨ capCell k R 8 3=14)\n    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14)\n    (hd : capCell k R 8 1=10) :\n    capCell k R 8 6≠1 ∧ capCell k R 8 6≠10 :="
            }
        ],
        "unchanged_consumers": [
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
                "source": {
                    "git_blob": "029554367239603534f07c1882406fd03278c5d3",
                    "sha256": "8560eb243bdae7dff05d6880c24b0aa50ff994980633fc9b01c1f70beb626b74",
                    "bytes": 87625
                },
                "source_packet": {
                    "git_blob": "f480d15338a998d284af3fbf0894e3c8ee879594",
                    "sha256": "b7e77124bf0a1a16391ebaaac984e85c9c132d312f6f321b0c47c7eb5ac33fd7",
                    "bytes": 11991
                },
                "endpoints": [
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_late_twenty_restrictions",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_late_twenty_relation",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_head_bound",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_value_restriction",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_tail_obstruction",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_carry_restriction"
                ]
            },
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",
                "source": {
                    "git_blob": "2770c3fcd05a0c40e27e5f008e7fb45f835fa6f0",
                    "sha256": "ed49ddf4a660d58ca09698ed5cbe8976667c0e2367548f2131438b8b45d8d455",
                    "bytes": 19698
                },
                "source_packet": {
                    "git_blob": "557ab3d64748f002e5948cb801f6249e9dba6123",
                    "sha256": "0976f1c263df1f80a6bc15ad8a723e332c379215861103e1110ba21b27eef354",
                    "bytes": 12807
                },
                "endpoints": [
                    "NeutralNineCap.EightBulkPhaseNineSixthProfile.returning_phase_nine_upper_sixth_profile"
                ]
            }
        ],
        "historical_dependency_descriptors_preserved": True,
        "actual_same_cohort_imports": [
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
                "imports": [
                    "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction"
                ]
            },
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",
                "imports": [
                    "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
                ]
            }
        ],
        "current_provider_object": None,
        "current_provider_acceptance": None,
        "actual_combined_input": None,
        "previous_provider": {
            "git_blob": "e7be8aeaec86dc2542bf7aef656f7270458abb53",
            "sha256": "970f570f9c035f9913d70c6d64dd73efe019f24b30d7d2eb558fc52e112f99fc",
            "bytes": 56982
        },
        "current_source_review": {
            "git_blob": "b4dd6422d11c336a48dc4f29e4a41e2cdceb656c",
            "sha256": "a4eec905db1f31038a9332f5ab03b483034eafb3665d1b2db1a8b6eb8d261d06",
            "bytes": 8015
        }
    },
    "source_arithmetic_scoping": {
        "module": "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
        "source": {
            "git_blob": "d7cac8b392832887f2e75ebb6b211277e3417c11",
            "sha256": "8c4453e020de22265fc1b513e5a6cc6985c816b9c651c87907a7fcc642023386",
            "bytes": 62034
        },
        "previous_source": {
            "git_blob": "e7be8aeaec86dc2542bf7aef656f7270458abb53",
            "sha256": "970f570f9c035f9913d70c6d64dd73efe019f24b30d7d2eb558fc52e112f99fc",
            "bytes": 56982
        },
        "previous_path": "history/PhaseEleven03.failed.lean",
        "exact_source_regions": 6,
        "old_declaration_types": 39,
        "public_endpoints": 3,
        "new_private_nat_helpers": 17,
        "closed_numeric_substitutions": 57,
        "measured_performance": None,
        "packet_path": "packets/PhaseEleven04.SOURCE_PACKET.json",
        "packet_pin": {
            "git_blob": "65d542855c160572ae42994402e06036f72026ac",
            "sha256": "013395883758441170f3ee4ee07e602c25d57a57fccf7f503a0b7dc672f25217",
            "bytes": 11167
        },
        "contract_path": "contracts/PhaseEleven04.json",
        "contract_pin": {
            "git_blob": "404c20f4400c262975be700d6957bef94ebfb1e0",
            "sha256": "f121f7a59899a26cf8ed9121922794e956205849e76f26a1c1c8a670667f2540",
            "bytes": 3919
        },
        "inverse_path": "inverses/PhaseEleven04.json",
        "inverse_pin": {
            "git_blob": "8a58987c66b9feb33ab703d8854989fa27961913",
            "sha256": "644f5dcbd2997c84343dc4cf5b0fa8d4332693921d02433024e467918d9efd43",
            "bytes": 127678
        },
        "api_path": "api/PhaseEleven04.json",
        "api_pin": {
            "git_blob": "9c2c69f2a9490d050e1ffc83f28934ac392a89ab",
            "sha256": "9c4f5129aa2bec12b5fb81b92ff234383603e82e4dc79243598dd43ba49f44cb",
            "bytes": 49587
        },
        "dependencies_path": "dependencies/PhaseEleven04.ACCEPTED_DEPENDENCIES.json",
        "dependencies_pin": {
            "git_blob": "17a186b8f39bf3f78cebae253bd860ade21c82e8",
            "sha256": "4c1518c6bcf9504adbbc1aecad7596321c4a7d7bb30f8ead8fd55a7fc8e0534a",
            "bytes": 149139
        },
        "review_path": "reviews/PhaseEleven04.root.json",
        "review_pin": {
            "git_blob": "b4dd6422d11c336a48dc4f29e4a41e2cdceb656c",
            "sha256": "a4eec905db1f31038a9332f5ab03b483034eafb3665d1b2db1a8b6eb8d261d06",
            "bytes": 8015
        },
        "failure_path": "history/PhaseEleven03.OOM_CONTEXT.json",
        "failure_pin": {
            "git_blob": "a1440ed5fc95da9e11f665ae3e00e1a0dc5f1bf2",
            "sha256": "5258b8af8d256aa31d1d3adf35f37b11c0644bf35e09f082c2722ad4e2c6a781",
            "bytes": 1409
        },
        "assessment_path": "assessment/PhaseEleven04.json",
        "assessment_pin": {
            "git_blob": "d58d51425984c775e814d156769d178f0fa7c3d8",
            "sha256": "a53cafa73dadfb51cfb59594c074775e7ed88602a9c4804c7c61ba0649ae9da3",
            "bytes": 5671
        },
        "review_schema": "e8-phase-eleven-tail-source04-independent-root-peer-v1",
        "review_status": "PASS_INDEPENDENT_MATHEMATICAL_AND_SOURCE_PEER_UNCOMPILED",
        "review_candidate": "bb43ad7c2fc55fa6b7e40209d4b609e2b0bb2844",
        "review_tree": "9d229b81f98b0431f7750eb58177744918f22dd6",
        "review_parent": {
            "commit": "ebfe2eed5000591446219f55ce28513f1d589af1",
            "tree": "257862faee2e33682b2e71135d1e29aceaf1f01a"
        },
        "review_independent_checks": {
            "source_API_dependency": 662,
            "whole_candidate_overlay": 279,
            "full_Library": 514
        },
        "review_verification": {
            "source": {
                "git_blob": "0edf400254de21d79a8fd3eb38c9d8ee9d841b80",
                "sha256": "d0d024338f2a047c3c54757bc1aeee0015e28b1c812af5d1c0daf7e47263b1a3",
                "bytes": 63020
            },
            "tree": {
                "git_blob": "ed91d76b6fa069ae0e751d275597d42c15c638eb",
                "sha256": "9ef28d41eb22d549cb62128fc2000769be4ffb4fbe36633ef860e9cb8fb8cc8f",
                "bytes": 35914
            },
            "verifier": {
                "git_blob": "20251046bccee1a95fe7dc8c963a1c22233de8bc",
                "sha256": "44e8c1fd8fda49a0cd5507b56f2645935e82a1230fe3ba52e4e353f954ba62b9",
                "bytes": 5687
            }
        }
    },
    "source_cellwise_arithmetic": {
        "module": "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
        "source": {
            "git_blob": "b4bb49b858f86cdf50cf86d999e74868ae1408d7",
            "sha256": "d2bf65425d4370d7b77950d88cf1407a4b5dd0837b259a8874c0a60876218e23",
            "bytes": 74073
        },
        "previous_source": {
            "git_blob": "d7cac8b392832887f2e75ebb6b211277e3417c11",
            "sha256": "8c4453e020de22265fc1b513e5a6cc6985c816b9c651c87907a7fcc642023386",
            "bytes": 62034
        },
        "previous_path": "history/PhaseEleven04.failed.lean",
        "exact_source_regions": 13,
        "old_declaration_types": 56,
        "public_endpoints": 3,
        "unchanged_whole_declarations": 44,
        "new_private_nat_helpers": 19,
        "changed_private_bodies": 12,
        "public_proofs_changed": 0,
        "measured_performance": None,
        "packet_path": "packets/PhaseEleven05.SOURCE_PACKET.json",
        "packet_pin": {
            "git_blob": "1a4ed07098db4bd305856ea01bc659e059ab80ef",
            "sha256": "edf5ded3340cb7019f5ab30b19c4327cbe00bb3e507abae493acaa5aa008e531",
            "bytes": 11925
        },
        "contract_path": "contracts/PhaseEleven05.json",
        "contract_pin": {
            "git_blob": "e0bf4b566af62f157c1e7eb13a5d9261857559b0",
            "sha256": "40ab0c00ccd6a0d789e9c1b2bc819342b726b005661ec6d36aef9cbb62da96e2",
            "bytes": 3904
        },
        "inverse_path": "inverses/PhaseEleven05.json",
        "inverse_pin": {
            "git_blob": "614e79998f6f0cdc021dd111f1d55b6ab46ff40a",
            "sha256": "a5d9d1ef74f3bacf6eb2d9973b0f90a48ed7ef8f8c488a20bf636bfdfe3fac5d",
            "bytes": 22448
        },
        "api_path": "api/PhaseEleven05.json",
        "api_pin": {
            "git_blob": "e2e9e42d05459cfb54a8305afa3feb9b1dda639b",
            "sha256": "b485a13062522359f2b2dbd3815f44c75ea0da207804042e9957bad41eb81c1d",
            "bytes": 103659
        },
        "dependencies_path": "dependencies/PhaseEleven05.ACCEPTED_DEPENDENCIES.json",
        "dependencies_pin": {
            "git_blob": "5a3f83be8dfcdda283cb2b27c1991fe5d6caf810",
            "sha256": "28e93e83c93c3c70f41f0dae7ac938e802d7bbd1ea4bb115ef4cd6e29284decd",
            "bytes": 149138
        },
        "dependency_inverse_path": "inverses/PhaseEleven05.dependencies.json",
        "dependency_inverse_pin": {
            "git_blob": "282f11755d6cd1614d733cf06ede37c29cbfdf20",
            "sha256": "76af02638c36522fe7f117d9fe125a1b386115e9110105ca8d332e8c22f86f31",
            "bytes": 1422
        },
        "review_path": "reviews/PhaseEleven05.root.json",
        "review_pin": {
            "git_blob": "f9b6d5aebce1cb4e32b190b1c00673d84d059a54",
            "sha256": "bbbf8f9ce60c3106f28f99614502d0b4e6dbd9db229d0d67890adaf17173a453",
            "bytes": 10005
        },
        "failure_path": "history/PhaseEleven04.OOM_CONTEXT.json",
        "failure_pin": {
            "git_blob": "4fe185dae2cc2cc5a8f9c88598028b582974dd0a",
            "sha256": "18bb35a4a791cbfb95451403ba7f3cbc3d7d986c71bc1990912539304fc40476",
            "bytes": 1987
        },
        "assessment_path": "assessment/PhaseEleven05.json",
        "assessment_pin": {
            "git_blob": "b33c41c3034f94ed2a5f6184311553e75acf3c82",
            "sha256": "552ad7824ef09a4fdd6e7c44fb3a8a403297c92d740a24646da2d3ffd6973ce9",
            "bytes": 16504
        },
        "review_schema": "e8-phase-eleven-tail-source05-independent-source-review-v1",
        "review_status": "PASS_SOURCE_MATHEMATICS_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
        "review_candidate": {
            "commit": "34354ef02a6412f425b2babd93a8d084c1ca9588",
            "tree": "3865ebbbedee007a0b18c7f0deb26f45d416354d",
            "parent": "bb43ad7c2fc55fa6b7e40209d4b609e2b0bb2844",
            "parent_tree": "9d229b81f98b0431f7750eb58177744918f22dd6"
        },
        "review_tree": "3865ebbbedee007a0b18c7f0deb26f45d416354d",
        "review_parent": "bb43ad7c2fc55fa6b7e40209d4b609e2b0bb2844",
        "review_checks": {
            "git_blob": "4afe9f3444d5c89e77b5e204f23d0645c796fbc6",
            "sha256": "05d6f75e9b8e057a6c20595ec69ff30ec241805a6155ed0450743dd9e6a38aed",
            "bytes": 43991,
            "count": 439,
            "all_pass": True
        },
        "review_derivation": {
            "source_regions": 13,
            "new_private_Nat_helpers": 19,
            "private_bodies_replaced": 12,
            "existing_declaration_types_preserved": 56,
            "existing_theorems": 55,
            "capCell_definition_type_preserved": True,
            "complete_old_declarations_preserved": 44,
            "all_public_proofs_byte_exact": 3,
            "whole_forward_and_inverse_exact": True,
            "inverse": {
                "git_blob": "614e79998f6f0cdc021dd111f1d55b6ab46ff40a",
                "sha256": "a5d9d1ef74f3bacf6eb2d9973b0f90a48ed7ef8f8c488a20bf636bfdfe3fac5d",
                "bytes": 22448
            },
            "dependency_changes": "Only schema, status and source identity; all102 complete original records unchanged"
        },
        "review_dependency_scope": {
            "accepted_input": {
                "publication": "6ab61c61b4e45177f21ef2c3f2595a7efc43e329",
                "pairs": 622,
                "map": {
                    "git_blob": "15acb7d1388025ec7c8ab92f17d066e2d38bf37c",
                    "sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0",
                    "bytes": 1811540
                }
            },
            "complete_original_records": 102,
            "direct_imports": [
                "P196.NeutralNineCap.EightBulkLocalColumns",
                "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
                "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
            ],
            "pending_external_imports": [],
            "same_cohort_imports": [],
            "new_input_union": False,
            "dependencies": {
                "git_blob": "5a3f83be8dfcdda283cb2b27c1991fe5d6caf810",
                "sha256": "28e93e83c93c3c70f41f0dae7ac938e802d7bbd1ea4bb115ef4cd6e29284decd",
                "bytes": 149138
            }
        },
        "review_arithmetic_scope": {
            "all_new_omega_helpers_Nat_only": True,
            "new_omega_max_Nat_variables": 4,
            "new_omega_max_proof_premises": 4,
            "new_omega_max_quotient_plus_remainder_terms": 2,
            "changed_wrappers_omega_calls": 0,
            "total_omega_count_before": 56,
            "total_omega_count_after": 56,
            "memory_use_measured": False,
            "native_performance_verified": False
        },
        "review_resource_limits": {
            "cpu_affinity_count": 1,
            "threads": 1,
            "address_space_bytes": 8589934592,
            "proof_action_cpu_seconds": 1200,
            "proof_action_wall_seconds": 1210,
            "maxHeartbeats": 4000000,
            "maxRecDepth": 1000,
            "changes": 0
        }
    },
    "source_cellwise_compatibility": {
        "schema": "e8-phase-eleven-source05-same-cohort-interface-binding-v1",
        "previous_provider": {
            "git_blob": "d7cac8b392832887f2e75ebb6b211277e3417c11",
            "sha256": "8c4453e020de22265fc1b513e5a6cc6985c816b9c651c87907a7fcc642023386",
            "bytes": 62034
        },
        "current_provider": {
            "git_blob": "b4bb49b858f86cdf50cf86d999e74868ae1408d7",
            "sha256": "d2bf65425d4370d7b77950d88cf1407a4b5dd0837b259a8874c0a60876218e23",
            "bytes": 74073
        },
        "current_source_review": {
            "git_blob": "f9b6d5aebce1cb4e32b190b1c00673d84d059a54",
            "sha256": "bbbf8f9ce60c3106f28f99614502d0b4e6dbd9db229d0d67890adaf17173a453",
            "bytes": 10005
        },
        "preserved_provider_public_types": [
            {
                "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eleven_tail_obstruction",
                "source_header": "theorem returning_phase_eleven_tail_obstruction\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length)\n    (hb : capCell k R 11 3=5)\n    (hc : capCell k R 11 2=2)\n    (hd : capCell k R 11 1=5) :\n    capCell k R 11 4≠8 ∧ capCell k R 11 4≠9 :="
            },
            {
                "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_nine_fifth_last_not_two",
                "source_header": "theorem returning_phase_nine_fifth_last_not_two\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 5≤(R 0).length)\n    (ha : capCell k R 9 4=6)\n    (hb : capCell k R 9 3=10)\n    (hc : capCell k R 9 2=10)\n    (hd : capCell k R 9 1=6) :\n    capCell k R 9 5≠2 :="
            },
            {
                "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eight_sixth_last_not_one_or_ten",
                "source_header": "theorem returning_phase_eight_sixth_last_not_one_or_ten\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length)\n    (hz : capCell k R 8 5=1 ∨ capCell k R 8 5=10)\n    (hpair : capCell k R 8 4=capCell k R 8 3)\n    (ha : capCell k R 8 3=5 ∨ capCell k R 8 3=14)\n    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14)\n    (hd : capCell k R 8 1=10) :\n    capCell k R 8 6≠1 ∧ capCell k R 8 6≠10 :="
            }
        ],
        "unchanged_consumers": [
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
                "source": {
                    "git_blob": "029554367239603534f07c1882406fd03278c5d3",
                    "sha256": "8560eb243bdae7dff05d6880c24b0aa50ff994980633fc9b01c1f70beb626b74",
                    "bytes": 87625
                },
                "source_packet": {
                    "git_blob": "f480d15338a998d284af3fbf0894e3c8ee879594",
                    "sha256": "b7e77124bf0a1a16391ebaaac984e85c9c132d312f6f321b0c47c7eb5ac33fd7",
                    "bytes": 11991
                },
                "endpoints": [
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_late_twenty_restrictions",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_late_twenty_relation",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_head_bound",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_value_restriction",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_tail_obstruction",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_carry_restriction"
                ]
            },
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",
                "source": {
                    "git_blob": "2770c3fcd05a0c40e27e5f008e7fb45f835fa6f0",
                    "sha256": "ed49ddf4a660d58ca09698ed5cbe8976667c0e2367548f2131438b8b45d8d455",
                    "bytes": 19698
                },
                "source_packet": {
                    "git_blob": "557ab3d64748f002e5948cb801f6249e9dba6123",
                    "sha256": "0976f1c263df1f80a6bc15ad8a723e332c379215861103e1110ba21b27eef354",
                    "bytes": 12807
                },
                "endpoints": [
                    "NeutralNineCap.EightBulkPhaseNineSixthProfile.returning_phase_nine_upper_sixth_profile"
                ]
            }
        ],
        "historical_dependency_descriptors_preserved": True,
        "actual_same_cohort_imports": [
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
                "imports": [
                    "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction"
                ]
            },
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",
                "imports": [
                    "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
                ]
            }
        ],
        "current_provider_object": None,
        "current_provider_acceptance": None,
        "actual_combined_input": None
    },
    "source_strict_alpha_repair": {
        "schema": "e8-phase-eleven-strict-alpha05-preparation-supplier-v1",
        "module": "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
        "source": {
            "git_blob": "b0c35af58af18e8bf6a5e464c279b07ca7e276fb",
            "sha256": "4859805ab8489a05fd4b015dba57ed7c128ff4dcfb648b2eb556c15c368c0fac",
            "bytes": 74115
        },
        "previous_source": {
            "git_blob": "b4bb49b858f86cdf50cf86d999e74868ae1408d7",
            "sha256": "d2bf65425d4370d7b77950d88cf1407a4b5dd0837b259a8874c0a60876218e23",
            "bytes": 74073
        },
        "source_packet": {
            "git_blob": "8e355908c15e702770e1e8ef816eedeb5bf5975a",
            "sha256": "3a89a5ef97f070399fd10e05051c523595cfa870c1521de7a2cc8c357a924df5",
            "bytes": 10641
        },
        "repair": {
            "reported_unused_binders": 42,
            "changed_private_declarations": 26,
            "old_declarations": 75,
            "new_declarations": 75,
            "new_private_helpers": 0,
            "whole_declarations_unchanged": 49,
            "bodies_byte_identical": 75,
            "public_declarations_byte_identical": 3,
            "unchanged_macros": 11,
            "underscore_insertions": 42,
            "source_bytes_added": 42,
            "source_lines_added": 0,
            "hypotheses_removed": 0,
            "proof_algorithm_changes": 0,
            "linter_disabling_changes": 0,
            "named_argument_calls_requiring_update": 0,
            "capture_avoiding": True
        },
        "review_schema": "e8-phase-eleven-tail-strict-alpha-repair05-independent-source-review-v1",
        "review_status": "PASS_SOURCE_API_ALPHA_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
        "review_subject": {
            "candidate": "6eea9cda737f93fcfaa3c3276eb9d7f0f0a99705",
            "tree": "4bf1ec167df8095d724767be57cd536566d825e2",
            "parent": "34354ef02a6412f425b2babd93a8d084c1ca9588",
            "parent_tree": "3865ebbbedee007a0b18c7f0deb26f45d416354d",
            "source_packet": {
                "git_blob": "8e355908c15e702770e1e8ef816eedeb5bf5975a",
                "sha256": "3a89a5ef97f070399fd10e05051c523595cfa870c1521de7a2cc8c357a924df5",
                "bytes": 10641
            }
        },
        "review_checks": {
            "git_blob": "0b9da303ea3736872674793c74a2fdbaf50fe27c",
            "sha256": "750daeb6ecf86206d384dbbb210ca9699eb3dae3873e72ed4c9d4b0a98c3d38a",
            "bytes": 258858,
            "count": 1756,
            "all_pass": True
        },
        "review_check_count": 1756,
        "review_exact_repair": {
            "reported_unused_binders": 42,
            "affected_private_headers": 26,
            "underscore_insertions": 42,
            "source_bytes_added": 42,
            "source_lines_added": 0,
            "declarations_before": 75,
            "declarations_after": 75,
            "types_alpha_equivalent": 75,
            "bodies_byte_identical": 75,
            "whole_declarations_byte_identical": 49,
            "public_declarations_byte_identical": 3,
            "unchanged_macros": 11,
            "new_or_removed_declarations": 0,
            "premises_removed": 0,
            "algorithm_changes": 0,
            "linter_disabling_changes": 0,
            "imports_options_and_prints_byte_identical": True,
            "inverse": {
                "git_blob": "24151245319bad6773d3d45b2ed0f4a45f61e969",
                "sha256": "0d11bcc55f7ea31acef0e54806be3bc2e68117d168f86e6e46d2d754c9eb299e",
                "bytes": 21018
            },
            "independent_diagnostic_offset_reconstruction": True,
            "independent_full_forward_and_reverse": True
        },
        "review_dependency_scope": {
            "accepted_input": {
                "publication": "6ab61c61b4e45177f21ef2c3f2595a7efc43e329",
                "pairs": 622,
                "map": {
                    "git_blob": "15acb7d1388025ec7c8ab92f17d066e2d38bf37c",
                    "sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0",
                    "bytes": 1811540
                }
            },
            "descriptor": {
                "git_blob": "b1576a3fbedd4c7f20817a961effbd59dd0ab389",
                "sha256": "5126abed81616b2cd3be0b8412acc189df5aa952b05e6f18be493cb8695cd29e",
                "bytes": 149133
            },
            "records_checked": 102,
            "computed_transitive_closure": 102,
            "standard_imports": [
                "Lean.PrivateName",
                "Std"
            ],
            "pending_external_imports": [],
            "future_cohort": {
                "module_order": [
                    "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
                    "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
                    "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"
                ],
                "endpoint_counts": [
                    3,
                    6,
                    1
                ],
                "endpoint_total": 10,
                "pending_edges": [
                    [
                        "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
                        "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
                    ],
                    [
                        "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
                        "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"
                    ]
                ],
                "actual_new_input": None
            },
            "new_accepted_map": None
        },
        "resources": {
            "cpu_affinity_count": 1,
            "threads": 1,
            "address_space_bytes": 8589934592,
            "proof_action_cpu_seconds": 1200,
            "proof_action_wall_seconds": 1210,
            "maxHeartbeats": 4000000,
            "maxRecDepth": 1000,
            "changes": 0
        },
        "source_candidate": "6eea9cda737f93fcfaa3c3276eb9d7f0f0a99705",
        "source_tree": "4bf1ec167df8095d724767be57cd536566d825e2",
        "previous_path": "history/PhaseEleven05.failed.lean",
        "previous_pin": {
            "git_blob": "b4bb49b858f86cdf50cf86d999e74868ae1408d7",
            "sha256": "d2bf65425d4370d7b77950d88cf1407a4b5dd0837b259a8874c0a60876218e23",
            "bytes": 74073
        },
        "packet_path": "packets/PhaseEleven.alpha05.SOURCE_PACKET.json",
        "packet_pin": {
            "git_blob": "8e355908c15e702770e1e8ef816eedeb5bf5975a",
            "sha256": "3a89a5ef97f070399fd10e05051c523595cfa870c1521de7a2cc8c357a924df5",
            "bytes": 10641
        },
        "contract_path": "contracts/PhaseEleven.alpha05.json",
        "contract_pin": {
            "git_blob": "76b65ca23e09e9c6a65a9ecd45705780991e3335",
            "sha256": "ccdac4f1c5d37f8dea26cbbd8d2b53ff6139485fa97d0503c034f5f3ecff7175",
            "bytes": 3379
        },
        "inverse_path": "inverses/PhaseEleven.alpha05.json",
        "inverse_pin": {
            "git_blob": "24151245319bad6773d3d45b2ed0f4a45f61e969",
            "sha256": "0d11bcc55f7ea31acef0e54806be3bc2e68117d168f86e6e46d2d754c9eb299e",
            "bytes": 21018
        },
        "api_path": "api/PhaseEleven.alpha05.json",
        "api_pin": {
            "git_blob": "5cd143ce8ef6452461575192e67c721d6a12851e",
            "sha256": "88c8630db7f15e4bcf0ef114e27cdb9a1424d8631e1fd326c943391c10a194fb",
            "bytes": 165537
        },
        "dependencies_path": "dependencies/PhaseEleven.alpha05.ACCEPTED_DEPENDENCIES.json",
        "dependencies_pin": {
            "git_blob": "b1576a3fbedd4c7f20817a961effbd59dd0ab389",
            "sha256": "5126abed81616b2cd3be0b8412acc189df5aa952b05e6f18be493cb8695cd29e",
            "bytes": 149133
        },
        "dependency_inverse_path": "inverses/PhaseEleven.alpha05.dependencies.json",
        "dependency_inverse_pin": {
            "git_blob": "ace8da70890c3e8d7f5f0c6a2f37587f56839d4f",
            "sha256": "8ace45098ec645590ce0b2f953a841fa8c623557ccb8a78ef98e65806a96bf04",
            "bytes": 1356
        },
        "diagnostic_mapping_path": "diagnostics/PhaseEleven.alpha05.mapping.json",
        "diagnostic_mapping_pin": {
            "git_blob": "ec37f7dad9320db8d51029ccb207c0e042d163ce",
            "sha256": "8bb6bba9329b3dee9a2539c21f35f9b240717d7f2f7b9e4becceb2a2d2c14a5d",
            "bytes": 30163
        },
        "failure_path": "history/PhaseEleven.native04.FAILURE_CONTEXT.json",
        "failure_pin": {
            "git_blob": "f78adfda5e6a47bd97010fc80932564202633227",
            "sha256": "18c76d085ca974c8eb6aa4ad5fa0acdd017a8d7c50f5700be523a70e42f040a2",
            "bytes": 2766
        },
        "diagnostic_path": "history/PhaseEleven.native04.strict-build-0.log",
        "diagnostic_pin": {
            "git_blob": "80be835a98f3ae243dca7a36b2a79d76f687bf0f",
            "sha256": "945b0692f811e47f74197a29439b24f3a63db449cd2d368435e0053425e5895a",
            "bytes": 14157
        },
        "review_path": "reviews/PhaseEleven.alpha05.spatial.json",
        "review_pin": {
            "git_blob": "65e325081ae966ecc9f53f3e8f2182127ccb468f",
            "sha256": "5ca2d9dd22b2baf54b371f6caaf7a23bfcbc63fe9474de07c19e617148654bec",
            "bytes": 13330
        },
        "review_checks_path": "reviews/PhaseEleven.alpha05.spatial.CHECKS.json",
        "review_checks_pin": {
            "git_blob": "0b9da303ea3736872674793c74a2fdbaf50fe27c",
            "sha256": "750daeb6ecf86206d384dbbb210ca9699eb3dae3873e72ed4c9d4b0a98c3d38a",
            "bytes": 258858
        }
    },
    "source_alpha_compatibility": {
        "schema": "e8-phase-eleven-alpha05-same-cohort-interface-binding-v1",
        "previous_provider": {
            "git_blob": "b4bb49b858f86cdf50cf86d999e74868ae1408d7",
            "sha256": "d2bf65425d4370d7b77950d88cf1407a4b5dd0837b259a8874c0a60876218e23",
            "bytes": 74073
        },
        "current_provider": {
            "git_blob": "b0c35af58af18e8bf6a5e464c279b07ca7e276fb",
            "sha256": "4859805ab8489a05fd4b015dba57ed7c128ff4dcfb648b2eb556c15c368c0fac",
            "bytes": 74115
        },
        "current_source_review": {
            "git_blob": "65e325081ae966ecc9f53f3e8f2182127ccb468f",
            "sha256": "5ca2d9dd22b2baf54b371f6caaf7a23bfcbc63fe9474de07c19e617148654bec",
            "bytes": 13330
        },
        "preserved_provider_public_types": [
            {
                "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eleven_tail_obstruction",
                "source_header": "theorem returning_phase_eleven_tail_obstruction\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length)\n    (hb : capCell k R 11 3=5)\n    (hc : capCell k R 11 2=2)\n    (hd : capCell k R 11 1=5) :\n    capCell k R 11 4≠8 ∧ capCell k R 11 4≠9 :="
            },
            {
                "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_nine_fifth_last_not_two",
                "source_header": "theorem returning_phase_nine_fifth_last_not_two\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 5≤(R 0).length)\n    (ha : capCell k R 9 4=6)\n    (hb : capCell k R 9 3=10)\n    (hc : capCell k R 9 2=10)\n    (hd : capCell k R 9 1=6) :\n    capCell k R 9 5≠2 :="
            },
            {
                "endpoint": "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eight_sixth_last_not_one_or_ten",
                "source_header": "theorem returning_phase_eight_sixth_last_not_one_or_ten\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length)\n    (hz : capCell k R 8 5=1 ∨ capCell k R 8 5=10)\n    (hpair : capCell k R 8 4=capCell k R 8 3)\n    (ha : capCell k R 8 3=5 ∨ capCell k R 8 3=14)\n    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14)\n    (hd : capCell k R 8 1=10) :\n    capCell k R 8 6≠1 ∧ capCell k R 8 6≠10 :="
            }
        ],
        "unchanged_consumers": [
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
                "source": {
                    "git_blob": "029554367239603534f07c1882406fd03278c5d3",
                    "sha256": "8560eb243bdae7dff05d6880c24b0aa50ff994980633fc9b01c1f70beb626b74",
                    "bytes": 87625
                },
                "source_packet": {
                    "git_blob": "f480d15338a998d284af3fbf0894e3c8ee879594",
                    "sha256": "b7e77124bf0a1a16391ebaaac984e85c9c132d312f6f321b0c47c7eb5ac33fd7",
                    "bytes": 11991
                },
                "endpoints": [
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_late_twenty_restrictions",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_late_twenty_relation",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_head_bound",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_value_restriction",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_tail_obstruction",
                    "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_carry_restriction"
                ]
            },
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",
                "source": {
                    "git_blob": "2770c3fcd05a0c40e27e5f008e7fb45f835fa6f0",
                    "sha256": "ed49ddf4a660d58ca09698ed5cbe8976667c0e2367548f2131438b8b45d8d455",
                    "bytes": 19698
                },
                "source_packet": {
                    "git_blob": "557ab3d64748f002e5948cb801f6249e9dba6123",
                    "sha256": "0976f1c263df1f80a6bc15ad8a723e332c379215861103e1110ba21b27eef354",
                    "bytes": 12807
                },
                "endpoints": [
                    "NeutralNineCap.EightBulkPhaseNineSixthProfile.returning_phase_nine_upper_sixth_profile"
                ]
            }
        ],
        "historical_dependency_descriptors_preserved": True,
        "actual_same_cohort_imports": [
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
                "imports": [
                    "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction"
                ]
            },
            {
                "module": "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",
                "imports": [
                    "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
                ]
            }
        ],
        "current_provider_object": None,
        "current_provider_acceptance": None,
        "actual_combined_input": None
    }
}
BUNDLE_BINDINGS = [
    {
        "path": "bundle/actual_binding/ACTUAL_FIXED622_BINDING.json",
        "sha256": "260fb15e18adef8cf9ce7d95e1a3dc43ca4e595346e3b0ca16f6af253f6bb5dd",
        "bytes": 10968
    },
    {
        "path": "bundle/api/Carry.json",
        "sha256": "bc43da8fb26081b530b3ee80ca529fb7b8b8041b668de5c81c281819702904e3",
        "bytes": 69572
    },
    {
        "path": "bundle/api/Carry05.json",
        "sha256": "8f3b939140a0736232e8017275bda5a3aca404c54953eb326fe00025dbe019d1",
        "bytes": 15536
    },
    {
        "path": "bundle/api/Lean419Classical.lean",
        "sha256": "850a3be386c6000ebd2c61814ce1ef3bd973ed3da312283b5d77645c9ae5e1ef",
        "bytes": 9051
    },
    {
        "path": "bundle/api/PhaseEleven.alpha05.json",
        "sha256": "88c8630db7f15e4bcf0ef114e27cdb9a1424d8631e1fd326c943391c10a194fb",
        "bytes": 165537
    },
    {
        "path": "bundle/api/PhaseEleven.json",
        "sha256": "6c798de7709077463d9acf60c8ba40ab7c3f2dd09d04d2e868f6a765076ad24e",
        "bytes": 43910
    },
    {
        "path": "bundle/api/PhaseEleven03.json",
        "sha256": "6ab3c5d94ed54e7369235daf114776529943b158af0959a2b44899ce615f2689",
        "bytes": 58940
    },
    {
        "path": "bundle/api/PhaseEleven04.json",
        "sha256": "9c4f5129aa2bec12b5fb81b92ff234383603e82e4dc79243598dd43ba49f44cb",
        "bytes": 49587
    },
    {
        "path": "bundle/api/PhaseEleven05.json",
        "sha256": "b485a13062522359f2b2dbd3815f44c75ea0da207804042e9957bad41eb81c1d",
        "bytes": 103659
    },
    {
        "path": "bundle/api/Sixth02.json",
        "sha256": "8dc1eb09bba10f58d55df4f72b73aa0766a7ceea076224fd297e28b7cf54f19f",
        "bytes": 33319
    },
    {
        "path": "bundle/assessment/PhaseEleven04.json",
        "sha256": "a53cafa73dadfb51cfb59594c074775e7ed88602a9c4804c7c61ba0649ae9da3",
        "bytes": 5671
    },
    {
        "path": "bundle/assessment/PhaseEleven05.json",
        "sha256": "552ad7824ef09a4fdd6e7c44fb3a8a403297c92d740a24646da2d3ffd6973ce9",
        "bytes": 16504
    },
    {
        "path": "bundle/contracts/Carry.json",
        "sha256": "18a7b69aede46194b3da5f4a8ea5bc1f62f6e538a46eb9c1720a75c336a57c27",
        "bytes": 7794
    },
    {
        "path": "bundle/contracts/Carry05.json",
        "sha256": "169869d5a716bc3dfa5c93b40c6ff94c91d08c2a68d0c851aba01447679ce917",
        "bytes": 3113
    },
    {
        "path": "bundle/contracts/PhaseEleven.alpha05.json",
        "sha256": "ccdac4f1c5d37f8dea26cbbd8d2b53ff6139485fa97d0503c034f5f3ecff7175",
        "bytes": 3379
    },
    {
        "path": "bundle/contracts/PhaseEleven.json",
        "sha256": "329f9c5c1261cd01b1681183ef38a274e2c6a3dd3447da342f57a5e3c0b07ab7",
        "bytes": 6224
    },
    {
        "path": "bundle/contracts/PhaseEleven02.json",
        "sha256": "23d0abc2e53e0d2877fd30b8eeaa45bf4cf9380cd72346bdd0af7b1ad3abecc8",
        "bytes": 4984
    },
    {
        "path": "bundle/contracts/PhaseEleven03.json",
        "sha256": "ef1a88eba542b078f225becb4485d0330fcba702a25185229a7a0367b631f21b",
        "bytes": 4971
    },
    {
        "path": "bundle/contracts/PhaseEleven04.json",
        "sha256": "f121f7a59899a26cf8ed9121922794e956205849e76f26a1c1c8a670667f2540",
        "bytes": 3919
    },
    {
        "path": "bundle/contracts/PhaseEleven05.json",
        "sha256": "40ab0c00ccd6a0d789e9c1b2bc819342b726b005661ec6d36aef9cbb62da96e2",
        "bytes": 3904
    },
    {
        "path": "bundle/contracts/Sixth02.json",
        "sha256": "7ba06e2600e1f815570193206b06a46e55ead885b581e9a1299c512815a57f7a",
        "bytes": 5607
    },
    {
        "path": "bundle/dependencies/Carry.ACCEPTED_DEPENDENCIES.json",
        "sha256": "8619c8516f4aa3433ef6ea62ab901424bde25e6ffd828fed16c37ad043ea78a5",
        "bytes": 147065
    },
    {
        "path": "bundle/dependencies/Carry05.ACCEPTED_DEPENDENCIES.json",
        "sha256": "d53c731837968bc32804b991f1d88e781542b21597771e25d3a81697f792809f",
        "bytes": 147273
    },
    {
        "path": "bundle/dependencies/COMPLETE_ORIGINAL102.json",
        "sha256": "05cd2c180d3b369750d1ec7f7d1877d12608cf8400784dcd6bc137401c33b3b3",
        "bytes": 174451
    },
    {
        "path": "bundle/dependencies/PhaseEleven.ACCEPTED_DEPENDENCIES.json",
        "sha256": "4aa38cf4c05e3b3447caa78cbfbd381c959df3909f20558a6fa45a08ef5ceaa2",
        "bytes": 145003
    },
    {
        "path": "bundle/dependencies/PhaseEleven.alpha05.ACCEPTED_DEPENDENCIES.json",
        "sha256": "5126abed81616b2cd3be0b8412acc189df5aa952b05e6f18be493cb8695cd29e",
        "bytes": 149133
    },
    {
        "path": "bundle/dependencies/PhaseEleven02.ACCEPTED_DEPENDENCIES.json",
        "sha256": "71efc0b1f1a76ba91357d4c7d41dd5ccafc67466bff6e62cacdad997c82a9d1e",
        "bytes": 149126
    },
    {
        "path": "bundle/dependencies/PhaseEleven03.ACCEPTED_DEPENDENCIES.json",
        "sha256": "d00e18550afde0717e2095da65f48cf38ca7da67b1d54d65a092a2f61489cfd6",
        "bytes": 149139
    },
    {
        "path": "bundle/dependencies/PhaseEleven04.ACCEPTED_DEPENDENCIES.json",
        "sha256": "4c1518c6bcf9504adbbc1aecad7596321c4a7d7bb30f8ead8fd55a7fc8e0534a",
        "bytes": 149139
    },
    {
        "path": "bundle/dependencies/PhaseEleven05.ACCEPTED_DEPENDENCIES.json",
        "sha256": "28e93e83c93c3c70f41f0dae7ac938e802d7bbd1ea4bb115ef4cd6e29284decd",
        "bytes": 149138
    },
    {
        "path": "bundle/dependencies/Sixth02.ACCEPTED_DEPENDENCIES.json",
        "sha256": "c52986975447127a0f996cc5d561dc5c960580d55c3f8569b1d0379c47aecc26",
        "bytes": 149268
    },
    {
        "path": "bundle/diagnostics/PhaseEleven.alpha05.mapping.json",
        "sha256": "8bb6bba9329b3dee9a2539c21f35f9b240717d7f2f7b9e4becceb2a2d2c14a5d",
        "bytes": 30163
    },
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
        "path": "bundle/history/Carry.original.lean",
        "sha256": "10e444e03a2f5f617e31997a90c8adcd76ae0cb49e8d9d991bf1e1b486bc7528",
        "bytes": 80477
    },
    {
        "path": "bundle/history/Carry.original.SOURCE_PACKET.json",
        "sha256": "be182c67d563069b0bd29eb15f5732cdb0c1f61b4edb15897760c58b048b2c2f",
        "bytes": 11159
    },
    {
        "path": "bundle/history/Carry04.lean",
        "sha256": "f7e3ce41bce8e323cf62a0be3561bfa02b0922a045ba1ee0b11c4b52af6a0607",
        "bytes": 87299
    },
    {
        "path": "bundle/history/PhaseEleven.native04.FAILURE_CONTEXT.json",
        "sha256": "18c76d085ca974c8eb6aa4ad5fa0acdd017a8d7c50f5700be523a70e42f040a2",
        "bytes": 2766
    },
    {
        "path": "bundle/history/PhaseEleven.native04.strict-build-0.log",
        "sha256": "945b0692f811e47f74197a29439b24f3a63db449cd2d368435e0053425e5895a",
        "bytes": 14157
    },
    {
        "path": "bundle/history/PhaseEleven.original.lean",
        "sha256": "aa491c1815b8cdb9495a56aae49603c08655e0727380fe6a886bf1d29bba0309",
        "bytes": 38139
    },
    {
        "path": "bundle/history/PhaseEleven02.failed.lean",
        "sha256": "d31b0d877157883a52c4a0eb174403670427c11548d79c5e51a28bf313087070",
        "bytes": 41240
    },
    {
        "path": "bundle/history/PhaseEleven03.failed.lean",
        "sha256": "970f570f9c035f9913d70c6d64dd73efe019f24b30d7d2eb558fc52e112f99fc",
        "bytes": 56982
    },
    {
        "path": "bundle/history/PhaseEleven03.OOM_CONTEXT.json",
        "sha256": "5258b8af8d256aa31d1d3adf35f37b11c0644bf35e09f082c2722ad4e2c6a781",
        "bytes": 1409
    },
    {
        "path": "bundle/history/PhaseEleven04.failed.lean",
        "sha256": "8c4453e020de22265fc1b513e5a6cc6985c816b9c651c87907a7fcc642023386",
        "bytes": 62034
    },
    {
        "path": "bundle/history/PhaseEleven04.OOM_CONTEXT.json",
        "sha256": "18bb35a4a791cbfb95451403ba7f3cbc3d7d986c71bc1990912539304fc40476",
        "bytes": 1987
    },
    {
        "path": "bundle/history/PhaseEleven05.failed.lean",
        "sha256": "d2bf65425d4370d7b77950d88cf1407a4b5dd0837b259a8874c0a60876218e23",
        "bytes": 74073
    },
    {
        "path": "bundle/history/Sixth01.lean",
        "sha256": "ce4c9727a88b7ed28e86ad7454ab44b4b83226bf64eb4740e9827572ce6f36d4",
        "bytes": 19602
    },
    {
        "path": "bundle/history/Sixth01.SOURCE_PACKET.json",
        "sha256": "17355ec4bc2284e6ff0a63b34c3cbd3e8bda7e7f8c3151732beda71824bb2c3c",
        "bytes": 12387
    },
    {
        "path": "bundle/inverses/Carry.json",
        "sha256": "aee62aa207539e3bc3aac9b6efff4e4c151db18235a925b85959f9bda4c303dd",
        "bytes": 93065
    },
    {
        "path": "bundle/inverses/Carry05.json",
        "sha256": "c1c9111b661dc8854291bfe68aac28be028a6c4851292936510911904e1070fe",
        "bytes": 6118
    },
    {
        "path": "bundle/inverses/PhaseEleven.alpha05.dependencies.json",
        "sha256": "8ace45098ec645590ce0b2f953a841fa8c623557ccb8a78ef98e65806a96bf04",
        "bytes": 1356
    },
    {
        "path": "bundle/inverses/PhaseEleven.alpha05.json",
        "sha256": "0d11bcc55f7ea31acef0e54806be3bc2e68117d168f86e6e46d2d754c9eb299e",
        "bytes": 21018
    },
    {
        "path": "bundle/inverses/PhaseEleven.json",
        "sha256": "2acf3828aeb80018ed4b0631f973d6957de5f8c5be76e226e25a59a5901ff3e9",
        "bytes": 44345
    },
    {
        "path": "bundle/inverses/PhaseEleven03.json",
        "sha256": "b89cbd7014fa35c88d91f309b0ad726949e70b1f606a50c5e5b9bc8f6e8f80e7",
        "bytes": 38897
    },
    {
        "path": "bundle/inverses/PhaseEleven04.json",
        "sha256": "644f5dcbd2997c84343dc4cf5b0fa8d4332693921d02433024e467918d9efd43",
        "bytes": 127678
    },
    {
        "path": "bundle/inverses/PhaseEleven05.dependencies.json",
        "sha256": "76af02638c36522fe7f117d9fe125a1b386115e9110105ca8d332e8c22f86f31",
        "bytes": 1422
    },
    {
        "path": "bundle/inverses/PhaseEleven05.json",
        "sha256": "a5d9d1ef74f3bacf6eb2d9973b0f90a48ed7ef8f8c488a20bf636bfdfe3fac5d",
        "bytes": 22448
    },
    {
        "path": "bundle/inverses/Sixth02.json",
        "sha256": "a6bdefa1fa72b2b15b6946d69c1638a2dca9e8754cead82788f3700c421af08f",
        "bytes": 2491
    },
    {
        "path": "bundle/packets/after622.SOURCE_PACKET.json",
        "sha256": "a8fe120f912c25ac89b0158dd8e8f626db57373a1b1d09540090127dd9a3a4f1",
        "bytes": 5980
    },
    {
        "path": "bundle/packets/Carry.SOURCE_PACKET.json",
        "sha256": "932855e878cd2ad05f9b77836302a7d41e282b8e0f2d2a9c8ea0d03fbf58ef8b",
        "bytes": 6592
    },
    {
        "path": "bundle/packets/Carry05.SOURCE_PACKET.json",
        "sha256": "b7e77124bf0a1a16391ebaaac984e85c9c132d312f6f321b0c47c7eb5ac33fd7",
        "bytes": 11991
    },
    {
        "path": "bundle/packets/fixed622_native_dispatch.SOURCE_PACKET.json",
        "sha256": "62307124a26c3031869e97fcb440aaef5a8246ce9db4aec25cfeef6d290cb34b",
        "bytes": 16598
    },
    {
        "path": "bundle/packets/PhaseEleven.alpha05.SOURCE_PACKET.json",
        "sha256": "3a89a5ef97f070399fd10e05051c523595cfa870c1521de7a2cc8c357a924df5",
        "bytes": 10641
    },
    {
        "path": "bundle/packets/PhaseEleven.SOURCE_PACKET.json",
        "sha256": "2b93c0b9cd14db977d78e4315c6463fd087e50c263386be6622d9da779381e3f",
        "bytes": 5651
    },
    {
        "path": "bundle/packets/PhaseEleven02.SOURCE_PACKET.json",
        "sha256": "fd7e7105ed2f6c46c5190ea169aecb9f86f14df79b9f5798baabfe33a4a96586",
        "bytes": 8496
    },
    {
        "path": "bundle/packets/PhaseEleven03.SOURCE_PACKET.json",
        "sha256": "f043d5c747350e704351f470ead78d27ff3fe5cbe6b11e525084f02eebf6c5d4",
        "bytes": 10561
    },
    {
        "path": "bundle/packets/PhaseEleven04.SOURCE_PACKET.json",
        "sha256": "013395883758441170f3ee4ee07e602c25d57a57fccf7f503a0b7dc672f25217",
        "bytes": 11167
    },
    {
        "path": "bundle/packets/PhaseEleven05.SOURCE_PACKET.json",
        "sha256": "edf5ded3340cb7019f5ab30b19c4327cbe00bb3e507abae493acaa5aa008e531",
        "bytes": 11925
    },
    {
        "path": "bundle/packets/Sixth02.SOURCE_PACKET.json",
        "sha256": "0976f1c263df1f80a6bc15ad8a723e332c379215861103e1110ba21b27eef354",
        "bytes": 12807
    },
    {
        "path": "bundle/proof_plan.json",
        "sha256": "0474c6b7d5b8b0712f48e5ac0eb9281e56744a11f032a1bb913c12b67f6e0e43",
        "bytes": 365307
    },
    {
        "path": "bundle/reviews/after622.source_peer.json",
        "sha256": "efe08e5c41f1e1211374a239e32d90cb0b82c0d46435bae30e29c535c3555c29",
        "bytes": 8274
    },
    {
        "path": "bundle/reviews/Carry.original_math_peer.json",
        "sha256": "bae2ae2d4acc122cb898bef5ce922b45e6b1c11f383379c0acb6f0a2b1f07c12",
        "bytes": 26164
    },
    {
        "path": "bundle/reviews/Carry05.frontier_audit.json",
        "sha256": "d642260e35738851bf2a392f4161473fb5fb2426f7b17d4943b1e02e75d2f07d",
        "bytes": 22486
    },
    {
        "path": "bundle/reviews/fixed622_native_dispatch.root.json",
        "sha256": "a684147fc0cd015221da05289d3704c6dd658729bb840e052f25183fd41b6e8a",
        "bytes": 5956
    },
    {
        "path": "bundle/reviews/normalization.periodic.json",
        "sha256": "7d630b8bae2016039b0c5c144247805554db8ecb59220e9af300671675a979f0",
        "bytes": 22127
    },
    {
        "path": "bundle/reviews/PhaseEleven.alpha05.spatial.CHECKS.json",
        "sha256": "750daeb6ecf86206d384dbbb210ca9699eb3dae3873e72ed4c9d4b0a98c3d38a",
        "bytes": 258858
    },
    {
        "path": "bundle/reviews/PhaseEleven.alpha05.spatial.json",
        "sha256": "5ca2d9dd22b2baf54b371f6caaf7a23bfcbc63fe9474de07c19e617148654bec",
        "bytes": 13330
    },
    {
        "path": "bundle/reviews/PhaseEleven.frontier_audit.json",
        "sha256": "9b56883b15970c6aa0a82d3b73d82143b90c1ba35fc58a48b45f4af47b3487d9",
        "bytes": 39633
    },
    {
        "path": "bundle/reviews/PhaseEleven03.periodic.json",
        "sha256": "e7dc2b8f11b115e3bc7f55015c2ebc9e9b8467b76b094aeb63f77cb2b52a1ee7",
        "bytes": 16188
    },
    {
        "path": "bundle/reviews/PhaseEleven04.root.json",
        "sha256": "a4eec905db1f31038a9332f5ab03b483034eafb3665d1b2db1a8b6eb8d261d06",
        "bytes": 8015
    },
    {
        "path": "bundle/reviews/PhaseEleven05.root.json",
        "sha256": "bbbf8f9ce60c3106f28f99614502d0b4e6dbd9db229d0d67890adaf17173a453",
        "bytes": 10005
    },
    {
        "path": "bundle/reviews/Sixth.original_root_peer.json",
        "sha256": "7106a3f5a9db3fe82a97cf9ee989527bbd09bab9f4a2a0ad81f0cfdcd8ca93da",
        "bytes": 9444
    },
    {
        "path": "bundle/reviews/Sixth02.frontier_audit.json",
        "sha256": "2191bba2629e5e136e4a43115fc8b0eafbf070827756fd96ae0726409a58a780",
        "bytes": 22555
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkPhaseElevenTailRestriction.lean",
        "sha256": "4859805ab8489a05fd4b015dba57ed7c128ff4dcfb648b2eb556c15c368c0fac",
        "bytes": 74115
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkPhaseNineCarryRefinement.lean",
        "sha256": "8560eb243bdae7dff05d6880c24b0aa50ff994980633fc9b01c1f70beb626b74",
        "bytes": 87625
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkPhaseNineSixthProfile.lean",
        "sha256": "ed49ddf4a660d58ca09698ed5cbe8976667c0e2367548f2131438b8b45d8d455",
        "bytes": 19698
    },
    {
        "path": "bundle/specification/FIXED622_NATIVE_DISPATCH.json",
        "sha256": "aec88b8428fbd5bb427c2fe3de641688325e515d0826cef7f51b5d2ccadd2364",
        "bytes": 5267
    },
    {
        "path": "bundle/specification/PHASE_ELEVEN_CARRY_TARGET_DESCRIPTOR.json",
        "sha256": "eae44f8ac42a4207f23adc4538ee93c7572cf9662d91ee113521aa50f18fd9d6",
        "bytes": 195166
    }
]
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/phase_eleven_carry_sixth_alpha05_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase_eleven_carry_sixth_alpha05_from_fixed622_v1"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
LOCAL_BRANCH = "e8-native-source/e8-phase-eleven-carry-sixth-alpha05"
COHORT_ID = "phaseelevencarrysixthalpha05"
TARGET_ORDER = [
    "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
    "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
    "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"
]
TARGET_BINDINGS = {
    "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction": {
        "module": "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseElevenTailRestriction.lean",
        "sha256": "4859805ab8489a05fd4b015dba57ed7c128ff4dcfb648b2eb556c15c368c0fac",
        "bytes": 74115,
        "imports": [
            "P196.NeutralNineCap.EightBulkLocalColumns",
            "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
            "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eleven_tail_obstruction",
            "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_nine_fifth_last_not_two",
            "NeutralNineCap.EightBulkPhaseElevenTailRestriction.returning_phase_eight_sixth_last_not_one_or_ten"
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
    "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement": {
        "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseNineCarryRefinement.lean",
        "sha256": "8560eb243bdae7dff05d6880c24b0aa50ff994980633fc9b01c1f70beb626b74",
        "bytes": 87625,
        "imports": [
            "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_late_twenty_restrictions",
            "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_late_twenty_relation",
            "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_head_bound",
            "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_value_restriction",
            "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_eleven_six_tail_obstruction",
            "NeutralNineCap.EightBulkPhaseNineCarryRefinement.returning_phase_nine_fifth_last_carry_restriction"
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
    "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile": {
        "module": "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseNineSixthProfile.lean",
        "sha256": "ed49ddf4a660d58ca09698ed5cbe8976667c0e2367548f2131438b8b45d8d455",
        "bytes": 19698,
        "imports": [
            "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkPhaseNineSixthProfile.returning_phase_nine_upper_sixth_profile"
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
    "printed_endpoints": 10,
    "restored_endpoints": 0,
    "new_endpoints": 10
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
    "printed_endpoints": 10,
    "endpoint_counts": [
        3,
        6,
        1
    ],
    "accepted_dependency_count": 102,
    "per_source_dependency_counts": {
        "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction": 102,
        "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement": 102,
        "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile": 102
    },
    "same_cohort_imports": [
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
            "imports": [
                "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction"
            ]
        },
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",
            "imports": [
                "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
            ]
        }
    ],
    "requires_LocalColumns": True,
    "requires_MovingStencil": False,
    "requires_EvenTerminalBoundary": True,
    "requires_Scalar03": True,
    "original196_to_e8_bridge_proved": False,
    "P196_status": "UNDECIDED",
    "actual622_bound": True,
    "native_consumer_dispatch_closed": True,
    "same_batch_predecessors_require_successful_strict_gates": True,
    "pending_provider_accepted_input": False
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
    need(manifest["schema"] == "e8-phase-eleven-carry-sixth-hosted-static-input-files-v1" and
         manifest["status"] == "EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    need(manifest["input_checkpoint_prefix"] == INPUT_CHECKPOINT and
         manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 88 and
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
         sorted(expected, key=lambda item: item["path"]), "Exact 88-input copy readback differs")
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
               "historical_required_result_intake", "phase_eleven_carry_staging", "original_native_intake",
               "original_partitioned_intake", "base_sibling_intake", "base_sibling_profile",
               "composition_profile"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE and
         new["scope"]["actual622_bound"] is True and new["scope"]["native_consumer_dispatch_closed"] is True,
         "Only the fixed Phase11 Carry05 Sixth02 3/10 scope is allowed")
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
    stage = new["phase_eleven_carry_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL622_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 102 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] ==
         [{"module": TARGET_ORDER[1], "imports": [TARGET_ORDER[0]]},
          {"module": TARGET_ORDER[2], "imports": [TARGET_ORDER[1]]}] and
         stage["same_batch_predecessors_require_successful_strict_gates"] is True and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         stage["pending_provider_accepted_input"] is False and
         stage["endpoint_counts"] == [3, 6, 1] and
         stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all102_required_imports_must_equal_actual_restored_map"] is True,
         "Current exact dependency binding differs")
    specification = read_json(pinned(bundle, {key: STAGING["closed_source_descriptor"][key]
                                            for key in ("path", "sha256", "bytes")}))
    need(specification["schema"] == "e8-phase-eleven-carry-sixth-closed-source-descriptor-v1" and
         specification["status"] == "EXACT_SOURCES_AND_GENUINE_REVIEWS_CLOSED_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 3 and
         specification["scope"]["target_count"] == 3 and
         specification["scope"]["endpoint_count"] == 10 and
         specification["scope"]["endpoint_counts"] == [3, 6, 1] and
         specification["scope"]["same_cohort_imports"] == STAGING["same_cohort_imports"] and
         specification["scope"]["union_dependency_count"] == 102 and
         specification["scope"]["pending_mathematical_imports"] == TARGET_ORDER[:2] and
         specification["scope"]["pending_external_source_dependencies"] == [] and
         specification["scope"]["pending_provider_accepted_input"] is False and
         specification["scope"]["same_batch_predecessors_require_successful_strict_gates"] is True,
         "Closed three-module ten-endpoint descriptor differs")
    cpu = STAGING["source_cpu_decomposition"]
    need(specification["source_cpu_decomposition"] == stage["source_cpu_decomposition"] == cpu and
         stage["cpu_decomposition_source_peer"] == cpu["review_pin"] and
         cpu["module"] == TARGET_ORDER[0] and cpu["exact_source_regions"] == 33 and
         cpu["old_declaration_types"] == 9 and cpu["public_endpoints"] == 3 and
         cpu["new_private_helpers"] == 30 and cpu["measured_performance"] is None,
         "The fixed Phase11 CPU decomposition binding differs")
    cpu_history = specification["source_history"]["previous_phase11_source02"]
    cpu_current = specification["source_history"]["previous_phase11_source03"]
    cpu_subject = {key: cpu_current[key] for key in ("git_blob", "sha256", "bytes")}
    need(cpu["source"] == cpu_subject and
         cpu["original_source"] == STAGING["normalization_sources"][0]["source"] ==
         {key: cpu_history[key] for key in ("git_blob", "sha256", "bytes")} and
         cpu["packet_pin"] == cpu_current["source_packet"],
         "The current provider must preserve the exact failed provider as history")
    pinned(bundle, {"path": cpu["original_path"],
                   **{key: cpu["original_source"][key] for key in ("sha256", "bytes")}})
    cpu_documents = {}
    for kind in ("packet", "contract", "inverse", "api", "dependencies", "review"):
        cpu_documents[kind] = read_json(pinned(bundle, {"path": cpu[kind + "_path"],
            **{key: cpu[kind + "_pin"][key] for key in ("sha256", "bytes")}}))
    cpu_packet = cpu_documents["packet"]
    cpu_contract = cpu_documents["contract"]
    cpu_inverse = cpu_documents["inverse"]
    cpu_api = cpu_documents["api"]
    cpu_dependency = cpu_documents["dependencies"]
    cpu_review = cpu_documents["review"]
    need(cpu_packet["schema"] == "e8-phase-eleven-tail-source03-cpu-decomposition-packet-v1" and
         cpu_packet["status"] == "SOURCE_ONLY_UNCOMPILED_UNACTIVATED" and
         cpu_contract["schema"] == "e8-phase-eleven-tail-source03-cpu-decomposition-contract-v1" and
         cpu_contract["status"] == "SOURCE_ONLY_UNCOMPILED_NO_NATIVE_ACCEPTANCE" and
         {key: cpu_packet["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         cpu_contract["source"] == cpu_inverse["source"] == cpu_api["source"] ==
         cpu_dependency["source"] == cpu_subject and
         cpu_packet["history_source"] == cpu_contract["failed_source"] ==
         cpu_inverse["original"] == cpu_api["failed_source"] == cpu["original_source"] and
         cpu_packet["contract"] == cpu["contract_pin"] and
         cpu_packet["source_inverse"] == cpu["inverse_pin"] and
         cpu_packet["api"] == cpu["api_pin"] and
         cpu_packet["dependencies"] == cpu["dependencies_pin"],
         "Exact CPU-decomposition source, original source or document identities differ")
    need(cpu_inverse["edit_count"] == len(cpu_inverse["edits"]) == 33 and
         cpu_inverse["forward_status"] == cpu_inverse["inverse_status"] == "EXACT" and
         cpu_api["schema"] == "e8-phase-eleven-tail-cpu-decomposition-api-v1" and
         cpu_api["status"] == "EXACT_SOURCE_API_SPANS_UNCOMPILED" and
         cpu_api["public_types_preserved"] == 3 and
         cpu_api["all_old_declaration_types_preserved"] == 9 and
         cpu_api["new_private_helpers"] == 30 and cpu_api["performance_claim"] is None,
         "The exact source inverse or unchanged declaration scope differs")
    cpu_headers = {value["endpoint"].rsplit(".", 1)[-1]: value["source_header"]
                   for value in cpu_current["intended_types"]}
    need(cpu_current["intended_types"] == cpu_history["intended_types"] and
         len(cpu_contract["public_endpoints"]) == 3 and
         {value["name"]: value["type"] for value in cpu_contract["public_endpoints"]} == cpu_headers and
         cpu_contract["existing_types_preserved"] == 9 and
         cpu_contract["imports"] == ["import " + name for name in cpu_current["imports"]] and
         cpu_contract["options"] == cpu_current["options"] and
         cpu_contract["native_limits"] == cpu["original_native_limits"] and
         cpu_contract["native_limits"]["cpu_seconds"] == ORIGINAL_NATIVE_LIMITS["proof_action_cpu_seconds"] and
         cpu_contract["native_limits"]["wall_seconds"] == ORIGINAL_NATIVE_LIMITS["proof_action_wall_seconds"] and
         cpu_contract["native_limits"]["address_space_bytes"] == ORIGINAL_NATIVE_LIMITS["address_space_bytes"] and
         cpu_contract["native_limits"]["threads"] == ORIGINAL_NATIVE_LIMITS["threads"] and
         cpu_contract["native_limits"]["cpu_affinity_count"] == ORIGINAL_NATIVE_LIMITS["cpu_affinity_count"],
         "The original public API, imports, options or native limits changed")
    need(cpu_review["schema"] == cpu["review_schema"] ==
         "e8-phase-eleven-tail-source03-independent-source-review-v1" and
         cpu_review["status"] == cpu["review_status"] ==
         "PASS_SOURCE_API_DECOMPOSITION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         cpu_review["subject"] == cpu["review_subject"] and
         cpu_review["source_packet"] == cpu_review["subject"]["source_packet"] == cpu["packet_pin"] and
         {key: cpu_review["source"][key] for key in ("git_blob", "sha256", "bytes")} == cpu_subject and
         cpu_review["source"]["module"] == TARGET_ORDER[0] and
         cpu_review["source_files"] == [{**cpu_review["source"], "endpoint_count": 3}] and
         cpu_review["checks"] == cpu["review_checks"] and
         cpu_review["check_count"] == cpu["review_check_count"] == 911 and
         cpu_review["public_endpoints"] == cpu_contract["public_endpoints"] and
         cpu_review["blockers"] == cpu_review["source_changes_requested"] == [] and
         all(type(value) is int and value == 0 for value in cpu_review["actions"].values()),
         "The genuine final Phase11 CPU source peer differs")
    need(cpu_review["dependencies"]["records_checked"] ==
         cpu_review["dependencies"]["recursive_project_closure"] == 102 and
         cpu_review["dependencies"]["complete_records_equal"] is True and
         cpu_review["dependencies"]["descriptor"] == cpu["dependencies_pin"] and
         cpu_review["dependencies"]["direct_imports"] == cpu_current["imports"] and
         cpu_review["dependencies"]["pending_external_imports"] ==
         cpu_review["dependencies"]["same_cohort_imports"] == [] and
         cpu_review["dependencies"]["new_source_in_accepted_map"] is False and
         cpu_review["dependencies"]["actual_input"]["pairs"] == 622 and
         cpu_review["dependencies"]["actual_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         all(cpu_review["future"][key] is None for key in
             ("source_freeze", "native_run", "native_job", "object", "accepted_context")) and
         cpu_review["future"]["new_mathematical_acceptance"] is False,
         "The new peer does not establish an accepted provider or a new input")
    need(cpu_dependency["schema"] == "e8-phase-eleven-tail-source03-original-dependency-closure-v1" and
         cpu_dependency["required_project_count"] == 102 and
         cpu_dependency["direct_imports"] == cpu_current["imports"] and
         cpu_dependency["actual_input"]["pairs"] == 622 and
         cpu_dependency["actual_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         cpu_dependency["pending_external_imports"] == cpu_dependency["same_cohort_imports"] == [] and
         cpu_dependency["new_source_in_accepted_map"] is False and
         cpu_dependency["future_source_freeze"] is None and cpu_dependency["future_native_result"] is None,
         "The repaired provider must retain the original102 accepted dependency records")
    scoping = STAGING["source_arithmetic_scoping"]
    scoped_current = specification["source_history"]["previous_phase11_source04"]
    scoped_subject = {key: scoped_current[key] for key in ("git_blob", "sha256", "bytes")}
    need(specification["source_arithmetic_scoping"] == stage["source_arithmetic_scoping"] == scoping and
         stage["arithmetic_scoping_source_peer"] == scoping["review_pin"] and
         scoping["module"] == TARGET_ORDER[0] and scoping["source"] == scoped_subject and
         scoping["previous_source"] == cpu_subject and scoping["exact_source_regions"] == 6 and
         scoping["old_declaration_types"] == 39 and scoping["public_endpoints"] == 3 and
         scoping["new_private_nat_helpers"] == 17 and scoping["closed_numeric_substitutions"] == 57 and
         scoping["measured_performance"] is None and
         scoped_current["intended_types"] == cpu_current["intended_types"] and
         scoped_current["imports"] == cpu_current["imports"] and
         scoped_current["options"] == cpu_current["options"] and
         scoped_current["source_packet"] == scoping["packet_pin"],
         "The source04 scoped-arithmetic binding or unchanged provider API differs")
    pinned(bundle, {"path": scoping["previous_path"],
                   **{key: scoping["previous_source"][key] for key in ("sha256", "bytes")}})
    scoping_documents = {}
    for kind in ("packet", "contract", "inverse", "api", "dependencies", "review", "failure", "assessment"):
        scoping_documents[kind] = read_json(pinned(bundle, {"path": scoping[kind + "_path"],
            **{key: scoping[kind + "_pin"][key] for key in ("sha256", "bytes")}}))
    scoped_packet = scoping_documents["packet"]
    scoped_contract = scoping_documents["contract"]
    scoped_inverse = scoping_documents["inverse"]
    scoped_api = scoping_documents["api"]
    scoped_dependency = scoping_documents["dependencies"]
    scoped_review = scoping_documents["review"]
    need(scoped_packet["schema"] == "e8-phase-eleven-tail-source04-scoped-arithmetic-source-packet-v1" and
         scoped_packet["status"] == "SOURCE_ONLY_UNCOMPILED_NO_NATIVE_ACCEPTANCE" and
         scoped_contract["schema"] == "e8-phase-eleven-tail-source04-scoped-arithmetic-contract-v1" and
         scoped_contract["status"] == "UNCOMPILED_SOURCE_ONLY" and
         {key: scoped_packet["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         scoped_contract["source"] == scoped_inverse["to"] == scoped_api["source"] ==
         scoped_dependency["source"] == scoped_subject and
         scoped_packet["history_source"] == scoped_contract["old_source"] ==
         scoped_inverse["from"] == scoped_api["failed_source"] and
         {key: scoped_inverse["from"][key] for key in ("git_blob", "sha256", "bytes")} == cpu_subject and
         all(scoped_packet[key] == scoping[kind + "_pin"] for key, kind in
             (("contract", "contract"), ("source_inverse", "inverse"), ("api", "api"),
              ("dependencies", "dependencies"), ("failure_context", "failure"), ("assessment", "assessment"))),
         "The current source, failed source or scoped-arithmetic document identities differ")
    need(scoped_inverse["schema"] == "e8-phase-eleven-tail-source04-exact-six-region-inverse-v1" and
         len(scoped_inverse["groups"]) == 6 and scoped_inverse["whole_inverse_pin"] == cpu_subject and
         scoped_api["schema"] == "e8-phase-eleven-tail-source04-scoped-arithmetic-api-v1" and
         scoped_api["status"] == "SOURCE_API_REPAIR_ONLY_UNCOMPILED" and
         scoped_inverse["all_old_types"] == scoped_api["unchanged_old_declaration_types"] and
         len(scoped_api["unchanged_old_declaration_types"]) == 39 and
         len(scoped_api["new_private_nat_helpers"]) == 17 and
         scoped_api["unchanged_imports"] == scoped_current["imports"] and
         scoped_api["no_new_project_import"] is True and scoped_api["native_performance_verified"] is False and
         scoped_packet["source_repair"]["groups"] == 6 and
         scoped_packet["source_repair"]["existing_types_preserved"] == 39 and
         scoped_packet["source_repair"]["closed_scalar_obligations_replaced"] == 57 and
         scoped_packet["source_repair"]["native_performance_verified"] is False,
         "The six-region source-only repair or unchanged declaration scope differs")
    scoped_headers = {value["endpoint"].rsplit(".", 1)[-1]: value["source_header"][:-2]
                      for value in scoped_current["intended_types"]}
    need(all(value["source_header"].endswith(":=") for value in scoped_current["intended_types"]) and
         len(scoped_contract["endpoints"]) == 3 and
         {value["name"]: value["type"] for value in scoped_contract["endpoints"]} == scoped_headers and
         scoped_contract["scope"] == {"modules": 1, "endpoints": 3, "new_public_types": 0,
             "existing_private_or_public_types_preserved": 39, "new_private_helpers": 17} and
         scoped_contract["source_options_changed"] is False and scoped_contract["native_resource_changes"] == 0 and
         scoped_contract["trusted_checker_changes"] == 0 and
         scoped_contract["preserved_downstream_sources"] ==
         [{"module": value["module"], "source_git_blob": value["git_blob"], "modified": False}
          for value in specification["targets"][1:]],
         "The source04 public types, consumer sources or proof limits changed")
    need(scoped_review["schema"] == scoping["review_schema"] ==
         "e8-phase-eleven-tail-source04-independent-root-peer-v1" and
         scoped_review["status"] == scoping["review_status"] ==
         "PASS_INDEPENDENT_MATHEMATICAL_AND_SOURCE_PEER_UNCOMPILED" and
         scoped_review["candidate_commit"] == scoping["review_candidate"] and
         scoped_review["candidate_tree"] == scoping["review_tree"] and
         scoped_review["parent"] == scoping["review_parent"] and
         scoped_review["source_packet"] == scoping["packet_pin"] and
         scoped_review["source"]["module"] == TARGET_ORDER[0] and
         {key: scoped_review["source"][key] for key in ("git_blob", "sha256", "bytes")} == scoped_subject and
         scoped_review["exact_source_inverse"] == scoping["inverse_pin"] and
         scoped_review["independent_checks"] == scoping["review_independent_checks"] ==
         {"source_API_dependency": 662, "whole_candidate_overlay": 279, "full_Library": 514} and
         scoped_review["verification"] == scoping["review_verification"] and
         scoped_review["endpoints"] == scoped_contract["endpoints"] and
         scoped_review["preserved_downstream_sources"] == scoped_contract["preserved_downstream_sources"] and
         all(type(value) is int and value == 0 for value in scoped_review["actions"].values()) and
         all(value is None for value in scoped_review["future"].values()),
         "The genuine source04 root peer or its uncompiled boundary differs")
    need(scoped_review["complete_original_dependency_count"] == 102 and
         scoped_review["original_dependency_records_exact"] is True and
         scoped_review["recursive_dependency_closure_exact"] is True and
         scoped_review["pending_project_imports"] == scoped_review["same_cohort_imports"] == [] and
         all(scoped_review["resource_limits_unchanged"][key] == ORIGINAL_NATIVE_LIMITS[key] for key in
             ("cpu_affinity_count", "address_space_bytes", "proof_action_cpu_seconds", "proof_action_wall_seconds")) and
         scoped_dependency["schema"] == "e8-phase-eleven-tail-source04-original-dependency-closure-v1" and
         scoped_dependency["required_project_count"] == 102 and
         scoped_dependency["complete_original_records"] == cpu_dependency["complete_original_records"] and
         scoped_dependency["required_project_names"] == cpu_dependency["required_project_names"] and
         scoped_dependency["direct_imports"] == scoped_current["imports"] and
         scoped_dependency["actual_input"] == cpu_dependency["actual_input"] and
         scoped_dependency["pending_external_imports"] == scoped_dependency["same_cohort_imports"] == [] and
         scoped_dependency["new_source_in_accepted_map"] is False and
         scoped_dependency["future_source_freeze"] is None and scoped_dependency["future_native_result"] is None,
         "Source04 must preserve all102 complete accepted records and the pending-provider boundary")
    compatibility = STAGING["source_revision_compatibility"]
    need(specification["source_revision_compatibility"] == stage["source_revision_compatibility"] ==
         compatibility and compatibility["schema"] == "e8-phase-eleven-source04-same-cohort-interface-binding-v1" and
         compatibility["original_provider"] == cpu["original_source"] and
         compatibility["current_provider"] == scoped_subject and
         compatibility["previous_provider"] == cpu_subject and
         compatibility["current_source_review"] == scoping["review_pin"] and
         compatibility["preserved_provider_public_types"] == scoped_current["intended_types"] and
         compatibility["unchanged_consumers"] ==
         [{"module": value["module"],
           "source": {key: value[key] for key in ("git_blob", "sha256", "bytes")},
           "source_packet": value["source_packet"], "endpoints": value["endpoints"]}
          for value in specification["targets"][1:]] and
         compatibility["historical_dependency_descriptors_preserved"] is True and
         compatibility["actual_same_cohort_imports"] == STAGING["same_cohort_imports"] and
         compatibility["current_provider_object"] is None and
         compatibility["current_provider_acceptance"] is None and
         compatibility["actual_combined_input"] is None,
         "Historical pending-provider descriptors require the exact reviewed current source revision")
    cellwise = STAGING["source_cellwise_arithmetic"]
    cell_current = specification["source_history"]["previous_phase11_cellwise05"]
    cell_subject = {key: cell_current[key] for key in ("git_blob", "sha256", "bytes")}
    need(specification["source_cellwise_arithmetic"] ==
         stage["source_cellwise_arithmetic"] == cellwise and
         stage["cellwise_arithmetic_source_peer"] == cellwise["review_pin"] and
         cellwise["module"] == TARGET_ORDER[0] and cellwise["source"] == cell_subject and
         cellwise["previous_source"] == scoped_subject and
         cellwise["exact_source_regions"] == 13 and cellwise["old_declaration_types"] == 56 and
         cellwise["public_endpoints"] == 3 and cellwise["unchanged_whole_declarations"] == 44 and
         cellwise["new_private_nat_helpers"] == 19 and cellwise["changed_private_bodies"] == 12 and
         cellwise["public_proofs_changed"] == 0 and cellwise["measured_performance"] is None and
         cell_current["intended_types"] == scoped_current["intended_types"] and
         cell_current["imports"] == scoped_current["imports"] and
         cell_current["options"] == scoped_current["options"] and
         cell_current["source_packet"] == cellwise["packet_pin"],
         "The source05 cellwise-arithmetic binding or unchanged provider API differs")
    pinned(bundle, {"path": cellwise["previous_path"],
                   **{key: cellwise["previous_source"][key] for key in ("sha256", "bytes")}})
    cell_documents = {}
    for kind in ("packet", "contract", "inverse", "api", "dependencies", "dependency_inverse",
                 "review", "failure", "assessment"):
        cell_documents[kind] = read_json(pinned(bundle, {"path": cellwise[kind + "_path"],
            **{key: cellwise[kind + "_pin"][key] for key in ("sha256", "bytes")}}))
    cell_packet = cell_documents["packet"]
    cell_contract = cell_documents["contract"]
    cell_inverse = cell_documents["inverse"]
    cell_api = cell_documents["api"]
    cell_dependency = cell_documents["dependencies"]
    cell_dependency_inverse = cell_documents["dependency_inverse"]
    cell_review = cell_documents["review"]
    need(cell_packet["schema"] == "e8-phase-eleven-tail-source05-cellwise-arithmetic-source-packet-v1" and
         cell_packet["status"] == "SOURCE_ONLY_UNCOMPILED_NO_NATIVE_ACCEPTANCE" and
         cell_contract["schema"] == "e8-phase-eleven-tail-source05-cellwise-arithmetic-contract-v1" and
         cell_contract["status"] == "UNCOMPILED_SOURCE_ONLY" and
         {key: cell_packet["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         cell_contract["source"] == cell_inverse["after"] == cell_api["source"] ==
         cell_dependency["source"] == cell_subject and
         cell_packet["source_files"] == [{**cell_packet["source"], "endpoint_count": 3}] and
         cell_packet["history_source"] == cell_contract["old_source"] ==
         cell_inverse["before"] == cell_api["history_source"] == scoped_subject and
         cell_packet["history_source_packet"] == scoping["packet_pin"] and
         cell_packet["reused_source04_peer"] == cell_api["reused_independent_source_peer"] ==
         scoping["review_pin"] and
         all(cell_packet[key] == cellwise[kind + "_pin"] for key, kind in
             (("contract", "contract"), ("source_inverse", "inverse"), ("api", "api"),
              ("dependencies", "dependencies"), ("dependency_inverse", "dependency_inverse"),
              ("failure_provenance", "failure"), ("arithmetic_assessment", "assessment"))),
         "The source05 current/history source and exact document identities differ")
    need(cell_inverse["schema"] == "e8-phase-eleven-tail-source05-exact-source-inverse-v1" and
         len(cell_inverse["groups"]) == 13 and
         cell_inverse["forward_result"] == cell_subject and
         cell_inverse["inverse_result"] == scoped_subject and
         cell_inverse["all_other_source_bytes_identical"] is True and
         [item["kind"] for item in cell_inverse["groups"]] ==
         ["insert_private_nat_helpers"] + ["replace_private_proof_body"] * 12 and
         cell_api["schema"] == "e8-phase-eleven-tail-source05-cellwise-arithmetic-api-v1" and
         cell_api["status"] == "SOURCE_ONLY_UNCOMPILED" and
         len(cell_api["unchanged_declaration_types"]) == 56 and
         len(cell_api["unchanged_whole_declarations"]) == 44 and
         len(cell_api["new_private_nat_helpers"]) == 19 and
         len(cell_api["changed_private_proof_bodies"]) == 12 and
         cell_api["unchanged_imports"] == ["import " + name for name in cell_current["imports"]] and
         cell_api["inherited_exact_api"] == scoping["api_pin"] and
         cell_api["public_proof_suffix"]["byte_exact"] is True and
         cell_api["no_new_project_import"] is True and cell_api["native_performance_verified"] is False,
         "The thirteen-region source05 repair or preserved types and imports differ")
    cell_repair = cell_packet["source_repair"]
    need(cell_repair == {"exact_regions": 13, "private_proof_bodies_replaced": 12,
             "new_nat_only_helpers": 19, "all_existing_declaration_types_preserved": 56,
             "whole_declarations_unchanged": 44, "all_public_proofs_unchanged": 3,
             "original_scalar_helper_bodies_unchanged": 18,
             "existing_scoped_arithmetic_helpers_unchanged": 17,
             "common_list_and_terminal_helpers_unchanged": 3,
             "source_omega_before": 56, "source_omega_after": 56,
             "rewritten_body_omega_calls": 0, "new_omega_max_Nat_variables": 4,
             "new_omega_max_proof_premises": 4, "new_omega_max_quotient_remainder_terms": 2,
             "OOM_declaration_location": None, "OOM_cause_identified": False,
             "native_performance_verified": False} and
         cell_packet["scope"] == {"modules": 1, "endpoints": 3, "additional_public_statements": 0,
             "all_original_mathematical_premises_unchanged": True,
             "complete_original_records": 102, "accepted_input_pairs": 622, "new_pending_imports": 0,
             "source_preparation_authored": False, "Carry_modified": False, "Sixth_modified": False},
         "Source05 repair scope or unmeasured OOM boundary differs")
    cell_headers = {value["endpoint"].rsplit(".", 1)[-1]: value["source_header"][:-2]
                    for value in cell_current["intended_types"]}
    need(all(value["source_header"].endswith(":=") for value in cell_current["intended_types"]) and
         len(cell_contract["endpoints"]) == 3 and
         cell_api["public_endpoints"] == cell_contract["endpoints"] and
         {value["name"]: value["type"] for value in cell_contract["endpoints"]} == cell_headers and
         cell_contract["scope"] == {"modules": 1, "endpoints": 3, "new_public_types": 0,
             "existing_private_or_public_types_preserved": 56, "existing_whole_declarations_preserved": 44,
             "new_private_nat_helpers": 19, "changed_private_bodies": 12, "public_proofs_changed": 0} and
         cell_contract["source_options_changed"] is False and
         cell_contract["native_resource_changes"] == cell_contract["trusted_checker_changes"] == 0 and
         cell_contract["preserved_downstream_sources"] ==
         [{"module": value["module"], "source_git_blob": value["git_blob"], "modified": False}
          for value in specification["targets"][1:]] and
         all(type(value) is int and value == 0 for value in cell_packet["actions"].values()) and
         all(type(value) is int and value == 0 for value in cell_contract["actions"].values()) and
         all(value is None for value in cell_packet["future"].values()) and
         all(value is None for value in cell_contract["future"].values()),
         "Source05 public statements, unchanged consumers or uncompiled boundaries differ")
    need(cell_dependency["schema"] == "e8-phase-eleven-tail-source05-original-dependency-closure-v1" and
         cell_dependency["status"] == "EXACT_ORIGINAL622_RECORDS_CELLWISE_ARITHMETIC_SOURCE_ONLY_UNCOMPILED" and
         cell_dependency["required_project_count"] == 102 and
         cell_dependency["complete_original_records"] == scoped_dependency["complete_original_records"] and
         cell_dependency["required_project_names"] == scoped_dependency["required_project_names"] and
         cell_dependency["direct_imports"] == cell_current["imports"] and
         cell_dependency["actual_input"] == scoped_dependency["actual_input"] and
         cell_dependency["pending_external_imports"] == cell_dependency["same_cohort_imports"] == [] and
         cell_dependency["new_source_in_accepted_map"] is False and
         cell_dependency["future_source_freeze"] is None and cell_dependency["future_native_result"] is None and
         all(cell_dependency.get(key) == scoped_dependency.get(key)
             for key in set(cell_dependency) | set(scoped_dependency)
             if key not in {"schema", "status", "source"}),
         "Source05 must preserve all102 complete accepted records and the pending-provider boundary")
    need(cell_dependency_inverse["schema"] == "e8-phase-eleven-tail-source05-dependency-exact-inverse-v1" and
         cell_dependency_inverse["baseline"] == scoping["dependencies_pin"] and
         cell_dependency_inverse["after"] == cellwise["dependencies_pin"] and
         cell_dependency_inverse["records"] == 102 and
         cell_dependency_inverse["all_complete_original_records_unchanged"] is True and
         cell_dependency_inverse["groups"] ==
         [{"path": [key], "before": scoped_dependency[key], "after": cell_dependency[key]}
          for key in ("schema", "status", "source")],
         "Source05 dependency descriptor may change only its three exact identity roots")
    need(cell_review["schema"] == cellwise["review_schema"] ==
         "e8-phase-eleven-tail-source05-independent-source-review-v1" and
         cell_review["status"] == cellwise["review_status"] ==
         "PASS_SOURCE_MATHEMATICS_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         cell_review["candidate"] == cellwise["review_candidate"] and
         cell_review["candidate"]["tree"] == cellwise["review_tree"] and
         cell_review["candidate"]["parent"] == cellwise["review_parent"] and
         cell_review["module"] == TARGET_ORDER[0] and cell_review["source"] == cell_subject and
         cell_review["source_packet"] == cellwise["packet_pin"] and
         cell_review["source_history"]["source"] == scoped_subject and
         cell_review["source_history"]["genuine_reused_peer"] == scoping["review_pin"] and
         cell_review["checks"] == cellwise["review_checks"] and
         cell_review["checks"]["count"] == 439 and cell_review["checks"]["all_pass"] is True and
         cell_review["exact_derivation"] == cellwise["review_derivation"] and
         cell_review["exact_derivation"]["inverse"] == cellwise["inverse_pin"] and
         cell_review["exact_derivation"]["whole_forward_and_inverse_exact"] is True and
         cell_review["public_endpoints"] == cell_review["public_types"] == cell_contract["endpoints"] and
         cell_review["blockers"] == cell_review["source_changes_requested"] == [],
         "The genuine source05 root source peer or its exact subject differs")
    need(cell_review["dependency_scope"] == cellwise["review_dependency_scope"] and
         cell_review["dependency_scope"]["complete_original_records"] == 102 and
         cell_review["dependency_scope"]["direct_imports"] == cell_current["imports"] and
         cell_review["dependency_scope"]["dependencies"] == cellwise["dependencies_pin"] and
         cell_review["dependency_scope"]["accepted_input"]["pairs"] == 622 and
         cell_review["dependency_scope"]["accepted_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         cell_review["dependency_scope"]["pending_external_imports"] ==
         cell_review["dependency_scope"]["same_cohort_imports"] == [] and
         cell_review["dependency_scope"]["new_input_union"] is False and
         cell_review["arithmetic_scope"] == cellwise["review_arithmetic_scope"] and
         cell_review["arithmetic_scope"]["memory_use_measured"] is False and
         cell_review["arithmetic_scope"]["native_performance_verified"] is False and
         cell_review["resource_limits"] == cellwise["review_resource_limits"] == cell_packet["resources"] and
         all(cell_review["resource_limits"][key] == ORIGINAL_NATIVE_LIMITS[key] for key in
             ("cpu_affinity_count", "address_space_bytes", "proof_action_cpu_seconds", "proof_action_wall_seconds")) and
         cell_review["imports_options_and_trusted_checkers_unchanged"] is True and
         cell_review["source_prohibited_constructs_absent"] is True and
         all(type(cell_review[key]) is int and cell_review[key] == 0 for key in
             ("compiler_invocations", "original_acquisitions", "mathematical_acceptance")) and
         all(value is None for value in cell_review["future"].values()),
         "Source05 review must retain the exact input, resource caps and uncompiled boundary")
    cell_compatibility = STAGING["source_cellwise_compatibility"]
    need(specification["source_cellwise_compatibility"] ==
         stage["source_cellwise_compatibility"] == cell_compatibility and
         cell_compatibility["schema"] == "e8-phase-eleven-source05-same-cohort-interface-binding-v1" and
         cell_compatibility["previous_provider"] == scoped_subject and
         cell_compatibility["current_provider"] == cell_subject and
         cell_compatibility["current_source_review"] == cellwise["review_pin"] and
         cell_compatibility["preserved_provider_public_types"] == cell_current["intended_types"] and
         cell_compatibility["unchanged_consumers"] == compatibility["unchanged_consumers"] and
         cell_compatibility["historical_dependency_descriptors_preserved"] is True and
         cell_compatibility["actual_same_cohort_imports"] == STAGING["same_cohort_imports"] and
         cell_compatibility["current_provider_object"] is None and
         cell_compatibility["current_provider_acceptance"] is None and
         cell_compatibility["actual_combined_input"] is None,
         "The cellwise provider revision must preserve the exact pending consumer interfaces")
    alpha = STAGING["source_strict_alpha_repair"]
    alpha_current = specification["targets"][0]
    alpha_subject = {key: alpha_current[key] for key in ("git_blob", "sha256", "bytes")}
    need(specification["source_strict_alpha_repair"] ==
         stage["source_strict_alpha_repair"] == alpha and
         stage["strict_alpha_source_peer"] == alpha["review_pin"] and
         alpha["schema"] == "e8-phase-eleven-strict-alpha05-preparation-supplier-v1" and
         alpha["module"] == TARGET_ORDER[0] and alpha["source"] == alpha_subject and
         alpha["previous_source"] == cell_subject and
         alpha_current["source_packet"] == alpha["packet_pin"] and
         alpha_current["intended_types"] == cell_current["intended_types"] and
         alpha_current["imports"] == cell_current["imports"] and
         alpha_current["options"] == cell_current["options"],
         "The current alpha05 provider or its unchanged public interface differs")
    pinned(bundle, {"path": alpha["previous_path"],
                   **{key: alpha["previous_source"][key] for key in ("sha256", "bytes")}})
    pinned(bundle, {"path": alpha["diagnostic_path"],
                   **{key: alpha["diagnostic_pin"][key] for key in ("sha256", "bytes")}})
    alpha_documents = {}
    for kind in ("packet", "contract", "inverse", "api", "dependencies", "dependency_inverse",
                 "diagnostic_mapping", "failure", "review", "review_checks"):
        alpha_documents[kind] = read_json(pinned(bundle, {"path": alpha[kind + "_path"],
            **{key: alpha[kind + "_pin"][key] for key in ("sha256", "bytes")}}))
    alpha_packet = alpha_documents["packet"]
    alpha_contract = alpha_documents["contract"]
    alpha_inverse = alpha_documents["inverse"]
    alpha_api = alpha_documents["api"]
    alpha_dependency = alpha_documents["dependencies"]
    alpha_dependency_inverse = alpha_documents["dependency_inverse"]
    alpha_mapping = alpha_documents["diagnostic_mapping"]
    alpha_review = alpha_documents["review"]
    alpha_checks = alpha_documents["review_checks"]
    need(alpha_packet["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-source-packet-v1" and
         alpha_packet["status"] == "SOURCE_ONLY_STRICT_LINTER_ALPHA_REPAIR_UNCOMPILED" and
         alpha_packet["source"] == alpha_contract["source"] == alpha_inverse["revised"] ==
         alpha_api["source"] == alpha_dependency["source"] == alpha_subject and
         alpha_packet["original_source"] == alpha_contract["previous_source"] ==
         alpha_inverse["original"] == alpha_api["original_source"] == cell_subject and
         alpha_packet["original_source_packet"] == cellwise["packet_pin"] and
         alpha_packet["original_mathematical_peer"] == cellwise["review_pin"] and
         alpha_packet["original_strict_diagnostic"] == alpha["diagnostic_pin"] and
         alpha_packet["repair"] == alpha["repair"] and
         len(alpha_packet["source_files"]) == 1 and
         {key: alpha_packet["source_files"][0][key] for key in ("git_blob", "sha256", "bytes")} ==
         alpha_subject and alpha_packet["source_files"][0]["module"] == TARGET_ORDER[0] and
         alpha_packet["source_files"][0]["canonical_path"] == alpha_current["path"] and
         alpha_packet["source_files"][0]["direct_imports"] == alpha_current["imports"] and
         alpha_packet["source_files"][0]["endpoints"] == alpha_current["endpoints"] and
         all(alpha_packet[key] == alpha[kind + "_pin"] for key, kind in
             (("contract", "contract"), ("exact_source_inverse", "inverse"), ("api", "api"),
              ("dependencies", "dependencies"), ("dependency_inverse", "dependency_inverse"),
              ("diagnostic_mapping", "diagnostic_mapping"), ("failure_context", "failure"))),
         "The exact alpha05 source, predecessor or document identities differ")
    need(alpha_inverse["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-exact-source-inverse-v1" and
         alpha_inverse["region_count"] == len(alpha_inverse["regions"]) == 42 and
         alpha_inverse["whole_forward_exact"] is True and alpha_inverse["whole_inverse_exact"] is True and
         alpha_inverse["total_bytes_added"] == 42 and alpha_inverse["lines_added"] == 0 and
         all(item["new_text"] == "_" + item["old_text"] and
             item["unique_old_identifier_occurrence"] is True and item["fresh_new_identifier"] is True
             for item in alpha_inverse["regions"]) and
         alpha_contract["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-source-contract-v1" and
         alpha_contract["exact_source_edits"] == 42 and alpha_contract["changed_private_headers"] == 26 and
         alpha_contract["new_declarations"] == alpha_contract["removed_declarations"] == 0 and
         alpha_contract["all75_declaration_types_alpha_identical"] is True and
         alpha_contract["all75_proof_or_definition_bodies_byte_exact"] is True and
         alpha_contract["all3_public_declarations_byte_exact"] is True and
         alpha_contract["imports_options_prints_unchanged"] is True and
         alpha_contract["capture_avoiding"] is True and alpha_contract["renamed_named_argument_calls"] == 0 and
         alpha_contract["changes_to_limits"] == alpha_contract["new_accepted_results"] == 0,
         "The alpha repair must add exactly42 capture-avoiding underscores and change no proof")
    need(alpha_api["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-complete-declaration-api-v1" and
         alpha_api["declaration_count"] == len(alpha_api["declarations"]) == 75 and
         alpha_api["changed_private_headers"] == 26 and alpha_api["byte_identical_bodies"] == 75 and
         alpha_api["complete_unchanged_declarations"] == 49 and alpha_api["macro_count"] == 11 and
         all(item["alpha_equivalent"] is True and item["proof_body_byte_exact"] is True and
             item["all_renames_in_header"] is True for item in alpha_api["declarations"]) and
         alpha_api["direct_imports"] == alpha_current["imports"] and
         alpha_api["options"] == alpha_current["options"] and
         alpha_api["public_types"] ==
         [{"endpoint": item["endpoint"], "type": item["source_header"], "byte_exact": True}
          for item in alpha_current["intended_types"]] and
         alpha_api["named_argument_scan"] == {"candidate_named_argument_forms": 0,
              "old_named_argument_forms": 0, "affected_private_call_sites": 26,
              "all_positional_calls_unchanged": True} and
         alpha_api["no_removed_premises"] is True and alpha_api["no_algorithm_change"] is True and
         alpha_api["no_option_change"] is True and alpha_api["no_new_axioms_or_admissions"] is True and
         alpha_mapping["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-diagnostic-mapping-v1" and
         alpha_mapping["original_source"] == cell_subject and alpha_mapping["new_source"] == alpha_subject and
         alpha_mapping["original_strict_log"] == alpha["diagnostic_pin"] and
         alpha_mapping["error_count"] == len(alpha_mapping["entries"]) == 42 and
         alpha_mapping["other_error_kinds"] == [] and alpha_mapping["new_mathematical_acceptance"] == 0,
         "The alpha05 complete type/body/callsite API or exact diagnostic mapping differs")
    need(alpha_dependency["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-dependencies-v1" and
         alpha_dependency["status"] == "SOURCE_ONLY_ALPHA_REPAIR_ORIGINAL622_RECORDS_UNCHANGED_UNCOMPILED" and
         alpha_dependency["required_project_count"] == 102 and
         all(alpha_dependency.get(key) == cell_dependency.get(key)
             for key in set(alpha_dependency) | set(cell_dependency)
             if key not in {"schema", "status", "source"}) and
         alpha_dependency_inverse["schema"] ==
         "e8-phase-eleven-tail-strict-alpha-repair05-dependency-metadata-inverse-v1" and
         alpha_dependency_inverse["original"] == cellwise["dependencies_pin"] and
         alpha_dependency_inverse["revised"] == alpha["dependencies_pin"] and
         alpha_dependency_inverse["changed_fields"] == ["schema", "status", "source"] and
         alpha_dependency_inverse["old_values"] ==
         {key: cell_dependency[key] for key in ("schema", "status", "source")} and
         alpha_dependency_inverse["new_values"] ==
         {key: alpha_dependency[key] for key in ("schema", "status", "source")} and
         alpha_dependency_inverse["all_other_fields_exact"] is True and
         alpha_dependency_inverse["all102_complete_original_records_exact"] is True,
         "Alpha05 must preserve every complete original622 dependency record")
    need(alpha_review["schema"] == alpha["review_schema"] ==
         "e8-phase-eleven-tail-strict-alpha-repair05-independent-source-review-v1" and
         alpha_review["status"] == alpha["review_status"] ==
         "PASS_SOURCE_API_ALPHA_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         alpha_review["subject"] == alpha["review_subject"] and
         alpha_review["subject"]["candidate"] == alpha["source_candidate"] and
         alpha_review["subject"]["tree"] == alpha["source_tree"] and
         alpha_review["subject"]["source_packet"] == alpha["packet_pin"] and
         alpha_review["source"] == alpha_subject and alpha_review["source_packet"] == alpha["packet_pin"] and
         alpha_review["original_source"] == cell_subject and
         alpha_review["reused_mathematical_source_peer"] == cellwise["review_pin"] and
         alpha_review["checks"] == alpha["review_checks"] and
         {key: alpha_review["checks"][key] for key in ("git_blob", "sha256", "bytes")} ==
         alpha["review_checks_pin"] and alpha_review["checks"]["all_pass"] is True and
         alpha_review["check_count"] == alpha_review["checks"]["count"] == alpha["review_check_count"] == 1756 and
         alpha_review["exact_alpha_repair"] == alpha["review_exact_repair"] and
         alpha_review["exact_alpha_repair"]["inverse"] == alpha["inverse_pin"] and
         alpha_review["public_types"] ==
         [{"name": item["endpoint"].rsplit(".", 1)[-1], "type": item["source_header"]}
          for item in alpha_current["intended_types"]] and
         alpha_review["dependencies"] == alpha["review_dependency_scope"] and
         alpha_review["dependencies"]["descriptor"] == alpha["dependencies_pin"] and
         alpha_review["dependencies"]["records_checked"] == 102 and
         alpha_review["dependencies"]["computed_transitive_closure"] == 102 and
         alpha_review["dependencies"]["accepted_input"]["pairs"] == 622 and
         alpha_review["dependencies"]["accepted_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         alpha_review["blockers"] == alpha_review["source_changes_requested"] == [],
         "The genuine alpha05 independent peer or its exact source/API subject differs")
    need(alpha_checks["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-independent-checks-v1" and
         alpha_checks["source"] == alpha_subject and alpha_checks["source_packet"] == alpha["packet_pin"] and
         alpha_checks["check_count"] == len(alpha_checks["checks"]) == 1756 and
         all(item["pass"] is True for item in alpha_checks["checks"]) and
         alpha_checks["compiler_invocations"] == alpha_checks["accepted_results"] == 0 and
         alpha_review["unchanged_cohort"] == alpha_packet["unchanged_cohort_modules"] ==
         [{"module": item["module"], "source": {key: item[key] for key in ("git_blob", "sha256", "bytes")},
           "endpoints": len(item["endpoints"])} for item in specification["targets"][1:]] and
         alpha_review["resources"] == alpha_packet["resources"] == alpha_contract["resources"] == alpha["resources"] and
         all(alpha["resources"][key] == ORIGINAL_NATIVE_LIMITS[key] for key in
             ("cpu_affinity_count", "address_space_bytes", "proof_action_cpu_seconds", "proof_action_wall_seconds")) and
         all(type(value) is int and value == 0 for value in alpha_review["actions"].values()) and
         alpha_review["future"]["mathematical_acceptance"] == 0 and
         all(value is None for key, value in alpha_review["future"].items() if key != "mathematical_acceptance") and
         all(value is None for value in alpha_packet["future"].values()),
         "Alpha05 must retain unchanged consumers/resources and an uncompiled review boundary")
    alpha_compatibility = STAGING["source_alpha_compatibility"]
    need(specification["source_alpha_compatibility"] ==
         stage["source_alpha_compatibility"] == alpha_compatibility and
         alpha_compatibility["schema"] == "e8-phase-eleven-alpha05-same-cohort-interface-binding-v1" and
         alpha_compatibility["previous_provider"] == cell_subject and
         alpha_compatibility["current_provider"] == alpha_subject and
         alpha_compatibility["current_source_review"] == alpha["review_pin"] and
         alpha_compatibility["preserved_provider_public_types"] == alpha_current["intended_types"] and
         alpha_compatibility["unchanged_consumers"] == cell_compatibility["unchanged_consumers"] and
         alpha_compatibility["historical_dependency_descriptors_preserved"] is True and
         alpha_compatibility["actual_same_cohort_imports"] == STAGING["same_cohort_imports"] and
         alpha_compatibility["current_provider_object"] is None and
         alpha_compatibility["current_provider_acceptance"] is None and
         alpha_compatibility["actual_combined_input"] is None,
         "The alpha05 provider must preserve the exact pending consumer interfaces")
    original = specification["source_history"]["provider_original_target"]
    target = TARGET_BINDINGS[TARGET_ORDER[0]]
    item = STAGING["mathematical_review"]
    report = read_json(pinned(bundle, {key: item[key] for key in ("path", "sha256", "bytes")}))
    need(report["schema"] == item["schema"] ==
         "e8-phase-eleven-tail-independent-source-review-v1" and
         report["status"] == item["status"] ==
         "PASS_SOURCE_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         report["source"]["module"] == TARGET_ORDER[0] and
         {key: report["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         {key: original[key] for key in ("git_blob", "sha256", "bytes")} == item["source"] and
         report["source_packet"] == item["source_packet"] == original["source_packet"] and
         report["checks"] == item["checks"] and
         report["source_files"] == [report["source"]],
         "Genuine complete PhaseElevenTail source/API peer differs")
    need(report["scope"]["modules"] == 1 and report["scope"]["endpoints"] == 3 and
         report["scope"]["actual_input_pairs"] == 622 and
         report["scope"]["complete_accepted_dependency_records"] == 102 and
         report["scope"]["source_only"] is True and
         report["public_endpoints"] == target["endpoints"] and
         [value["name"] for value in report["new_public_types"]] == target["endpoints"] and
         [value["text"] for value in report["new_public_types"]] ==
         [value["source_header"] + " by" for value in original["intended_types"]] and
         report["dependencies"]["complete_record_count"] == 102 and
         report["dependencies"]["complete_records_equal_to_actual_map"] is True and
         report["dependencies"]["recursive_project_set_exact"] is True and
         report["dependencies"]["direct_imports"] == target["imports"] and
         report["dependencies"]["pending_internal_imports"] == [] and
         report["dependencies"]["consumer_in_actual_map"] is False and
         report["dependencies"]["actual_input"]["map_pair_count"] == 622 and
         report["dependencies"]["actual_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"],
         "Genuine peer three-endpoint or complete original102 dependency scope differs")
    need(all(report["verdict"][key] is None for key in
             ("mathematical_or_specification_blocker", "accepted_api_binding_blocker", "custody_blocker")) and
         all(report["verdict"][key] is False for key in
             ("source_correction_requested", "source_changed", "compiler_verified", "native_acceptance")) and
         type(report["new_mathematical_acceptance"]) is int and report["new_mathematical_acceptance"] == 0 and
         all(type(value) is int and value == 0 for value in report["actions"].values()),
         "Genuine source peer requests a correction or exceeds the source-only boundary")
    source_packet = read_json(regular(bundle, "packets/PhaseEleven.SOURCE_PACKET.json"))
    contract = read_json(regular(bundle, "contracts/PhaseEleven.json"))
    need(source_packet["schema"] == "e8-phase-eleven-tail-source-packet-v1" and
         source_packet["status"] == "SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEW_PENDING" and
         source_packet["source"] == report["source"] and
         source_packet["scope"]["new_modules"] == 1 and source_packet["scope"]["endpoints"] == 3 and
         source_packet["scope"]["complete_accepted_dependency_records"] == 102 and
         source_packet["scope"]["actual_input_pairs"] == 622 and
         source_packet["scope"]["pending_internal_imports"] == [] and
         source_packet["compiler_helper_or_census"] is False and
         source_packet["original_apis_or_opaque_payloads"] is False and
         source_packet["accepted_proof_replay"] is False and source_packet["ref_mutation"] is False and
         contract["schema"] == "e8-phase-eleven-tail-contract-v1" and
         contract["status"] == "SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEW_PENDING" and
         contract["module"] == TARGET_ORDER[0] and contract["source"] == item["source"] and
         contract["endpoint_count"] == 3 and contract["endpoints"] == report["new_public_types"] and
         contract["input"]["actual_pairs"] == 622 and contract["input"]["complete_project_records"] == 102 and
         contract["input"]["direct_imports"] == target["imports"] and contract["input"]["pending_imports"] == [],
         "Exact original PhaseElevenTail source packet or three-endpoint contract differs")
    source_dependencies = read_json(regular(bundle, "dependencies/PhaseEleven.ACCEPTED_DEPENDENCIES.json"))
    need(source_dependencies["schema"] == "e8-phase-eleven-tail-accepted-dependencies-v1" and
         source_dependencies["status"] == "SOURCE_ONLY_UNCOMPILED" and
         source_dependencies["consumer_module"] == TARGET_ORDER[0] and
         source_dependencies["source"] == item["source"] and
         source_dependencies["direct_imports"] == target["imports"] and
         source_dependencies["project_recursive_count"] == 102 and
         source_dependencies["actual_input"]["map_pair_count"] == 622 and
         source_dependencies["actual_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         source_dependencies["all_declared_project_imports_recursively_present"] is True and
         source_dependencies["pending_internal_imports"] == [] and
         all(source_dependencies[key] is False for key in
             ("target_present_in_actual_map", "new_actual_input_map_created",
              "original_objects_or_opaque_parts_read", "accepted_proofs_rebuilt_or_replayed")),
         "Original source dependency descriptor differs")
    carry_item = STAGING["carry_mathematical_review"]
    carry_report = read_json(pinned(bundle, {key: carry_item[key]
                                            for key in ("path", "sha256", "bytes")}))
    need(carry_report["schema"] == carry_item["schema"] ==
         "e8-phase-nine-carry-refinement-source03-independent-review-v1" and
         carry_report["status"] == carry_item["status"] ==
         "PASS_SOURCE_API_INSERTION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         carry_report["source"]["module"] == TARGET_ORDER[1] and
         {key: carry_report["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         carry_item["source"] and
         carry_report["source_packet"] == carry_item["source_packet"] and
         carry_report["checks"] == carry_item["checks"] and
         carry_report["source_files"] == [carry_report["source"]] and
         carry_report["reused_prior_reviews"] == carry_item["reused_prior_reviews"] and
         carry_report["scope"]["total_public_endpoints"] == 6 and
         carry_report["scope"]["new_public_endpoints"] == 2 and
         carry_report["scope"]["original102_full_records_preserved"] is True and
         carry_report["scope"]["logical_import_count"] == 103 and
         carry_report["scope"]["compatible_native_input"] is None and
         carry_report["blockers"] == carry_report["source_changes_requested"] == [] and
         all(type(value) is int and value == 0 for value in carry_report["actions"].values()),
         "Original Carry source03 mathematical peer or inherited source02/source01 authority differs")
    carry_headers = {item["endpoint"].rsplit(".", 1)[-1]: item["source_header"] + " by"
                     for item in specification["targets"][1]["intended_types"]}
    need(len(carry_report["new_public_types"]) == 2 and
         all(carry_headers[item["name"].rsplit(".", 1)[-1]] == item["text"]
             for item in carry_report["new_public_types"]),
         "The original Carry peer's two new types differ from the preserved six-type source")
    need(specification["normalization_sources"] == STAGING["normalization_sources"] and
         len(STAGING["normalization_sources"]) == 2,
         "Fixed normalization subjects differ")
    normalized_dependencies = []
    for index, item in enumerate(STAGING["normalization_sources"]):
        name = TARGET_ORDER[index]
        target = TARGET_BINDINGS[name]
        historical = (specification["source_history"]["previous_phase11_source02"] if index == 0 else
                      specification["source_history"]["previous_carry04_source"])
        subject = {key: historical[key] for key in ("git_blob", "sha256", "bytes")}
        need(item["module"] == name and item["source"] == subject and
             item["endpoints"] == [3, 6][index],
             "Normalization target order or exact source differs")
        original_path = pinned(bundle, {"path": item["original_path"],
            "sha256": item["original_source"]["sha256"], "bytes": item["original_source"]["bytes"]})
        need(original_path.stat().st_size == [38139, 80477][index],
             "Complete historical mathematical source differs")
        normalized_packet = read_json(pinned(bundle, {"path": item["packet_path"],
            **{key: item["packet_pin"][key] for key in ("sha256", "bytes")}}))
        normalized_contract = read_json(pinned(bundle, {"path": item["contract_path"],
            **{key: item["contract_pin"][key] for key in ("sha256", "bytes")}}))
        normalized_inverse = read_json(pinned(bundle, {"path": item["inverse_path"],
            **{key: item["inverse_pin"][key] for key in ("sha256", "bytes")}}))
        normalized_api = read_json(pinned(bundle, {"path": item["api_path"],
            **{key: item["api_pin"][key] for key in ("sha256", "bytes")}}))
        normalized_dependency = read_json(pinned(bundle, {"path": item["dependencies_path"],
            **{key: item["dependencies_pin"][key] for key in ("sha256", "bytes")}}))
        need({key: normalized_packet["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
             normalized_contract["source"] == normalized_inverse["current"] ==
             normalized_api["source"] == normalized_dependency["source"] == subject and
             normalized_contract["module"] == name and
             normalized_contract["original_source"] == normalized_inverse["original"] ==
             normalized_api["original"] == item["original_source"] and
             normalized_inverse["groups"] == len(normalized_inverse["edits"]) ==
             item["inverse_regions"] == [102, 213][index] and
             normalized_inverse["normalized_fact_sites"] == item["normalized_facts"] == [99, 204][index] and
             normalized_inverse["physical_expression_sites"] == item["physical_expressions"] == [3, 9][index] and
             normalized_inverse["forward_exact"] is True and normalized_inverse["reverse_exact"] is True and
             type(normalized_inverse["public_statement_changes"]) is int and
             normalized_inverse["public_statement_changes"] == 0 and
             type(normalized_inverse["proof_term_selector_changes"]) is int and
             normalized_inverse["proof_term_selector_changes"] == 0,
             "Exact source normalization inverse, original proof selectors, or public types differ")
        headers = {value["endpoint"].rsplit(".", 1)[-1]: value["source_header"] + " by"
                   for value in specification["targets"][index]["intended_types"]}
        need(len(normalized_contract["public_types"]) == item["endpoints"] and
             {value["name"].rsplit(".", 1)[-1]: value["text"]
              for value in normalized_contract["public_types"]} == headers and
             normalized_dependency["direct_imports"] == target["imports"],
             "Original three and six theorem types or direct imports changed")
        normalized_dependencies.append(normalized_dependency)
    provider_dependency, carry_dependency = normalized_dependencies
    need(provider_dependency["schema"] == "e8-phase-eleven-tail-source02-original-dependency-closure-v1" and
         provider_dependency["status"] == "EXACT_ACCEPTED_INPUT_RECORDS_SOURCE_SUCCESSOR_UNCOMPILED" and
         provider_dependency["required_project_count"] == 102 and
         provider_dependency["actual_input"]["pairs"] == 622 and
         provider_dependency["actual_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         provider_dependency["pending_external_imports"] == provider_dependency["same_cohort_imports"] == [] and
         provider_dependency["new_source_in_accepted_map"] is False and
         provider_dependency["future_source_freeze"] is None and provider_dependency["future_native_result"] is None,
         "Normalized provider original102 closure differs")
    need(carry_dependency["schema"] == "e8-phase-nine-carry-refinement-source04-dependencies-v1" and
         carry_dependency["status"] == "SOURCE_ONLY_NORMALIZED_PROVIDER_AND_CONSUMER_PENDING" and
         carry_dependency["accepted_record_count"] == 102 and
         carry_dependency["logical_project_dependency_count"] == 103 and
         carry_dependency["pending_provider_count"] == len(carry_dependency["pending_providers"]) == 1 and
         carry_dependency["actual_accepted_input"]["map_pair_count"] == 622 and
         carry_dependency["actual_accepted_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         carry_dependency["pending_providers"][0]["module"] == TARGET_ORDER[0] and
         carry_dependency["pending_providers"][0]["source"] == STAGING["normalization_sources"][0]["source"] and
         carry_dependency["pending_providers"][0]["source_packet"] == STAGING["normalization_sources"][0]["packet_pin"] and
         carry_dependency["pending_providers"][0]["object"] is None and
         carry_dependency["pending_providers"][0]["original_native_receipt"] is None and
         carry_dependency["consumer_present_in_actual622"] is False and
         carry_dependency["pending_provider_present_in_actual622"] is False and
         carry_dependency["compatible_native_input"] is None and
         carry_dependency["no_accepted_source_recompilation"] is True and
         carry_dependency["new_actual_map_created"] is False and
         carry_dependency["original_object_or_opaque_body_reads"] is False and
         carry_dependency["proposed_fresh_cohort"]["targets"] == TARGET_ORDER[:2] and
         carry_dependency["proposed_fresh_cohort"]["endpoint_counts"] == [3, 6],
         "Carry has exactly one pending earlier provider, never an accepted103 input")
    normalization_item = STAGING["normalization_review"]
    normalization_report = read_json(pinned(bundle, {key: normalization_item[key]
                                                     for key in ("path", "sha256", "bytes")}))
    need(normalization_report["schema"] == normalization_item["schema"] ==
         "e8-phase-eleven-carry-normalization-independent-source-review-v1" and
         normalization_report["status"] == normalization_item["status"] ==
         "PASS_SOURCE_API_NORMALIZATION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         specification["normalization_review"] == normalization_item and
         normalization_report["subjects"] == normalization_item["subjects"] and
         normalization_report["source_files"] == normalization_item["source_files"] and
         normalization_report["source_packets"] == normalization_item["source_packets"] and
         normalization_report["reused_prior_reviews"] == normalization_item["reused_prior_reviews"] and
         normalization_report["source_derivation"] == normalization_item["source_derivation"] and
         normalization_report["checks"] == normalization_item["checks"] and
         normalization_report["check_count"] == normalization_item["check_count"] == 1482 and
         [value["module"] for value in normalization_report["source_files"]] == TARGET_ORDER[:2] and
         [{key: value[key] for key in ("git_blob", "sha256", "bytes")}
          for value in normalization_report["source_files"]] ==
         [value["source"] for value in STAGING["normalization_sources"]] and
         normalization_report["source_packets"] ==
         [value["packet_pin"] for value in STAGING["normalization_sources"]],
         "Genuine joint normalization peer and exact repaired subjects differ")
    need(normalization_report["scope"]["accepted_input_pairs"] == 622 and
         normalization_report["scope"]["provider_public_endpoints"] == 3 and
         normalization_report["scope"]["consumer_public_endpoints"] == 6 and
         normalization_report["scope"]["complete_accepted_dependency_records"] == 102 and
         normalization_report["scope"]["joint_external_dependency_count"] == 102 and
         normalization_report["scope"]["consumer_logical_dependency_count"] == 103 and
         normalization_report["scope"]["pending_provider_records"] == 1 and
         normalization_report["scope"]["exact_inverse_regions"] == 315 and
         normalization_report["scope"]["normalized_types"] ==
         normalization_report["scope"]["unchanged_RHS_terms"] == 303 and
         normalization_report["scope"]["physical_expression_regions"] == 12 and
         normalization_report["blockers"] == normalization_report["source_changes_requested"] == [] and
         normalization_report["verdict"]["blockers"] ==
         normalization_report["verdict"]["source_changes_requested"] == [] and
         all(type(normalization_report["verdict"][key]) is int and
             normalization_report["verdict"][key] == 0 for key in
             ("new_mathematical_claims", "accepted_new_modules", "accepted_new_endpoints")) and
         all(type(value) is int and value == 0 for value in normalization_report["actions"].values()),
         "Normalization review exceeds the exact source-only 3+6 scope")
    need(normalization_report["dependencies"]["records_checked"] ==
         normalization_report["dependencies"]["complete_records"] == 102 and
         normalization_report["dependencies"]["accepted_context"]["sha256"] == ACCEPTED["modules_sha256"] and
         normalization_report["dependencies"]["provider_direct_imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and
         normalization_report["dependencies"]["consumer_direct_imports"] == TARGET_BINDINGS[TARGET_ORDER[1]]["imports"] and
         normalization_report["dependencies"]["internal_edge"]["consumer"] == TARGET_ORDER[1] and
         normalization_report["dependencies"]["internal_edge"]["provider"] == TARGET_ORDER[0] and
         normalization_report["dependencies"]["internal_edge"]["provider_source"] ==
         normalization_report["source_files"][0] and
         normalization_report["dependencies"]["internal_edge"]["provider_object"] is None and
         normalization_report["dependencies"]["internal_edge"]["provider_native_receipt"] is None and
         normalization_report["dependencies"]["actual_new_accepted_map"] is None and
         normalization_report["dependencies"]["compatible_native_input"] is None,
         "The genuine peer preserves one pending provider and all original102 records")
    need(len(normalization_report["unchanged_public_types"]) == 2 and
         [value["module"] for value in normalization_report["unchanged_public_types"]] == TARGET_ORDER[:2],
         "Genuine normalization public-type scope differs")
    for index, value in enumerate(normalization_report["unchanged_public_types"]):
        headers = {item["endpoint"].rsplit(".", 1)[-1]: item["source_header"] + " by"
                   for item in specification["targets"][index]["intended_types"]}
        need(value["source"] == STAGING["normalization_sources"][index]["source"] and
             len(value["types"]) == [3, 6][index] and
             {item["name"].rsplit(".", 1)[-1]: item["text"] for item in value["types"]} == headers,
             "Genuine review changed one of the nine original public theorem types")
    need(specification["core_tactic_repairs"] == STAGING["core_tactic_repairs"] and
         len(STAGING["core_tactic_repairs"]) == 2 and
         specification["core_authority"] == STAGING["core_authority"] and
         stage["core_tactic_repair_peers"] ==
         [item["review_pin"] for item in STAGING["core_tactic_repairs"]],
         "The two reviewed core-tactic repairs differ")
    core_item = STAGING["core_authority"]
    core_text = pinned(bundle, {key: core_item[key] for key in
                               ("path", "sha256", "bytes")}).read_text(encoding="utf-8")
    need(core_item["release"] == "v4.19.0" and
         ORIGINAL_RUNTIME["lean_release"] == "leanprover/lean4:v4.19.0" and
         "namespace Classical" in core_text and
         core_item["declaration"] in core_text,
         "The exact matching Lean core theorem authority differs")
    core_dependencies = []
    core_reports = []
    for offset, item in enumerate(STAGING["core_tactic_repairs"]):
        index = offset + 1
        name = TARGET_ORDER[index]
        subject = {key: specification["targets"][index][key]
                   for key in ("git_blob", "sha256", "bytes")}
        need(item["module"] == name and item["source"] == subject and
             item["sites"] == [10, 3][offset] and item["endpoints"] == [6, 1][offset],
             "Fixed Carry05 or Sixth02 repair subject differs")
        previous_path = pinned(bundle, {"path": item["original_path"],
            **{key: item["original_source"][key] for key in ("sha256", "bytes")}})
        need(previous_path.stat().st_size == [87299, 19602][offset],
             "The complete previous source has not been preserved")
        documents = {}
        for kind in ("packet", "contract", "inverse", "api", "dependency", "review"):
            documents[kind] = read_json(pinned(bundle, {"path": item[kind + "_path"],
                **{key: item[kind + "_pin"][key] for key in ("sha256", "bytes")}}))
            need(documents[kind]["schema"] == item[kind + "_schema"] and
                 documents[kind]["status"] == item[kind + "_status"],
                 "Fixed repair document schema or status differs: " + kind)
        packet = documents["packet"]
        contract = documents["contract"]
        inverse = documents["inverse"]
        api = documents["api"]
        dependency = documents["dependency"]
        peer = documents["review"]
        need({key: packet["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
             contract["source"] == inverse["current"] == api["source"] ==
             dependency["source"] == subject and
             {key: inverse["original"][key] for key in ("git_blob", "sha256", "bytes")} ==
             {key: peer["original_source"][key] for key in ("git_blob", "sha256", "bytes")} ==
             item["original_source"] and
             len(inverse["regions"]) == item["sites"] and
             peer["schema"] == [
                 "e8-phase-nine-carry05-independent-source-review-v1",
                 "e8-phase-nine-sixth-profile-source02-independent-review-v1"][offset] and
             peer["status"] == [
                 "PASS_SOURCE_API_CORE_TACTIC_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
                 "PASS_SOURCE_API_CORE_TACTIC_REPAIR_PROVIDER_BINDING_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED"][offset] and
             {key: peer["source"][key] for key in ("git_blob", "sha256", "bytes")} == subject and
             peer["source"]["module"] == name and peer["source_files"] == [peer["source"]] and
             peer["source_packet"] == item["packet_pin"] and peer["checks"] == item["review_checks"],
             "Genuine exact repair peer or original-source boundary differs")
        need(peer["verdict"]["pass"] is True and
             peer["verdict"]["blockers"] == peer["verdict"]["source_changes_requested"] == [] and
             type(peer["verdict"]["new_mathematical_acceptance"]) is int and
             peer["verdict"]["new_mathematical_acceptance"] == 0 and
             all(type(value) is int and value == 0 for value in peer["actions"].values()) and
             peer["scope"]["edited_tactic_sites"] == item["sites"] and
             peer["scope"]["unchanged_declaration_types"] == [12, 11][offset] and
             peer["core_authority"]["source"] ==
             {key: core_item[key] for key in ("git_blob", "sha256", "bytes")},
             "The independent repair peer does not close the exact source-only scope")
        headers = {value["endpoint"]: value["source_header"].removesuffix(":=").strip()
                   for value in specification["targets"][index]["intended_types"]}
        need(len(peer["public_types"]) == item["endpoints"] and
             peer["public_types"] == packet["endpoints"] and
             {value["name"]: value["type"].strip() for value in peer["public_types"]} == headers and
             dependency["direct_imports"] == TARGET_BINDINGS[name]["imports"] and
             dependency["accepted_record_count"] == 102 and
             dependency["logical_project_dependency_count"] == 102 + index and
             len(dependency["pending_providers"]) == index and
             [value["module"] for value in dependency["pending_providers"]] == TARGET_ORDER[:index] and
             dependency["compatible_native_input"] is None,
             "Original theorem types or complete102/pending-provider scope differs")
        for provider_index, provider in enumerate(dependency["pending_providers"]):
            historical_provider = (specification["source_history"]["previous_phase11_source02"]
                                   if provider_index == 0 else specification["targets"][provider_index])
            need({key: provider["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
                 {key: historical_provider[key] for key in ("git_blob", "sha256", "bytes")} and
                 provider["source_packet"] == historical_provider["source_packet"],
                 "A historical pending predecessor has a different mathematical source")
        if offset == 0:
            need(dependency["actual_accepted_input"]["map_pair_count"] == 622 and
                 dependency["actual_accepted_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
                 dependency["pending_providers"][0]["object"] is None and
                 dependency["pending_providers"][0]["original_native_receipt"] is None and
                 dependency["consumer_present_in_actual622"] is False and
                 dependency["pending_provider_present_in_actual622"] is False and
                 dependency["new_actual_map_created"] is False,
                 "Carry05 incorrectly treats its pending provider as accepted")
        else:
            need(dependency["actual_accepted_input"]["modules"]["sha256"] == ACCEPTED["modules_sha256"] and
                 all(value["native_object"] is None and value["native_receipt"] is None
                     for value in dependency["pending_providers"]) and
                 dependency["new_accepted_context"] is None and
                 dependency["source_freeze"] is None and dependency["native_result"] is None and
                 {key: peer["reused_carry05_peer"][key] for key in ("git_blob", "sha256", "bytes")} ==
                 STAGING["core_tactic_repairs"][0]["review_pin"],
                 "Sixth02 requires both genuine pending predecessors, never an accepted104 map")
        core_dependencies.append(dependency)
        core_reports.append(peer)
    sixth_item = STAGING["sixth_mathematical_review"]
    sixth_report = read_json(pinned(bundle, {key: sixth_item[key]
                                           for key in ("path", "sha256", "bytes")}))
    need(specification["sixth_mathematical_review"] == sixth_item and
         stage["sixth_mathematical_source_peer"] ==
         {key: sixth_item[key] for key in ("git_blob", "sha256", "bytes")} and
         sixth_report["schema"] == "e8-root-sixth-profile-independent-source-peer-v1" and
         sixth_report["status"] == "SOURCE_PEER_PASS_UNCOMPILED" and
         {key: sixth_report["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         STAGING["core_tactic_repairs"][1]["original_source"] and
         sixth_report["public_endpoints"] == core_reports[1]["public_types"] and
         core_reports[1]["reused_mathematical_peer"] ==
         {key: sixth_item[key] for key in ("git_blob", "sha256", "bytes")} and
         sixth_report["verification"]["mathematical_source_review"] == "PASS" and
         sixth_report["verification"]["static_API_and_custody"] == "PASS" and
         type(sixth_report["verification"]["new_theorem_credit"]) is int and
         sixth_report["verification"]["new_theorem_credit"] == 0,
         "The genuine original SixthProfile mathematical peer differs")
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
    need(binding["schema"] == "e8-phase-eleven-carry-sixth-fixed622-actual-binding-contract-v1" and
         binding["status"] == "ACTUAL_FIXED622_BOUND_THREE_PENDING_SOURCES_UNCOMPILED" and
         binding["target_order"] == TARGET_ORDER and binding["endpoint_counts"] == [3, 6, 1] and
         binding["same_cohort_imports"] == STAGING["same_cohort_imports"] and
         binding["same_batch_predecessors_require_successful_strict_gates"] is True and
         binding["no_accepted103_input_created"] is True and
         binding["no_accepted104_input_created"] is True and
         binding["expected_input_pairs"] == 622 and binding["expected_depth"] == 16 and
         binding["expected_dependency_count"] == 102 and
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
    complete = read_json(pinned(bundle, {key: STAGING["complete102_binding"][key]
                                       for key in ("path", "sha256", "bytes")}))
    need(complete["schema"] == "e8-phase-eleven-carry-sixth-logical102-complete-records-v1" and
         complete["count"] == len(complete["records"]) == 102 and
         complete["original_local616_count"] == 100 and complete["canonical_map_created"] is False,
         "Original102 logical record scope differs")
    need(source_dependencies["complete_records"] == complete["records"] ==
         provider_dependency["complete_original_records"] == cpu_dependency["complete_original_records"] ==
         carry_dependency["complete_accepted_records"] ==
         core_dependencies[0]["complete_accepted_records"] == core_dependencies[1]["complete_accepted_records"],
         "Original and normalized source dependency records differ from the exact original102 closure")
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
             "Only the fixed Phase11 to Carry05 to Sixth02 predecessor chain is permitted")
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
         set(complete["records"]) == seen and len(seen) == 102 and
         all(complete["per_target"][name]["names"] ==
             next(item for item in specification["targets"] if item["module"] == name)
             ["required_project_dependency_names"] for name in TARGET_ORDER),
         "Exact accepted union102 and two pending predecessor edges differ")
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
    need(len(prepared) == len({name for name, _ in prepared}) == 91, "Exact fresh data-write scope differs")
    writes = []
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
        writes.append({key: item[key] for key in ("path", "sha256", "bytes")})
        writes[-1]["replaced_original_sha256"] = None
    for path, source in prepared:
        binding = copy_file(source, c["source_repo"] / relative(path))
        writes.append({"path": path, **binding, "replaced_original_sha256": None})
    need(len(writes) == len({item["path"] for item in writes}) == STAGING["fresh_write_count"] == 98,
         "Exact complete control/source write scope differs")
    need(git_status(c, "exact-staged-inputs") == {item["path"]: "??" for item in writes},
         "Unexpected source changes")
    review_dir = c["evidence"] / "staging"
    need(not os.path.lexists(review_dir), "Preserve previous staging record")
    review_dir.mkdir()
    output = {"path": NEW_PLAN, "sha256": sha(c["source_repo"] / NEW_PLAN),
              "bytes": (c["source_repo"] / NEW_PLAN).stat().st_size}
    write_json(review_dir / "STAGING_REVIEW.json", {
        "schema": "e8-phase-eleven-carry-sixth-source-staging-review-v1",
        "status": "STAGED_SOURCE_ONLY_NOT_RUN", "helper_sha256": sha(Path(__file__)),
        "base_head": SOURCE, "base_tree": SOURCE_TREE, "base_plan_sha256": SOURCE_PLAN_SHA,
        "native_input": ACCEPTED,
        "initial_git_status_before_validator_overlay": [],
        "initial_git_status": {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS},
        "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "source_plan_outputs": {COHORT_ID: output}, "writes": writes,
        "selected_target_count": 3, "selected_endpoint_count": 10,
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
    return {"status": "PHASE_ELEVEN_CARRY_SIXTH_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": output, "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "staging_review_sha256": sha(review_dir / "STAGING_REVIEW.json"),
        "target_count": 3, "printed_endpoints": 10, "required_project_dependencies": 102,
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
    need(record["schema"] == "e8-phase-eleven-carry-sixth-source-staging-review-v1" and
         record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and
         record["helper_sha256"] == sha(Path(__file__)) and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Source staging has not produced the fixed Phase11 Carry05 Sixth02 3/10 scope")
    need(record["all_accepted_source_files_preserved"] is True and
         record["all_new_targets_uncompiled"] is True and
         record["initial_git_status_before_validator_overlay"] == [] and
         record["initial_git_status"] == {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS} and
         record["selected_target_count"] == 3 and record["selected_endpoint_count"] == 10 and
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
    prior = prior_phase(c, "prepare", "PHASE_ELEVEN_CARRY_SIXTH_STAGED_SOURCE_ONLY_NOT_COMPILED")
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
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "phase_eleven_carry_sixth_source_pins.json")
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
        "Freeze reviewed Phase11 Carry05 Sixth02 ten endpoints over original fixed622"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "phase_eleven_carry_sixth_source.bundle"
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
    result = {"schema": "e8-phase-eleven-carry-sixth-source-freeze-receipt-v1",
        "status": "PHASE_ELEVEN_CARRY_SIXTH_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "phase_eleven_carry_sixth_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "source_input_plan_sha256": record["source_input_plan_sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 3, "printed_endpoints": 10, "literal_modules": 0, "proof_modules": 3,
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




