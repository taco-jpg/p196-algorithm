#!/usr/bin/env python3
"""Bound source-only preparation for repaired Phase8, Shifted and Second: three modules and seven endpoints over actual622.
Restores the original accepted input; native-result dispatch is separately source-reviewed.
No intake main, compiler/checker, predicate, query, data generation or accepted-source replay.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-phase8-shifted-second-source-prepare02"
WORKFLOW = ".github/workflows/research-e8-phase8-shifted-second-source-prepare02.yml"
SCHEMA = "e8-phase8-shifted-second-hosted-source-prepare-plan-v1"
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
C11 = "research/ci/e8_phase8_shifted_second_source_prepare02_v1"
ACCEPTED = {
    "pairs": 622,
    "source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
    "intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3",
    "modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0"
}
STATIC_INPUTS = {
    "path": "research/ci/e8_phase8_shifted_second_source_prepare02_v1/STATIC_FILES.json",
    "sha256": "61205b4b1a03c9f337b78783972de26b620a153fd2dbe71ae3014da41afc480f",
    "bytes": 10764
}
INPUT_CHECKPOINT = "research/checkpoints/e8-phase8-shifted-second-source-prepare02"
STAGING = {
    "input_checkpoint_prefix": "research/checkpoints/e8-phase8-shifted-second-source-prepare02",
    "static_inputs": {
        "path": "research/ci/e8_phase8_shifted_second_source_prepare02_v1/STATIC_FILES.json",
        "sha256": "61205b4b1a03c9f337b78783972de26b620a153fd2dbe71ae3014da41afc480f",
        "bytes": 10764
    },
    "source_branch": "e8-native-source/e8-phase8-shifted-second02",
    "source_plan_path": "research/ci/e8_prefix_certificate_recovery/phase8_shifted_second02_source_pins.json",
    "proof_plan": {
        "path": "research/checkpoints/e8-phase8-shifted-second-source-prepare02/bundle/proof_plan.json",
        "sha256": "ef465683b57bceeff4d802b25027b616c3cd8d7c893d69e23feb5cc0ede9ff36",
        "bytes": 320049
    },
    "evidence_copies": [
        {
            "bundle_path": "contracts/PhaseEight.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/contracts__PhaseEight.json",
            "sha256": "bded62072f782e5368bff5eeae92e6bac1d144a38dc29026a14a0b42529ce65a",
            "bytes": 3826
        },
        {
            "bundle_path": "packets/PhaseEight.SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/packets__PhaseEight.SOURCE_PACKET.json",
            "sha256": "e2b0d2b56d85ff7b347bfae5a5d9be9a73e95b7c4a4c11c08eebd645b7a63a82",
            "bytes": 11346
        },
        {
            "bundle_path": "dependencies/PhaseEight.ACCEPTED_DEPENDENCIES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/dependencies__PhaseEight.ACCEPTED_DEPENDENCIES.json",
            "sha256": "9fa42f21d18b743a506edda74e60a6060a8b25c25e47b352bba266f90009d4c8",
            "bytes": 145020
        },
        {
            "bundle_path": "references/PhaseEight.SOURCE_API_BINDINGS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/references__PhaseEight.SOURCE_API_BINDINGS.json",
            "sha256": "d57c21b64e1e508bbc6ef810a08529151e8d4ab58011384990224d0e4dfb89c9",
            "bytes": 46972
        },
        {
            "bundle_path": "reviews/PhaseEightBase.frontier_audit.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/reviews__PhaseEightBase.frontier_audit.json",
            "sha256": "161cd311e4c6fa2e7ed38d5772244f43c2f83f575db033a192d6c182bac6e3ad",
            "bytes": 38903
        },
        {
            "bundle_path": "reviews/PhaseEightBase.frontier_checks.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/reviews__PhaseEightBase.frontier_checks.json",
            "sha256": "25e54d7c0e4abc67bccffec9f36aacd4e6b3a30c335a8b195761738260e04db0",
            "bytes": 305771
        },
        {
            "bundle_path": "history/PhaseEightBase_a496.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__PhaseEightBase_a496.lean",
            "sha256": "42ab10dbece8bd2d013083cf786383fb7ed7bd1ee4e233bb1045a6ca00207cc2",
            "bytes": 26594
        },
        {
            "bundle_path": "history/PhaseEightPredecessor_733e.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__PhaseEightPredecessor_733e.lean",
            "sha256": "d03b0b891f19cc0ab1a9564c8c9cfbbcd6111974d6265af6103665bc492d5bc3",
            "bytes": 48072
        },
        {
            "bundle_path": "history/PhaseEightPredecessor_SOURCE_PACKET_v2.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__PhaseEightPredecessor_SOURCE_PACKET_v2.json",
            "sha256": "2361e63d435f315de4fa971e739a732dbb60262f3e5b569513ef48bfa9b3db29",
            "bytes": 8926
        },
        {
            "bundle_path": "history/EXACT_ONE_REGION_INSERTION.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__EXACT_ONE_REGION_INSERTION.json",
            "sha256": "7432107b60dc80d6c1d5a45d97012885cfe05165aa58359757277864352143ab",
            "bytes": 22781
        },
        {
            "bundle_path": "history/EXACT_CLOSED_GOAL_REPAIR.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__EXACT_CLOSED_GOAL_REPAIR.json",
            "sha256": "0e88ee54c299a1433d2a22aa873e932ef7ba77bd878388b4eac5276b7432871f",
            "bytes": 905
        },
        {
            "bundle_path": "fixed_input/SOURCE_PACKET.fixed622.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/fixed_input__SOURCE_PACKET.fixed622.json",
            "sha256": "cf512a0a70089c9910fba4dbf775b5e14f9c482e810eae741dae7e5774121610",
            "bytes": 12568
        },
        {
            "bundle_path": "fixed_input/SOURCE_REVIEW.fixed622.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/fixed_input__SOURCE_REVIEW.fixed622.json",
            "sha256": "04517f0202943d2add3139a4d16f67b53ff4fa5c15527fab0679dc6a1b301514",
            "bytes": 12404
        },
        {
            "bundle_path": "packets/after622.SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/packets__after622.SOURCE_PACKET.json",
            "sha256": "a8fe120f912c25ac89b0158dd8e8f626db57373a1b1d09540090127dd9a3a4f1",
            "bytes": 5980
        },
        {
            "bundle_path": "packets/fixed622_native_dispatch.SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/packets__fixed622_native_dispatch.SOURCE_PACKET.json",
            "sha256": "62307124a26c3031869e97fcb440aaef5a8246ce9db4aec25cfeef6d290cb34b",
            "bytes": 16598
        },
        {
            "bundle_path": "reviews/after622.source_peer.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/reviews__after622.source_peer.json",
            "sha256": "efe08e5c41f1e1211374a239e32d90cb0b82c0d46435bae30e29c535c3555c29",
            "bytes": 8274
        },
        {
            "bundle_path": "reviews/fixed622_native_dispatch.root.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/reviews__fixed622_native_dispatch.root.json",
            "sha256": "a684147fc0cd015221da05289d3704c6dd658729bb840e052f25183fd41b6e8a",
            "bytes": 5956
        },
        {
            "bundle_path": "specification/FIXED622_NATIVE_DISPATCH.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/specification__FIXED622_NATIVE_DISPATCH.json",
            "sha256": "aec88b8428fbd5bb427c2fe3de641688325e515d0826cef7f51b5d2ccadd2364",
            "bytes": 5267
        },
        {
            "bundle_path": "dependencies/COMPLETE_ORIGINAL102.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/dependencies__COMPLETE_ORIGINAL102.json",
            "sha256": "c1038dc9a287e7a20de2776bdc9158538a0acb69f20e44f5dcc895011b667e68",
            "bytes": 173508
        },
        {
            "bundle_path": "actual_binding/ACTUAL_FIXED622_BINDING.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/actual_binding__ACTUAL_FIXED622_BINDING.json",
            "sha256": "5b909c7b9c4e53016e650578dbafbffb4612ff1ae8fc4509580be92a1af2ac26",
            "bytes": 10120
        },
        {
            "bundle_path": "reviews/PhaseEightInsertion.periodic_gluing.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/reviews__PhaseEightInsertion.periodic_gluing.json",
            "sha256": "d08e7ecab71246c2b3e7cac75c84f1780035dde89c76f779800bc2171a9e9a83",
            "bytes": 34615
        },
        {
            "bundle_path": "reviews/PhaseEightInsertion.periodic_checks.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/reviews__PhaseEightInsertion.periodic_checks.json",
            "sha256": "dfd9744d1100c76cc95e3d2e35caa0c8692238d7a51a585ab650d64c2a2b5753",
            "bytes": 426463
        },
        {
            "bundle_path": "packets/PhaseEightRepair.SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/packets__PhaseEightRepair.SOURCE_PACKET.json",
            "sha256": "9cffc26b84a4def6b5783ff0a6a37fb08d8f5e7cf64a2b59524fa7749b8ce904",
            "bytes": 11808
        },
        {
            "bundle_path": "contracts/PhaseEightRepair.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/contracts__PhaseEightRepair.json",
            "sha256": "6351396133bee7904115b334f08a830f66e2123867294b36c0ad02f70ab472ce",
            "bytes": 2859
        },
        {
            "bundle_path": "reviews/PhaseEightRepair.periodic_gluing.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/reviews__PhaseEightRepair.periodic_gluing.json",
            "sha256": "aa8c6ddd43692feb1f808406dabca5989d5d592108e14ef37ed253f9b41d3c4a",
            "bytes": 70841
        },
        {
            "bundle_path": "history/PhaseEightRepair.EXACT_INVERSE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__PhaseEightRepair.EXACT_INVERSE.json",
            "sha256": "9e7804dbf49688618b31ecf56391828ab0219661c87150aa32e7c724a40a5490",
            "bytes": 72796
        },
        {
            "bundle_path": "history/PhaseEightOriginal_a2c2.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__PhaseEightOriginal_a2c2.lean",
            "sha256": "fa7de783720d35ff0fb9c63524a76996129f7ff2b240fcfb7c479ca305a132d1",
            "bytes": 48070
        },
        {
            "bundle_path": "packets/ShiftedRepair.SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/packets__ShiftedRepair.SOURCE_PACKET.json",
            "sha256": "f6989ce464075d0698fe09fe740a19b554db8c243cda12cf2e53094618a6cde9",
            "bytes": 6135
        },
        {
            "bundle_path": "reviews/ShiftedRepair.frontier_audit.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/reviews__ShiftedRepair.frontier_audit.json",
            "sha256": "e129462d557bbd9b8176d3333a91f262bfdaf1bd3574f6297e546cc1e8a11192",
            "bytes": 16772
        },
        {
            "bundle_path": "history/ShiftedRepair.EXACT_INVERSE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__ShiftedRepair.EXACT_INVERSE.json",
            "sha256": "48ae129dd5d18306ef93ead6cdf964c66a30fe5f0cd2dc80ee117341f3a6b9bf",
            "bytes": 8241
        },
        {
            "bundle_path": "references/ShiftedRepair.API.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/references__ShiftedRepair.API.json",
            "sha256": "42ba87356acc9138be3e9eabff71970e628557d210aef2f09e0bfe92a9e9f27e",
            "bytes": 2146
        },
        {
            "bundle_path": "dependencies/ShiftedRepair.COMPLETE102.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/dependencies__ShiftedRepair.COMPLETE102.json",
            "sha256": "d72b2ed0d3ec02800fc2355a481c78df258c6ea855709abadf678bf0c1baeaf0",
            "bytes": 144135
        },
        {
            "bundle_path": "history/ShiftedOriginal_60d8.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__ShiftedOriginal_60d8.lean",
            "sha256": "6a4e82f4d69a68682bba95ebb1199b85c4ceda1c0348001b25676891b8f89c30",
            "bytes": 16957
        },
        {
            "bundle_path": "packets/SecondRepair.SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/packets__SecondRepair.SOURCE_PACKET.json",
            "sha256": "de03615d9d85cd329d35265906059b6da7a9f84aaf314fe2d43b27aa04285dee",
            "bytes": 4866
        },
        {
            "bundle_path": "reviews/SecondRepair.frontier_audit.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/reviews__SecondRepair.frontier_audit.json",
            "sha256": "5b1f1b1184e1f3e4b7e1f5df0e7bee9157ede83f9cb715b3a038d8f88593d235",
            "bytes": 18834
        },
        {
            "bundle_path": "history/SecondRepair.EXACT_INVERSE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__SecondRepair.EXACT_INVERSE.json",
            "sha256": "bd2b819dff4b87fa845090fe9fc108c8f1b6bc5500ebd682a3451f4056591f19",
            "bytes": 3940
        },
        {
            "bundle_path": "references/SecondRepair.API.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/references__SecondRepair.API.json",
            "sha256": "33ecccdb646ecfc0bc16813805aa72c2b2b75712bccbcf11824516e046c2be16",
            "bytes": 4977
        },
        {
            "bundle_path": "dependencies/SecondRepair.COMPLETE102.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/dependencies__SecondRepair.COMPLETE102.json",
            "sha256": "59500a98173abd85e2744f91be26b1ed4894c62b84520b341a99d5225dc14bfc",
            "bytes": 138012
        },
        {
            "bundle_path": "history/SecondOriginal_2a03.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__SecondOriginal_2a03.lean",
            "sha256": "9e87f4695a1a6b73f1538fb339dc9bfda46d6130cc5063a7171d680431c4ba1d",
            "bytes": 48263
        },
        {
            "bundle_path": "specification/PHASE8_SHIFTED_SECOND_TARGET_DESCRIPTOR.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/specification__PHASE8_SHIFTED_SECOND_TARGET_DESCRIPTOR.json",
            "sha256": "94c8f27b186a277e9a9bba42191aaea11f61369831a817aeb6f73e47862f9d7b",
            "bytes": 78061
        },
        {
            "bundle_path": "packets/PhaseEightRepair02.SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/packets__PhaseEightRepair02.SOURCE_PACKET.json",
            "sha256": "21b0dc64792a6ccb9018839526f9bc15a396489a101bfa8403e4511aa3143300",
            "bytes": 8222
        },
        {
            "bundle_path": "contracts/PhaseEightRepair02.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/contracts__PhaseEightRepair02.json",
            "sha256": "5402fa7df2347e2c30b9cb9756ea3217487ec6e16337c2b0427f82de9daad207",
            "bytes": 4208
        },
        {
            "bundle_path": "reviews/PhaseEightRepair02.periodic_gluing.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/reviews__PhaseEightRepair02.periodic_gluing.json",
            "sha256": "58e82b0b51d0b18df40b6268a3f8e03eb4d5c6dbf12378db5ffa4d95c36ae562",
            "bytes": 23096
        },
        {
            "bundle_path": "reviews/PhaseEightRepair02.periodic_checks.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/reviews__PhaseEightRepair02.periodic_checks.json",
            "sha256": "079d1e578d1a940fc51c94db99bb729691f5ca96a982b4f8d238a8b4a63098bf",
            "bytes": 305677
        },
        {
            "bundle_path": "history/PhaseEightRepair02.EXACT_INVERSE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__PhaseEightRepair02.EXACT_INVERSE.json",
            "sha256": "2765cea54dfe35a846fb42b4d03cc37c3b996aa3772099f8610612bbc37e7f28",
            "bytes": 4823
        },
        {
            "bundle_path": "history/PhaseEightFailed_f7a.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__PhaseEightFailed_f7a.lean",
            "sha256": "0fbfce68a778e8e0c9296d3a5a2baf5f3af43f896b0944bc7745bfe936b5afa0",
            "bytes": 80834
        },
        {
            "bundle_path": "dependencies/PhaseEightRepair02.COMPLETE102.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/dependencies__PhaseEightRepair02.COMPLETE102.json",
            "sha256": "cdb918a792a1ee83b852d443a2bba10f16c57dbd55362290d057677d1d902ffd",
            "bytes": 144668
        },
        {
            "bundle_path": "history/PhaseEightRepair02.DECLARATION_TYPES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/history__PhaseEightRepair02.DECLARATION_TYPES.json",
            "sha256": "205b69b91a2cd9ff61b36f90d2890610e0b9260b733f43a93a59762cc61ebd08",
            "bytes": 5834
        }
    ],
    "actual_metadata": [
        {
            "filename": "source_pins.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/actual_accepted_input_source_pins.json",
            "sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
            "bytes": 6699
        },
        {
            "filename": "intake_receipt.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/actual_accepted_input_receipt.json",
            "sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3",
            "bytes": 3571
        },
        {
            "filename": "modules.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1/actual_accepted_input_modules.json",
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
    "printed_endpoints": 7,
    "original_bundle_members": 52,
    "fresh_write_count": 62,
    "original_intake_main_invocations": 0,
    "tools_tree": "7a2212e642c70d6c13ef32511f0817390b646618",
    "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE",
    "source_modules": [
        {
            "module": "P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseEightSuffixRestriction.lean",
            "sha256": "dbaa00197dd50f1e6b7b35c8efb960ca153b2d1950fda81ba968e40c44a2a7dc",
            "bytes": 81796,
            "imports": [
                "P196.NeutralNineCap.EightBulkLocalColumns",
                "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
                "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
            ],
            "endpoints": [
                "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_four_cell_plateau_impossible",
                "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_equal_pair_predecessor",
                "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_suffix_alternatives",
                "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_equal_pair_alternatives"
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
            "git_blob": "6cab65afc6218b8cedcccff80d36b07720bf2c77",
            "actual_acceptance": False,
            "intended_types": [
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_four_cell_plateau_impossible",
                    "source_header": "theorem returning_phase_eight_four_cell_plateau_impossible\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length) :\n    ¬(capCell k R 8 4=capCell k R 8 3 ∧\n      capCell k R 8 3=capCell k R 8 2 ∧\n      capCell k R 8 2=capCell k R 8 1) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_equal_pair_predecessor",
                    "source_header": "theorem returning_phase_eight_equal_pair_predecessor\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 5≤(R 0).length)\n    (hpair : capCell k R 8 4=capCell k R 8 3) :\n    capCell k R 8 5=1 ∨ capCell k R 8 5=10 :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_suffix_alternatives",
                    "source_header": "theorem returning_phase_eight_suffix_alternatives\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length) :\n    capCell k R 8 1=10 ∧\n      (((capCell k R 8 2=1 ∨ capCell k R 8 2=10) ∧\n          (capCell k R 8 3=4 ∨ capCell k R 8 3=13) ∧\n          capCell k R 8 4≠capCell k R 8 3) ∨\n        (capCell k R 8 3=9 ∧\n          (capCell k R 8 2=5 ∨ capCell k R 8 2=10) ∧\n          capCell k R 8 4≠capCell k R 8 3) ∨\n        ((capCell k R 8 3=5 ∨ capCell k R 8 3=14) ∧\n          (capCell k R 8 2=5 ∨ capCell k R 8 2=14))) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_equal_pair_alternatives",
                    "source_header": "theorem returning_phase_eight_equal_pair_alternatives\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length)\n    (hpair : capCell k R 8 4=capCell k R 8 3) :\n    capCell k R 8 1=10 ∧\n      (capCell k R 8 4=5 ∨ capCell k R 8 4=14) ∧\n      capCell k R 8 3=capCell k R 8 4 ∧\n      (capCell k R 8 2=5 ∨ capCell k R 8 2=14) :="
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
                "git_blob": "d613525bf14f10294ccccf919755bc123c309874",
                "sha256": "21b0dc64792a6ccb9018839526f9bc15a396489a101bfa8403e4511aa3143300",
                "bytes": 8222
            },
            "declaration_endpoint_order": [
                "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_four_cell_plateau_impossible",
                "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_equal_pair_predecessor",
                "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_suffix_alternatives",
                "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_equal_pair_alternatives"
            ],
            "source_review": {
                "git_blob": "1c565503e36d7bc2efdb82a52bcc5450a2df267a",
                "sha256": "58e82b0b51d0b18df40b6268a3f8e03eb4d5c6dbf12378db5ffa4d95c36ae562",
                "bytes": 23096
            }
        },
        {
            "module": "P196.NeutralNineCap.EightBulkShiftedOuterPairObstruction",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkShiftedOuterPairObstruction.lean",
            "sha256": "53f1f08386643bbd6ae2cc7dac3a9c7f5f358a8f59e6b5b5e3f2bbbf1fdb6920",
            "bytes": 17993,
            "imports": [
                "P196.NeutralNineCap.EightBulkLocalColumns",
                "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
                "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
            ],
            "endpoints": [
                "NeutralNineCap.EightBulkShiftedOuterPairObstruction.returning_phase_one_shifted_pair_obstruction"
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
            "git_blob": "92b70bb2e2c8dc28b86d0771e0cd2b7936a48700",
            "actual_acceptance": False,
            "intended_types": [
                {
                    "endpoint": "NeutralNineCap.EightBulkShiftedOuterPairObstruction.returning_phase_one_shifted_pair_obstruction",
                    "source_header": "theorem returning_phase_one_shifted_pair_obstruction\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 3≤(R 0).length) (rotation : Nat) :\n    ¬(cell (fullRow k R 1) ((fullRow k R 1).length-3)=sixValue rotation 1 ∧\n      cell (fullRow k R 1) ((fullRow k R 1).length-2)=sixValue rotation 1) :="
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
                "git_blob": "74f372d083ffc98c0d99fc4e3dbaaf2c5b3662c9",
                "sha256": "f6989ce464075d0698fe09fe740a19b554db8c243cda12cf2e53094618a6cde9",
                "bytes": 6135
            },
            "declaration_endpoint_order": [
                "NeutralNineCap.EightBulkShiftedOuterPairObstruction.returning_phase_one_shifted_pair_obstruction"
            ]
        },
        {
            "module": "P196.NeutralNineCap.EightBulkSecondShiftPairRestriction",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkSecondShiftPairRestriction.lean",
            "sha256": "e68a00dc960053046681ad9c112a5742b1908d81a896386cce3515a681f98567",
            "bytes": 48368,
            "imports": [
                "P196.NeutralNineCap.EightBulkLocalColumns",
                "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
                "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
            ],
            "endpoints": [
                "NeutralNineCap.EightBulkSecondShiftPairRestriction.returning_phase_one_four_cell_second_shift_exclusion",
                "NeutralNineCap.EightBulkSecondShiftPairRestriction.returning_phase_one_second_shift_pair_restriction"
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
            "git_blob": "81ef7af71ad944b44d680727c864f118cf5ba7bb",
            "actual_acceptance": False,
            "intended_types": [
                {
                    "endpoint": "NeutralNineCap.EightBulkSecondShiftPairRestriction.returning_phase_one_four_cell_second_shift_exclusion",
                    "source_header": "theorem returning_phase_one_four_cell_second_shift_exclusion\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length) (rotation : Nat) :\n    ¬ (∀ i : Nat, i<4 →\n      cell (fullRow k R 1) ((fullRow k R 1).length-6+i)=sixValue rotation 1) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkSecondShiftPairRestriction.returning_phase_one_second_shift_pair_restriction",
                    "source_header": "theorem returning_phase_one_second_shift_pair_restriction\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length) (rotation : Nat)\n    (hleft : cell (fullRow k R 1) ((fullRow k R 1).length-4)=sixValue rotation 1)\n    (hright : cell (fullRow k R 1) ((fullRow k R 1).length-3)=sixValue rotation 1) :\n    (cell (fullRow k R 1) ((fullRow k R 1).length-4)=10 ∧\n      cell (fullRow k R 1) ((fullRow k R 1).length-3)=10 ∧\n      cell (fullRow k R 1) ((fullRow k R 1).length-2)=6 ∧\n      cell (fullRow k R 1) ((fullRow k R 1).length-1)=5) ∨\n    (cell (fullRow k R 1) ((fullRow k R 1).length-4)=14 ∧\n      cell (fullRow k R 1) ((fullRow k R 1).length-3)=14 ∧\n      cell (fullRow k R 1) ((fullRow k R 1).length-2)=16 ∧\n      cell (fullRow k R 1) ((fullRow k R 1).length-1)=0) :="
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
                "git_blob": "0018750313d01b870be7815adf4b2081994b0473",
                "sha256": "de03615d9d85cd329d35265906059b6da7a9f84aaf314fe2d43b27aa04285dee",
                "bytes": 4866
            },
            "declaration_endpoint_order": [
                "NeutralNineCap.EightBulkSecondShiftPairRestriction.returning_phase_one_four_cell_second_shift_exclusion",
                "NeutralNineCap.EightBulkSecondShiftPairRestriction.returning_phase_one_second_shift_pair_restriction"
            ]
        }
    ],
    "target_order": [
        "P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction",
        "P196.NeutralNineCap.EightBulkShiftedOuterPairObstruction",
        "P196.NeutralNineCap.EightBulkSecondShiftPairRestriction"
    ],
    "endpoint_counts": [
        4,
        1,
        2
    ],
    "same_cohort_imports": [],
    "closed_source_descriptor": {
        "path": "specification/PHASE8_SHIFTED_SECOND_TARGET_DESCRIPTOR.json",
        "git_blob": "3282db7be199aa785266229945511ef8d9eb4a68",
        "sha256": "94c8f27b186a277e9a9bba42191aaea11f61369831a817aeb6f73e47862f9d7b",
        "bytes": 78061
    },
    "actual_binding_contract": {
        "path": "actual_binding/ACTUAL_FIXED622_BINDING.json",
        "git_blob": "5d6a42960eaf63c658778db4185b01d38a75e45e",
        "sha256": "5b909c7b9c4e53016e650578dbafbffb4612ff1ae8fc4509580be92a1af2ac26",
        "bytes": 10120
    },
    "per_source_project_dependency_counts": {
        "P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction": 102,
        "P196.NeutralNineCap.EightBulkShiftedOuterPairObstruction": 102,
        "P196.NeutralNineCap.EightBulkSecondShiftPairRestriction": 102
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
        "git_blob": "4f6e9d3b2b2d175bb4350badbd08b909d2abe7cc",
        "sha256": "c1038dc9a287e7a20de2776bdc9158538a0acb69f20e44f5dcc895011b667e68",
        "bytes": 173508
    },
    "base_mathematical_review": {
        "module": "P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction",
        "path": "reviews/PhaseEightBase.frontier_audit.json",
        "git_blob": "77ec05d1e8404772ab5a3825b300e715f21b4f61",
        "sha256": "161cd311e4c6fa2e7ed38d5772244f43c2f83f575db033a192d6c182bac6e3ad",
        "bytes": 38903,
        "schema": "e8-phase-eight-suffix-restriction-independent-review-v1",
        "status": "PASS_SOURCE_API_AND_PHYSICAL_ADAPTER_REVIEW_ONLY_UNCOMPILED",
        "source": {
            "git_blob": "a496245fe08881bb8646d9610e744bb6976aea04",
            "sha256": "42ab10dbece8bd2d013083cf786383fb7ed7bd1ee4e233bb1045a6ca00207cc2",
            "bytes": 26594
        },
        "source_packet": {
            "git_blob": "1b26a70e4cb9edabab97d3309dc2c7f86de6eba5",
            "sha256": "7563eac3af436139aa84f76b795c3d4058391bef791db0c5a6c2d9f1e1643858",
            "bytes": 9385
        },
        "checks": {
            "git_blob": "edf059f179ec440d8d2137a2e5dfd7040f24c3d2",
            "sha256": "25e54d7c0e4abc67bccffec9f36aacd4e6b3a30c335a8b195761738260e04db0",
            "bytes": 305771
        }
    },
    "insertion_mathematical_review": {
        "module": "P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction",
        "path": "reviews/PhaseEightInsertion.periodic_gluing.json",
        "git_blob": "833f032842cc7830cadd61b516241fb9f05eb87f",
        "sha256": "d08e7ecab71246c2b3e7cac75c84f1780035dde89c76f779800bc2171a9e9a83",
        "bytes": 34615,
        "schema": "e8-phase-eight-predecessor-insertion-independent-review-v1",
        "status": "PASS_SOURCE_API_PHYSICAL_INSERTION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
        "source": {
            "git_blob": "a2c2abe6bd00190d14969f24ce6a8dcdde7def91",
            "sha256": "fa7de783720d35ff0fb9c63524a76996129f7ff2b240fcfb7c479ca305a132d1",
            "bytes": 48070
        },
        "source_packet": {
            "git_blob": "49ea9716f35b531be3e7f77640f84ad1d5e07ac4",
            "sha256": "e2b0d2b56d85ff7b347bfae5a5d9be9a73e95b7c4a4c11c08eebd645b7a63a82",
            "bytes": 11346
        },
        "checks": {
            "git_blob": "26db97a1d5870640496d4f6b4cfb5c31ed55ae99",
            "sha256": "dfd9744d1100c76cc95e3d2e35caa0c8692238d7a51a585ab650d64c2a2b5753",
            "bytes": 426463
        },
        "base_review": {
            "git_blob": "77ec05d1e8404772ab5a3825b300e715f21b4f61",
            "sha256": "161cd311e4c6fa2e7ed38d5772244f43c2f83f575db033a192d6c182bac6e3ad",
            "bytes": 38903
        }
    },
    "current_mathematical_reviews": {
        "phase8": {
            "path": "reviews/PhaseEightRepair02.periodic_gluing.json",
            "git_blob": "1c565503e36d7bc2efdb82a52bcc5450a2df267a",
            "sha256": "58e82b0b51d0b18df40b6268a3f8e03eb4d5c6dbf12378db5ffa4d95c36ae562",
            "bytes": 23096,
            "schema": "e8-phase-eight-suffix-source-repair02-independent-source-review-v1",
            "status": "PASS_SOURCE_API_EXPRESSION_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
            "source": {
                "git_blob": "6cab65afc6218b8cedcccff80d36b07720bf2c77",
                "sha256": "dbaa00197dd50f1e6b7b35c8efb960ca153b2d1950fda81ba968e40c44a2a7dc",
                "bytes": 81796
            },
            "source_packet": {
                "git_blob": "d613525bf14f10294ccccf919755bc123c309874",
                "sha256": "21b0dc64792a6ccb9018839526f9bc15a396489a101bfa8403e4511aa3143300",
                "bytes": 8222
            },
            "checks": {
                "git_blob": "359499e8f9d10b4a85f9c571c6fd4efeb61172a4",
                "sha256": "079d1e578d1a940fc51c94db99bb729691f5ca96a982b4f8d238a8b4a63098bf",
                "bytes": 305677
            },
            "check_counts": {
                "source_and_custody": 263,
                "whole_tree": 200,
                "total": 463,
                "failed": 0
            },
            "candidate": "e05ad279468a2dc9148ff772e6bfe101c0c30b4f",
            "tree": "5f73ec071d714528bbea802fefbed27baaa23e17",
            "allowed_actions": {
                "source_changes": 0,
                "original_API_calls": 0,
                "original_log_acquisitions": 0,
                "original_archive_acquisitions": 0,
                "opaque_part_or_object_body_reads": 0,
                "retained_diagnostic_Git_read": 1,
                "compiler_invocations": 0,
                "proof_replays": 0,
                "helper_invocations": 0,
                "intake_invocations": 0,
                "workflow_invocations": 0,
                "ref_mutations": 0
            }
        },
        "shifted": {
            "path": "reviews/ShiftedRepair.frontier_audit.json",
            "git_blob": "e2d675d9cfd55fffe1a6bd9d465a215cfaa31e5a",
            "sha256": "e129462d557bbd9b8176d3333a91f262bfdaf1bd3574f6297e546cc1e8a11192",
            "bytes": 16772,
            "schema": "e8-shifted-pair-numeric-normalization-independent-source-review-v1",
            "status": "PASS_SOURCE_API_EXPRESSION_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
            "source": {
                "git_blob": "92b70bb2e2c8dc28b86d0771e0cd2b7936a48700",
                "sha256": "53f1f08386643bbd6ae2cc7dac3a9c7f5f358a8f59e6b5b5e3f2bbbf1fdb6920",
                "bytes": 17993
            },
            "source_packet": {
                "git_blob": "74f372d083ffc98c0d99fc4e3dbaaf2c5b3662c9",
                "sha256": "f6989ce464075d0698fe09fe740a19b554db8c243cda12cf2e53094618a6cde9",
                "bytes": 6135
            },
            "checks": {
                "git_blob": "a70768f87c58c0d91a4008f96a785d78c80d08fd",
                "sha256": "43eb28ec28555c690e7c4f4b9c9a1a5a08a8d629afab36e4dac30260039e48d2",
                "bytes": 214188
            }
        },
        "second": {
            "path": "reviews/SecondRepair.frontier_audit.json",
            "git_blob": "5e1fa4bbf69565d5925fb72442ad8ddacc82a13f",
            "sha256": "5b1f1b1184e1f3e4b7e1f5df0e7bee9157ede83f9cb715b3a038d8f88593d235",
            "bytes": 18834,
            "schema": "e8-second-shift-source03-independent-source-review-v1",
            "status": "PASS_SOURCE_API_EXPRESSION_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
            "source": {
                "git_blob": "81ef7af71ad944b44d680727c864f118cf5ba7bb",
                "sha256": "e68a00dc960053046681ad9c112a5742b1908d81a896386cce3515a681f98567",
                "bytes": 48368
            },
            "source_packet": {
                "git_blob": "0018750313d01b870be7815adf4b2081994b0473",
                "sha256": "de03615d9d85cd329d35265906059b6da7a9f84aaf314fe2d43b27aa04285dee",
                "bytes": 4866
            },
            "checks": {
                "git_blob": "1a56f5b425fa7bd5012277decc65cae86672fb43",
                "sha256": "2ae33a1ad65a15c94766b79a9f68ab191489200eaade73c65f09914d41105164",
                "bytes": 120420
            }
        }
    },
    "prior_phase8_mathematical_review": {
        "path": "reviews/PhaseEightRepair.periodic_gluing.json",
        "git_blob": "282e936d2a6adc3eb630e552072f33c8940635b6",
        "sha256": "aa8c6ddd43692feb1f808406dabca5989d5d592108e14ef37ed253f9b41d3c4a",
        "bytes": 70841,
        "schema": "e8-phase-eight-suffix-repair04-independent-source-review-v1",
        "status": "PASS_SOURCE_API_SCALAR_DECOMPOSITION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
        "source": {
            "git_blob": "f7a52f1a947d298b7da213ef7d0ea5103b5096bf",
            "sha256": "0fbfce68a778e8e0c9296d3a5a2baf5f3af43f896b0944bc7745bfe936b5afa0",
            "bytes": 80834
        },
        "source_packet": {
            "git_blob": "d13d5fae2661bf724f80a5afb7e87d90c4190ea4",
            "sha256": "9cffc26b84a4def6b5783ff0a6a37fb08d8f5e7cf64a2b59524fa7749b8ce904",
            "bytes": 11808
        },
        "checks": {
            "git_blob": "e34e6fabe7e9114f0c8de7558be76edde5ece69d",
            "sha256": "71155e916ffdae0bb98149bb3990990d1463681d7e70c84985d9933321389826",
            "bytes": 900208
        }
    }
}
BUNDLE_BINDINGS = [
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkPhaseEightSuffixRestriction.lean",
        "sha256": "dbaa00197dd50f1e6b7b35c8efb960ca153b2d1950fda81ba968e40c44a2a7dc",
        "bytes": 81796
    },
    {
        "path": "bundle/contracts/PhaseEight.json",
        "sha256": "bded62072f782e5368bff5eeae92e6bac1d144a38dc29026a14a0b42529ce65a",
        "bytes": 3826
    },
    {
        "path": "bundle/packets/PhaseEight.SOURCE_PACKET.json",
        "sha256": "e2b0d2b56d85ff7b347bfae5a5d9be9a73e95b7c4a4c11c08eebd645b7a63a82",
        "bytes": 11346
    },
    {
        "path": "bundle/dependencies/PhaseEight.ACCEPTED_DEPENDENCIES.json",
        "sha256": "9fa42f21d18b743a506edda74e60a6060a8b25c25e47b352bba266f90009d4c8",
        "bytes": 145020
    },
    {
        "path": "bundle/references/PhaseEight.SOURCE_API_BINDINGS.json",
        "sha256": "d57c21b64e1e508bbc6ef810a08529151e8d4ab58011384990224d0e4dfb89c9",
        "bytes": 46972
    },
    {
        "path": "bundle/reviews/PhaseEightBase.frontier_audit.json",
        "sha256": "161cd311e4c6fa2e7ed38d5772244f43c2f83f575db033a192d6c182bac6e3ad",
        "bytes": 38903
    },
    {
        "path": "bundle/reviews/PhaseEightBase.frontier_checks.json",
        "sha256": "25e54d7c0e4abc67bccffec9f36aacd4e6b3a30c335a8b195761738260e04db0",
        "bytes": 305771
    },
    {
        "path": "bundle/history/PhaseEightBase_a496.lean",
        "sha256": "42ab10dbece8bd2d013083cf786383fb7ed7bd1ee4e233bb1045a6ca00207cc2",
        "bytes": 26594
    },
    {
        "path": "bundle/history/PhaseEightPredecessor_733e.lean",
        "sha256": "d03b0b891f19cc0ab1a9564c8c9cfbbcd6111974d6265af6103665bc492d5bc3",
        "bytes": 48072
    },
    {
        "path": "bundle/history/PhaseEightPredecessor_SOURCE_PACKET_v2.json",
        "sha256": "2361e63d435f315de4fa971e739a732dbb60262f3e5b569513ef48bfa9b3db29",
        "bytes": 8926
    },
    {
        "path": "bundle/history/EXACT_ONE_REGION_INSERTION.json",
        "sha256": "7432107b60dc80d6c1d5a45d97012885cfe05165aa58359757277864352143ab",
        "bytes": 22781
    },
    {
        "path": "bundle/history/EXACT_CLOSED_GOAL_REPAIR.json",
        "sha256": "0e88ee54c299a1433d2a22aa873e932ef7ba77bd878388b4eac5276b7432871f",
        "bytes": 905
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
        "path": "bundle/dependencies/COMPLETE_ORIGINAL102.json",
        "sha256": "c1038dc9a287e7a20de2776bdc9158538a0acb69f20e44f5dcc895011b667e68",
        "bytes": 173508
    },
    {
        "path": "bundle/actual_binding/ACTUAL_FIXED622_BINDING.json",
        "sha256": "5b909c7b9c4e53016e650578dbafbffb4612ff1ae8fc4509580be92a1af2ac26",
        "bytes": 10120
    },
    {
        "path": "bundle/reviews/PhaseEightInsertion.periodic_gluing.json",
        "sha256": "d08e7ecab71246c2b3e7cac75c84f1780035dde89c76f779800bc2171a9e9a83",
        "bytes": 34615
    },
    {
        "path": "bundle/reviews/PhaseEightInsertion.periodic_checks.json",
        "sha256": "dfd9744d1100c76cc95e3d2e35caa0c8692238d7a51a585ab650d64c2a2b5753",
        "bytes": 426463
    },
    {
        "path": "bundle/proof_plan.json",
        "sha256": "ef465683b57bceeff4d802b25027b616c3cd8d7c893d69e23feb5cc0ede9ff36",
        "bytes": 320049
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkShiftedOuterPairObstruction.lean",
        "sha256": "53f1f08386643bbd6ae2cc7dac3a9c7f5f358a8f59e6b5b5e3f2bbbf1fdb6920",
        "bytes": 17993
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkSecondShiftPairRestriction.lean",
        "sha256": "e68a00dc960053046681ad9c112a5742b1908d81a896386cce3515a681f98567",
        "bytes": 48368
    },
    {
        "path": "bundle/packets/PhaseEightRepair.SOURCE_PACKET.json",
        "sha256": "9cffc26b84a4def6b5783ff0a6a37fb08d8f5e7cf64a2b59524fa7749b8ce904",
        "bytes": 11808
    },
    {
        "path": "bundle/contracts/PhaseEightRepair.json",
        "sha256": "6351396133bee7904115b334f08a830f66e2123867294b36c0ad02f70ab472ce",
        "bytes": 2859
    },
    {
        "path": "bundle/reviews/PhaseEightRepair.periodic_gluing.json",
        "sha256": "aa8c6ddd43692feb1f808406dabca5989d5d592108e14ef37ed253f9b41d3c4a",
        "bytes": 70841
    },
    {
        "path": "bundle/history/PhaseEightRepair.EXACT_INVERSE.json",
        "sha256": "9e7804dbf49688618b31ecf56391828ab0219661c87150aa32e7c724a40a5490",
        "bytes": 72796
    },
    {
        "path": "bundle/history/PhaseEightOriginal_a2c2.lean",
        "sha256": "fa7de783720d35ff0fb9c63524a76996129f7ff2b240fcfb7c479ca305a132d1",
        "bytes": 48070
    },
    {
        "path": "bundle/packets/ShiftedRepair.SOURCE_PACKET.json",
        "sha256": "f6989ce464075d0698fe09fe740a19b554db8c243cda12cf2e53094618a6cde9",
        "bytes": 6135
    },
    {
        "path": "bundle/reviews/ShiftedRepair.frontier_audit.json",
        "sha256": "e129462d557bbd9b8176d3333a91f262bfdaf1bd3574f6297e546cc1e8a11192",
        "bytes": 16772
    },
    {
        "path": "bundle/history/ShiftedRepair.EXACT_INVERSE.json",
        "sha256": "48ae129dd5d18306ef93ead6cdf964c66a30fe5f0cd2dc80ee117341f3a6b9bf",
        "bytes": 8241
    },
    {
        "path": "bundle/references/ShiftedRepair.API.json",
        "sha256": "42ba87356acc9138be3e9eabff71970e628557d210aef2f09e0bfe92a9e9f27e",
        "bytes": 2146
    },
    {
        "path": "bundle/dependencies/ShiftedRepair.COMPLETE102.json",
        "sha256": "d72b2ed0d3ec02800fc2355a481c78df258c6ea855709abadf678bf0c1baeaf0",
        "bytes": 144135
    },
    {
        "path": "bundle/history/ShiftedOriginal_60d8.lean",
        "sha256": "6a4e82f4d69a68682bba95ebb1199b85c4ceda1c0348001b25676891b8f89c30",
        "bytes": 16957
    },
    {
        "path": "bundle/packets/SecondRepair.SOURCE_PACKET.json",
        "sha256": "de03615d9d85cd329d35265906059b6da7a9f84aaf314fe2d43b27aa04285dee",
        "bytes": 4866
    },
    {
        "path": "bundle/reviews/SecondRepair.frontier_audit.json",
        "sha256": "5b1f1b1184e1f3e4b7e1f5df0e7bee9157ede83f9cb715b3a038d8f88593d235",
        "bytes": 18834
    },
    {
        "path": "bundle/history/SecondRepair.EXACT_INVERSE.json",
        "sha256": "bd2b819dff4b87fa845090fe9fc108c8f1b6bc5500ebd682a3451f4056591f19",
        "bytes": 3940
    },
    {
        "path": "bundle/references/SecondRepair.API.json",
        "sha256": "33ecccdb646ecfc0bc16813805aa72c2b2b75712bccbcf11824516e046c2be16",
        "bytes": 4977
    },
    {
        "path": "bundle/dependencies/SecondRepair.COMPLETE102.json",
        "sha256": "59500a98173abd85e2744f91be26b1ed4894c62b84520b341a99d5225dc14bfc",
        "bytes": 138012
    },
    {
        "path": "bundle/history/SecondOriginal_2a03.lean",
        "sha256": "9e87f4695a1a6b73f1538fb339dc9bfda46d6130cc5063a7171d680431c4ba1d",
        "bytes": 48263
    },
    {
        "path": "bundle/specification/PHASE8_SHIFTED_SECOND_TARGET_DESCRIPTOR.json",
        "sha256": "94c8f27b186a277e9a9bba42191aaea11f61369831a817aeb6f73e47862f9d7b",
        "bytes": 78061
    },
    {
        "path": "bundle/packets/PhaseEightRepair02.SOURCE_PACKET.json",
        "sha256": "21b0dc64792a6ccb9018839526f9bc15a396489a101bfa8403e4511aa3143300",
        "bytes": 8222
    },
    {
        "path": "bundle/contracts/PhaseEightRepair02.json",
        "sha256": "5402fa7df2347e2c30b9cb9756ea3217487ec6e16337c2b0427f82de9daad207",
        "bytes": 4208
    },
    {
        "path": "bundle/reviews/PhaseEightRepair02.periodic_gluing.json",
        "sha256": "58e82b0b51d0b18df40b6268a3f8e03eb4d5c6dbf12378db5ffa4d95c36ae562",
        "bytes": 23096
    },
    {
        "path": "bundle/reviews/PhaseEightRepair02.periodic_checks.json",
        "sha256": "079d1e578d1a940fc51c94db99bb729691f5ca96a982b4f8d238a8b4a63098bf",
        "bytes": 305677
    },
    {
        "path": "bundle/history/PhaseEightRepair02.EXACT_INVERSE.json",
        "sha256": "2765cea54dfe35a846fb42b4d03cc37c3b996aa3772099f8610612bbc37e7f28",
        "bytes": 4823
    },
    {
        "path": "bundle/history/PhaseEightFailed_f7a.lean",
        "sha256": "0fbfce68a778e8e0c9296d3a5a2baf5f3af43f896b0944bc7745bfe936b5afa0",
        "bytes": 80834
    },
    {
        "path": "bundle/dependencies/PhaseEightRepair02.COMPLETE102.json",
        "sha256": "cdb918a792a1ee83b852d443a2bba10f16c57dbd55362290d057677d1d902ffd",
        "bytes": 144668
    },
    {
        "path": "bundle/history/PhaseEightRepair02.DECLARATION_TYPES.json",
        "sha256": "205b69b91a2cd9ff61b36f90d2890610e0b9260b733f43a93a59762cc61ebd08",
        "bytes": 5834
    }
]
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/phase8_shifted_second02_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/phase8_shifted_second02_from_fixed622_v1"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
LOCAL_BRANCH = "e8-native-source/e8-phase8-shifted-second02"
COHORT_ID = "phase8shiftedsecond02"
TARGET_ORDER = [
    "P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction",
    "P196.NeutralNineCap.EightBulkShiftedOuterPairObstruction",
    "P196.NeutralNineCap.EightBulkSecondShiftPairRestriction"
]
TARGET_BINDINGS = {
    "P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction": {
        "module": "P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseEightSuffixRestriction.lean",
        "sha256": "dbaa00197dd50f1e6b7b35c8efb960ca153b2d1950fda81ba968e40c44a2a7dc",
        "bytes": 81796,
        "imports": [
            "P196.NeutralNineCap.EightBulkLocalColumns",
            "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
            "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_four_cell_plateau_impossible",
            "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_equal_pair_predecessor",
            "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_suffix_alternatives",
            "NeutralNineCap.EightBulkPhaseEightSuffixRestriction.returning_phase_eight_equal_pair_alternatives"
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
    "P196.NeutralNineCap.EightBulkShiftedOuterPairObstruction": {
        "module": "P196.NeutralNineCap.EightBulkShiftedOuterPairObstruction",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkShiftedOuterPairObstruction.lean",
        "sha256": "53f1f08386643bbd6ae2cc7dac3a9c7f5f358a8f59e6b5b5e3f2bbbf1fdb6920",
        "bytes": 17993,
        "imports": [
            "P196.NeutralNineCap.EightBulkLocalColumns",
            "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
            "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkShiftedOuterPairObstruction.returning_phase_one_shifted_pair_obstruction"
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
    "P196.NeutralNineCap.EightBulkSecondShiftPairRestriction": {
        "module": "P196.NeutralNineCap.EightBulkSecondShiftPairRestriction",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkSecondShiftPairRestriction.lean",
        "sha256": "e68a00dc960053046681ad9c112a5742b1908d81a896386cce3515a681f98567",
        "bytes": 48368,
        "imports": [
            "P196.NeutralNineCap.EightBulkLocalColumns",
            "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
            "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkSecondShiftPairRestriction.returning_phase_one_four_cell_second_shift_exclusion",
            "NeutralNineCap.EightBulkSecondShiftPairRestriction.returning_phase_one_second_shift_pair_restriction"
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
    "printed_endpoints": 7,
    "restored_endpoints": 0,
    "new_endpoints": 7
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
    "printed_endpoints": 7,
    "endpoint_counts": [
        4,
        1,
        2
    ],
    "accepted_dependency_count": 102,
    "per_source_dependency_counts": {
        "P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction": 102,
        "P196.NeutralNineCap.EightBulkShiftedOuterPairObstruction": 102,
        "P196.NeutralNineCap.EightBulkSecondShiftPairRestriction": 102
    },
    "same_cohort_imports": [],
    "requires_LocalColumns": True,
    "requires_MovingStencil": False,
    "requires_EvenTerminalBoundary": True,
    "requires_Scalar03": True,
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
    need(manifest["schema"] == "e8-phase8-shifted-second-hosted-static-input-files-v1" and
         manifest["status"] == "EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    need(manifest["input_checkpoint_prefix"] == INPUT_CHECKPOINT and
         manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 52 and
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
         sorted(expected, key=lambda item: item["path"]), "Exact 52-input copy readback differs")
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
               "historical_required_result_intake", "phase8_shifted_second_staging", "original_native_intake",
               "original_partitioned_intake", "base_sibling_intake", "base_sibling_profile",
               "composition_profile"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE and
         new["scope"]["actual622_bound"] is True and new["scope"]["native_consumer_dispatch_closed"] is True,
         "Only the fixed three-source, seven-endpoint bound scope is allowed")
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
    stage = new["phase8_shifted_second_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL622_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 102 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] == [] and
         stage["endpoint_counts"] == [4, 1, 2] and
         stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all102_required_imports_must_equal_actual_restored_map"] is True,
         "Current exact dependency binding differs")
    specification = read_json(pinned(bundle, {key: STAGING["closed_source_descriptor"][key]
                                            for key in ("path", "sha256", "bytes")}))
    need(specification["schema"] == "e8-phase8-shifted-second-closed-source-descriptor-v1" and
         specification["status"] == "EXACT_SOURCES_AND_GENUINE_REVIEWS_CLOSED_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 3 and
         specification["scope"]["target_count"] == 3 and
         specification["scope"]["endpoint_count"] == 7 and
         specification["scope"]["endpoint_counts"] == [4, 1, 2] and
         specification["scope"]["same_cohort_imports"] == [] and
         specification["scope"]["union_dependency_count"] == 102 and
         specification["scope"]["pending_mathematical_imports"] == [],
         "Closed repaired Phase8/Shifted/Second seven-endpoint descriptor differs")
    original = specification["phase8_original_target"]
    target = TARGET_BINDINGS[TARGET_ORDER[0]]
    base_item = STAGING["base_mathematical_review"]
    base_report = read_json(pinned(bundle, {key: base_item[key] for key in ("path", "sha256", "bytes")}))
    need(base_report["schema"] == base_item["schema"] ==
         "e8-phase-eight-suffix-restriction-independent-review-v1" and
         base_report["status"] == base_item["status"] ==
         "PASS_SOURCE_API_AND_PHYSICAL_ADAPTER_REVIEW_ONLY_UNCOMPILED" and
         base_report["source"]["module"] == TARGET_ORDER[0] and
         {key: base_report["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         base_item["source"] and base_report["source_packet"] == base_item["source_packet"] and
         base_report["independent_checks"] == base_item["checks"] and
         base_report["source_scope"]["target_count"] == 1 and
         base_report["source_scope"]["endpoint_count"] == 2 and
         base_report["accepted_input_review"]["complete_required_record_count"] == 102 and
         base_report["accepted_input_review"]["all_complete_records_equal_actual622"] is True and
         base_report["blocking_findings"] == [] and base_report["source_edits_requested"] == [] and
         all(type(value) is int and value == 0 for value in base_report["actions"].values()),
         "Genuine complete base source/API peer differs")
    need([item["text"] for item in base_report["source_scope"]["public_headers"]] ==
         [item["source_header"] + " by" for item in original["intended_types"][2:]],
         "Inherited base statements are not the reviewed exact headers")
    item = STAGING["insertion_mathematical_review"]
    report = read_json(pinned(bundle, {key: item[key] for key in ("path", "sha256", "bytes")}))
    need(report["schema"] == item["schema"] ==
         "e8-phase-eight-predecessor-insertion-independent-review-v1" and
         report["status"] == item["status"] ==
         "PASS_SOURCE_API_PHYSICAL_INSERTION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         report["source"]["module"] == TARGET_ORDER[0] and
         {key: report["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         {key: original[key] for key in ("git_blob", "sha256", "bytes")} == item["source"] and
         report["source_packet"] == item["source_packet"] == original["source_packet"] and
         report["independent_checks"] == item["checks"] and
         report["scope"]["reused_base_review"]["source"] == base_item["source"] and
         report["scope"]["reused_base_review"]["review"] ==
         {key: base_item[key] for key in ("git_blob", "sha256", "bytes")} and
         report["scope"]["reused_base_review"]["checks"] == base_item["checks"],
         "Final insertion and one-site repair peer source linkage differs")
    need(len(report["source_files"]) == 1 and report["source_files"][0]["total_endpoints"] == 4 and
         report["source_files"][0]["status"] == "UNCOMPILED" and
         report["source_files"][0]["new_reviewed_endpoints"] == target["endpoints"][:2] and
         [value["name"] for value in report["new_public_types"]] == target["endpoints"][:2] and
         [value["type"] + " :=" for value in report["new_public_types"]] ==
         [value["source_header"] for value in original["intended_types"][:2]] and
         report["accepted_input_review"]["total_actual_pairs"] == 622 and
         report["accepted_input_review"]["required_complete_records"] == 102 and
         report["accepted_input_review"]["exact_recursive_closure"] is True and
         report["accepted_input_review"]["direct_imports"] == target["imports"] and
         report["integrity_review"]["corrected_a496_to_a2c2"]["old_utf8_bytes_preserved"] ==
         base_item["source"]["bytes"] and
         report["integrity_review"]["corrected_733e_to_a2c2"]["exact_changed_sites"] == 1 and
         report["integrity_review"]["corrected_733e_to_a2c2"]["all_other_source_bytes_exact"] is True and
         report["blocking_findings"] == [] and
         type(report["new_mathematical_acceptance"]) is int and report["new_mathematical_acceptance"] == 0 and
         all(type(value) is int and value == 0 for value in report["actions"].values()),
         "Genuine final four-endpoint peer scope, original102 or zero-action boundary differs")
    source_packet = read_json(regular(bundle, "packets/PhaseEight.SOURCE_PACKET.json"))
    contract = read_json(regular(bundle, "contracts/PhaseEight.json"))
    need(source_packet["schema"] == "e8-phase-eight-suffix-predecessor-source-packet-v3" and
         source_packet["status"] == "SOURCE_ONLY_UNCOMPILED_SEPARATE_SUCCESSOR_NOT_ACTIVATED" and
         source_packet["source"] == report["source"] and
         source_packet["scope"]["targets"] == 1 and source_packet["scope"]["total_endpoints"] == 4 and
         source_packet["scope"]["required_project_records"] == 102 and
         source_packet["scope"]["actual_input_pairs"] == 622 and
         source_packet["scope"]["pending_internal_imports"] == [] and
         source_packet["integrity"]["old_26594_bytes_preserved"] is True and
         source_packet["compiler_helper_or_census"] is False and
         source_packet["original_apis_or_opaque_payloads"] is False and source_packet["ref_mutation"] is False and
         contract["schema"] == "e8-phase-eight-suffix-predecessor-contract-v3" and
         contract["source"] == item["source"] and contract["total_endpoint_count"] == 4 and
         contract["input"]["actual_pairs"] == 622 and contract["input"]["required_project_records"] == 102 and
         contract["input"]["internal_pending_imports"] == [],
         "Exact final source packet or conditional four-endpoint contract differs")
    repair_item = STAGING["prior_phase8_mathematical_review"]
    repair_report = read_json(pinned(bundle, {key: repair_item[key] for key in ("path", "sha256", "bytes")}))
    repair_packet = read_json(regular(bundle, "packets/PhaseEightRepair.SOURCE_PACKET.json"))
    repair_contract = read_json(regular(bundle, "contracts/PhaseEightRepair.json"))
    repair_inverse = read_json(regular(bundle, "history/PhaseEightRepair.EXACT_INVERSE.json"))
    current = specification["phase8_previous_target"]
    current_pin = {key: current[key] for key in ("git_blob", "sha256", "bytes")}
    need(repair_report["schema"] == repair_item["schema"] ==
         "e8-phase-eight-suffix-repair04-independent-source-review-v1" and
         repair_report["status"] == repair_item["status"] ==
         "PASS_SOURCE_API_SCALAR_DECOMPOSITION_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         repair_report["source"]["module"] == current["module"] and
         {key: repair_report["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         repair_item["source"] == current_pin and
         repair_report["source_packet"] == repair_item["source_packet"] == current["source_packet"] and
         repair_report["independent_checks"] == repair_item["checks"] and
         repair_report["original_failed_source"] ==
         {key: original[key] for key in ("git_blob", "sha256", "bytes")} and
         repair_report["exact_repair"]["complete_forward_and_reverse_hash_equality"] is True and
         repair_report["exact_repair"]["unchanged_public_theorems"] == 4 and
         repair_report["exact_repair"]["unchanged_declaration_types"] == 10 and
         repair_report["exact_repair"]["unchanged_imports_options_and_print_order"] is True and
         repair_report["dependencies"]["records_checked"] == 102 and
         repair_report["dependencies"]["records_equal_full_actual622_map"] is True and
         repair_report["dependencies"]["pending_imports"] == [] and
         repair_report["blockers"] == repair_report["source_changes_requested"] == [] and
         type(repair_report["checks"]["fail"]) is int and repair_report["checks"]["fail"] == 0 and
         all(type(value) is int and value == 0 for value in repair_report["actions"].values()),
         "Current Phase8 repair source, genuine peer or complete102 boundary differs")
    reviewed_headers = {value["name"]: value["header"] for value in repair_report["public_types"]}
    need(all(reviewed_headers[value["endpoint"].rsplit(".", 1)[1]] == value["source_header"]
             for value in current["intended_types"]) and
         repair_inverse["schema"] == "e8-phase-eight-suffix-native-failure-exact-repair-v1" and
         repair_inverse["original"] == repair_report["original_failed_source"] and
         repair_inverse["repaired"] == current_pin and repair_inverse["region_count"] == 7 and
         repair_inverse["forward_and_reverse_verified"] is True and
         repair_inverse["all_ten_declaration_types_unchanged"] is True and
         repair_packet["schema"] == "e8-phase-eight-suffix-native-failure-source-repair-packet-v4" and
         repair_packet["source"] == repair_report["source"] and
         repair_packet["scope"]["target_count"] == 1 and repair_packet["scope"]["endpoint_count"] == 4 and
         repair_packet["scope"]["accepted_input_pairs"] == 622 and
         repair_packet["scope"]["required_project_imports"] == 102 and
         repair_packet["scope"]["pending_imports"] == [] and
         repair_contract["schema"] == "e8-phase-eight-suffix-source-repair04-contract-v1" and
         repair_contract["source"] == repair_report["source"] and
         repair_contract["old_source"] == repair_report["original_failed_source"] and
         repair_contract["endpoint_count"] == 4 and repair_contract["project_import_count"] == 102 and
         all(type(value) is int and value == 0 for value in repair_packet["actions"].values()) and
         all(type(value) is int and value == 0 for value in repair_contract["actions"].values()),
         "Current Phase8 fixed repair, unchanged statement or source-only contract differs")
    repair02_item = STAGING["current_mathematical_reviews"]["phase8"]
    repair02_report = read_json(pinned(bundle, {key: repair02_item[key]
                                               for key in ("path", "sha256", "bytes")}))
    repair02_packet = read_json(regular(bundle, "packets/PhaseEightRepair02.SOURCE_PACKET.json"))
    repair02_contract = read_json(regular(bundle, "contracts/PhaseEightRepair02.json"))
    repair02_inverse = read_json(regular(bundle, "history/PhaseEightRepair02.EXACT_INVERSE.json"))
    repair02_types = read_json(regular(bundle, "history/PhaseEightRepair02.DECLARATION_TYPES.json"))
    repair02_deps = read_json(regular(bundle, "dependencies/PhaseEightRepair02.COMPLETE102.json"))
    repair02_target = specification["targets"][0]
    repair02_pin = {key: repair02_target[key] for key in ("git_blob", "sha256", "bytes")}
    need(repair02_report["schema"] == repair02_item["schema"] ==
         "e8-phase-eight-suffix-source-repair02-independent-source-review-v1" and
         repair02_report["status"] == repair02_item["status"] ==
         "PASS_SOURCE_API_EXPRESSION_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         repair02_report["subject"]["candidate"] == repair02_item["candidate"] and
         repair02_report["subject"]["tree"] == repair02_item["tree"] and
         repair02_report["source"]["module"] == repair02_target["module"] == TARGET_ORDER[0] and
         {key: repair02_report["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         repair02_item["source"] == repair02_pin and
         repair02_report["source_files"] == [repair02_report["source"]] and
         repair02_report["source_packet"] == repair02_report["subject"]["source_packet"] ==
         repair02_item["source_packet"] == repair02_target["source_packet"] and
         repair02_report["checks"] == repair02_item["checks"] and
         repair02_report["independent_checks"] == repair02_item["check_counts"] and
         repair02_report["independent_checks"]["total"] == 463 and
         type(repair02_report["independent_checks"]["failed"]) is int and
         repair02_report["independent_checks"]["failed"] == 0 and
         repair02_report["blockers"] == repair02_report["source_changes_requested"] == [] and
         repair02_report["actions"] == repair02_item["allowed_actions"] and
         all(type(value) is int for value in repair02_report["actions"].values()),
         "Phase8 repair02 genuine independent peer or exact source binding differs")
    need(repair02_report["scope"] == {"modules": 1, "endpoints": 4, "declaration_types": 10,
             "accepted_external_records": 102, "pending_providers": 0,
             "changed_regions": 5, "source_only": True} and
         repair02_report["exact_repair"]["baseline"] == current_pin and
         repair02_report["exact_repair"]["forward_and_reverse_full_bytes_equal"] is True and
         len(repair02_report["exact_repair"]["groups"]) == 5 and
         repair02_report["dependencies"]["records_checked"] == 102 and
         repair02_report["dependencies"]["complete_original_records_equal"] is True and
         repair02_report["dependencies"]["direct_imports"] == repair02_target["imports"] and
         repair02_report["dependencies"]["pending_providers"] == [] and
         repair02_report["dependencies"]["native_object"] is None and
         repair02_report["dependencies"]["native_receipt"] is None and
         repair02_report["dependencies"]["new_accepted_context"] is None and
         all(value is None for value in repair02_report["future"].values()),
         "Phase8 repair02 source-only scope or complete dependency boundary differs")
    repair02_headers = {value["name"]: value["type"] + " :="
                        for value in repair02_report["public_types"]}
    need(len(repair02_headers) == 4 and
         all(repair02_headers[value["endpoint"].rsplit(".", 1)[1]] == value["source_header"]
             for value in repair02_target["intended_types"]) and
         repair02_packet["schema"] == "e8-phase-eight-suffix-source-repair02-v1" and
         repair02_packet["status"] == "SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_PEER" and
         repair02_packet["source"] == repair02_report["source"] and
         repair02_packet["original_failed_source"] == current_pin and
         repair02_packet["prior_genuine_source_peer"] ==
         {key: repair_item[key] for key in ("git_blob", "sha256", "bytes")} and
         repair02_packet["scope"] == {"modules": 1, "endpoints": 4,
             "accepted_external_records": 102, "pending_providers": 0, "new_accepted_credit": 0} and
         {value["name"]: value["type"] + " :=" for value in repair02_packet["public_endpoints"]} ==
         {value["endpoint"]: value["source_header"] for value in repair02_target["intended_types"]},
         "Phase8 repair02 packet or unchanged four public statement types differ")
    need(repair02_inverse["schema"] == "e8-phase-eight-repair02-exact-inverses-v1" and
         repair02_inverse["baseline"] == current_pin and repair02_inverse["current"] == repair02_pin and
         len(repair02_inverse["groups"]) == 5 and
         repair02_inverse["full_forward_and_inverse_verified"] is True and
         repair02_inverse["all10_declaration_types_unchanged"] is True and
         repair02_inverse["imports_and_options_unchanged"] is True and
         repair02_types["schema"] == "e8-phase-eight-repair02-type-preservation-v1" and
         repair02_types["baseline"] == current_pin and repair02_types["current"] == repair02_pin and
         repair02_types["count"] == len(repair02_types["declarations"]) == 10 and
         repair02_types["all_exact"] is True and
         repair02_contract["schema"] == "e8-phase-eight-repair02-contract-v1" and
         repair02_contract["status"] == "SOURCE_ONLY_UNCOMPILED" and
         repair02_contract["source"] == repair02_pin and repair02_contract["baseline"] == current_pin and
         repair02_contract["exact_changes"] == repair02_packet["source_derivation"] ==
         repair02_report["exact_repair"]["derivation"] and
         repair02_contract["declaration_preservation"] == repair02_packet["declaration_types"] and
         repair02_contract["all10_declaration_types_unchanged"] is True and
         repair02_contract["all_imports_options_and_resource_limits_unchanged"] is True and
         repair02_contract["new_axioms"] == [] and
         type(repair02_contract["new_accepted_credit"]) is int and
         repair02_contract["new_accepted_credit"] == 0 and
         repair02_contract["actual_source_freeze"] is None and repair02_contract["native_result"] is None,
         "Phase8 repair02 exact five-region inverse, declaration types or source-only contract differs")
    need(repair02_deps["schema"] == "e8-phase-eight-repair02-original-dependencies-v1" and
         repair02_deps["source"] == repair02_pin and
         repair02_deps["accepted_record_count"] == len(repair02_deps["complete_accepted_records"]) == 102 and
         repair02_deps["complete_accepted_records"] ==
         read_json(regular(bundle, "dependencies/COMPLETE_ORIGINAL102.json"))["records"] and
         repair02_deps["direct_imports"] == repair02_target["imports"] and
         repair02_deps["actual_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         repair02_deps["actual_input"]["map_pair_count"] == 622 and
         repair02_deps["pending_providers"] == [] and
         repair02_deps["native_object"] is None and repair02_deps["native_receipt"] is None and
         repair02_deps["new_accepted_context"] is None and
         repair02_packet["dependencies"] == repair02_contract["dependencies"] ==
         repair02_report["dependencies"]["descriptor"],
         "Phase8 repair02 complete original102 records or pending-status boundary differs")
    shifted_item = STAGING["current_mathematical_reviews"]["shifted"]
    shifted_report = read_json(pinned(bundle, {key: shifted_item[key] for key in ("path", "sha256", "bytes")}))
    shifted_packet = read_json(regular(bundle, "packets/ShiftedRepair.SOURCE_PACKET.json"))
    shifted_inverse = read_json(regular(bundle, "history/ShiftedRepair.EXACT_INVERSE.json"))
    shifted_api = read_json(regular(bundle, "references/ShiftedRepair.API.json"))
    shifted_deps = read_json(regular(bundle, "dependencies/ShiftedRepair.COMPLETE102.json"))
    shifted = specification["targets"][1]
    shifted_pin = {key: shifted[key] for key in ("git_blob", "sha256", "bytes")}
    need(shifted_report["schema"] == shifted_item["schema"] ==
         "e8-shifted-pair-numeric-normalization-independent-source-review-v1" and
         shifted_report["status"] == shifted_item["status"] ==
         "PASS_SOURCE_API_EXPRESSION_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         shifted_report["source"]["module"] == shifted["module"] and
         {key: shifted_report["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         shifted_item["source"] == shifted_pin and
         shifted_report["source_packet"] == shifted_item["source_packet"] == shifted["source_packet"] and
         shifted_report["validation"]["checks"] == shifted_item["checks"] and
         type(shifted_report["validation"]["failed_checks"]) is int and
         shifted_report["validation"]["failed_checks"] == 0 and
         shifted_report["validation"]["blockers"] == [] and
         shifted_report["scope"]["edits"] == 30 and
         shifted_report["scope"]["public_endpoints"] == 1 and
         shifted_report["scope"]["all_public_and_private_declaration_types_unchanged"] is True and
         shifted_report["scope"]["all_scalar_premises_unchanged"] is True and
         shifted_report["dependencies"]["actual_pairs"] == 622 and
         shifted_report["dependencies"]["complete_original_records"] == 102 and
         shifted_report["dependencies"]["all_complete_records_exact"] is True and
         shifted_report["dependencies"]["new_source_already_in_input"] is False and
         all(type(value) is int and value == 0 for value in shifted_report["actions"].values()),
         "Genuine Shifted repair peer, complete original records or zero-action boundary differs")
    need(shifted_packet["schema"] == "e8-shifted-pair-numeric-normalization-repair01-v1" and
         shifted_packet["module"] == shifted["module"] and
         {key: shifted_packet["source"][key] for key in ("git_blob", "sha256", "bytes")} == shifted_pin and
         shifted_packet["endpoint"] == shifted["endpoints"][0] and
         shifted_packet["source_changes"]["exact_edits"] == 30 and
         shifted_packet["source_changes"]["public_type_unchanged"] is True and
         shifted_packet["source_changes"]["scalar_premises_unchanged"] is True and
         shifted_inverse["schema"] == "e8-shifted-pair-normalized-numeric-source-inverse-v1" and
         shifted_inverse["before"] == shifted_packet["original_source"] ==
         shifted_report["original_source"] and
         shifted_inverse["after"] == shifted_pin and len(shifted_inverse["edits"]) == 30 and
         shifted_inverse["full_old_source_restored_exact"] is True and
         shifted_api["schema"] == "e8-shifted-normalization-api-boundary-v1" and
         shifted_api["module"] == shifted["module"] and
         shifted_api["public_type"] == shifted_report["public_types"][0] and
         [value + ":=" for value in shifted_report["public_types"]] ==
         [value["source_header"] for value in shifted["intended_types"]] and
         shifted_deps["schema"] == "e8-shifted-normalization-complete-original102-v1" and
         shifted_deps["count"] == 102 and shifted_deps["input"]["pairs"] == 622 and
         shifted_deps["complete_original_records"] ==
         read_json(regular(bundle, "dependencies/COMPLETE_ORIGINAL102.json"))["records"] and
         all(type(value) is int and value == 0 for value in shifted_packet["actions"].values()),
         "Shifted exact source repair, unchanged public type or original102 differs")
    second_item = STAGING["current_mathematical_reviews"]["second"]
    second_report = read_json(pinned(bundle, {key: second_item[key] for key in ("path", "sha256", "bytes")}))
    second_packet = read_json(regular(bundle, "packets/SecondRepair.SOURCE_PACKET.json"))
    second_inverse = read_json(regular(bundle, "history/SecondRepair.EXACT_INVERSE.json"))
    second_api = read_json(regular(bundle, "references/SecondRepair.API.json"))
    second_deps = read_json(regular(bundle, "dependencies/SecondRepair.COMPLETE102.json"))
    second = specification["targets"][2]
    second_pin = {key: second[key] for key in ("git_blob", "sha256", "bytes")}
    need(specification["current_source_reviews"] == STAGING["current_mathematical_reviews"] and
         second_report["schema"] == second_item["schema"] ==
         "e8-second-shift-source03-independent-source-review-v1" and
         second_report["status"] == second_item["status"] ==
         "PASS_SOURCE_API_EXPRESSION_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         second_report["source"]["module"] == second["module"] and
         {key: second_report["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         second_item["source"] == second_pin and
         second_report["source_packet"] == second_item["source_packet"] == second["source_packet"] and
         {key: second_report["independent_checks"][key] for key in ("git_blob", "sha256", "bytes")} ==
         second_item["checks"] and second_report["independent_checks"]["all_pass"] is True and
         second_report["target_count"] == 1 and second_report["endpoint_count"] == 2 and
         second_report["verdict"]["blocking_findings"] == [] and
         type(second_report["verdict"]["source_changes_requested"]) is int and
         second_report["verdict"]["source_changes_requested"] == 0 and
         second_report["verdict"]["seven_regions_exact"] is True and
         second_report["verdict"]["all_eight_types_unchanged"] is True and
         second_report["verdict"]["all_two_public_types_unchanged"] is True and
         second_report["verdict"]["all_102_complete_records_unchanged"] is True and
         second_report["dependencies"]["complete_original_record_count"] == 102 and
         second_report["dependencies"]["exact_recursive_project_closure"] == 102 and
         second_report["dependencies"]["actual622_identity_reused_from_executed_fixed_native_plan"] == ACCEPTED and
         second_report["dependencies"]["new_source_or_object_input_invented"] is False and
         type(second_report["new_mathematical_acceptance"]) is int and
         second_report["new_mathematical_acceptance"] == 0 and
         all(type(value) is int and value == 0 for value in second_report["actions"].values()),
         "Genuine Second03 peer, original102 or uncompiled boundary differs")
    second_headers = {value["name"]: value["type"] + ":="
                      for value in second_report["unchanged_scope"]["full_public_types"]}
    need(all(second_headers[value["endpoint"].rsplit(".", 1)[1]] == value["source_header"]
             for value in second["intended_types"]) and
         second_packet["schema"] == "e8-secondshift-source03-v1" and
         second_packet["module"] == second["module"] and
         {key: second_packet["source"][key] for key in ("git_blob", "sha256", "bytes")} == second_pin and
         set(second_packet["endpoints"]) == set(second["endpoints"]) ==
         set(second_report["public_endpoints"]) and
         second_packet["dependencies"]["original_input_pairs"] == 622 and
         second_packet["dependencies"]["complete_original_records"] == 102 and
         second_packet["exact_corrections"]["regions"] == 7 and
         second_packet["exact_corrections"]["public_types_unchanged"] == 2 and
         second_packet["exact_corrections"]["scalar_recurrence_facts_unchanged"] is True and
         second_inverse["schema"] == "e8-secondshift-source03-exact-inverse-v1" and
         second_inverse["original"] == second_packet["original_source"] == second_report["original_source"] and
         second_inverse["repaired"] == {key: second[key] for key in ("sha256", "bytes")} and
         len(second_inverse["edits"]) == 7 and second_inverse["full_inverse_exact"] is True and
         second_api["schema"] == "e8-secondshift-source03-public-and-private-types-v1" and
         len(second_api["types"]) == 8 and second_api["all_type_texts_unchanged"] is True and
         len(second_deps) == 102 and second_deps ==
         read_json(regular(bundle, "dependencies/COMPLETE_ORIGINAL102.json"))["records"] and
         all(type(value) is int and value == 0 for value in second_packet["actions"].values()),
         "Second03 fixed seven-expression repair or original dependency record differs")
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
    need(binding["schema"] == "e8-phase8-shifted-second-fixed622-actual-binding-contract-v1" and
         binding["status"] == "ACTUAL_FIXED622_BOUND_SOURCE_UNCOMPILED" and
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
    need(complete["schema"] == "e8-phase8-shifted-second-logical102-complete-records-v1" and
         complete["count"] == len(complete["records"]) == 102 and
         complete["original_local616_count"] == 100 and complete["canonical_map_created"] is False,
         "Original102 logical record scope differs")
    for name, record in complete["records"].items():
        need(name in accepted and accepted[name] == record, "Complete original record changed: " + name)
    seen = set()
    def visit(name, local_seen):
        need(name not in TARGET_BINDINGS and name in accepted, "Dependency is not an original accepted module")
        if name in local_seen:
            return
        local_seen.add(name)
        for child in accepted[name]["imports"]:
            if child.startswith("P196."):
                visit(child, local_seen)
    per_source = {}
    for name in TARGET_ORDER:
        local_seen = set()
        for child in TARGET_BINDINGS[name]["imports"]:
            need(child.startswith("P196.") and child not in TARGET_BINDINGS,
                 "No standard or same-cohort direct import is allowed")
            visit(child, local_seen)
        original = next(item for item in specification["targets"] if item["module"] == name)
        need(sorted(local_seen) == original["required_project_dependency_names"] and
             len(local_seen) == original["required_project_dependency_count"] and
             complete["per_target"][name]["names"] == sorted(local_seen),
             "Per-source original project closure differs")
        per_source[name] = len(local_seen)
        seen.update(local_seen)
    need(per_source == STAGING["per_source_project_dependency_counts"] and
         sorted(seen) == STAGING["required_project_dependency_names"] and
         set(complete["records"]) == seen and len(seen) == 102,
         "Exact complete union102 differs")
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
    need(len(prepared) == len({name for name, _ in prepared}) == 55, "Exact fresh data-write scope differs")
    writes = []
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
        writes.append({key: item[key] for key in ("path", "sha256", "bytes")})
        writes[-1]["replaced_original_sha256"] = None
    for path, source in prepared:
        binding = copy_file(source, c["source_repo"] / relative(path))
        writes.append({"path": path, **binding, "replaced_original_sha256": None})
    need(len(writes) == len({item["path"] for item in writes}) == STAGING["fresh_write_count"] == 62,
         "Exact complete control/source write scope differs")
    need(git_status(c, "exact-staged-inputs") == {item["path"]: "??" for item in writes},
         "Unexpected source changes")
    review_dir = c["evidence"] / "staging"
    need(not os.path.lexists(review_dir), "Preserve previous staging record")
    review_dir.mkdir()
    output = {"path": NEW_PLAN, "sha256": sha(c["source_repo"] / NEW_PLAN),
              "bytes": (c["source_repo"] / NEW_PLAN).stat().st_size}
    write_json(review_dir / "STAGING_REVIEW.json", {
        "schema": "e8-phase8-shifted-second-source-staging-review-v1",
        "status": "STAGED_SOURCE_ONLY_NOT_RUN", "helper_sha256": sha(Path(__file__)),
        "base_head": SOURCE, "base_tree": SOURCE_TREE, "base_plan_sha256": SOURCE_PLAN_SHA,
        "native_input": ACCEPTED,
        "initial_git_status_before_validator_overlay": [],
        "initial_git_status": {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS},
        "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "source_plan_outputs": {COHORT_ID: output}, "writes": writes,
        "selected_target_count": 3, "selected_endpoint_count": 7,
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
    return {"status": "PHASE8_SHIFTED_SECOND_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": output, "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "staging_review_sha256": sha(review_dir / "STAGING_REVIEW.json"),
        "target_count": 3, "printed_endpoints": 7, "required_project_dependencies": 102,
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
    need(record["schema"] == "e8-phase8-shifted-second-source-staging-review-v1" and
         record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and
         record["helper_sha256"] == sha(Path(__file__)) and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Source staging has not produced the fixed three-source, seven-endpoint scope")
    need(record["all_accepted_source_files_preserved"] is True and
         record["all_new_targets_uncompiled"] is True and
         record["initial_git_status_before_validator_overlay"] == [] and
         record["initial_git_status"] == {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS} and
         record["selected_target_count"] == 3 and record["selected_endpoint_count"] == 7 and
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
    prior = prior_phase(c, "prepare", "PHASE8_SHIFTED_SECOND_STAGED_SOURCE_ONLY_NOT_COMPILED")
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
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "phase8_shifted_second_source_pins.json")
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
        "Freeze reviewed repaired Phase8, Shifted and Second seven endpoints over original fixed622"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "phase8_shifted_second_source.bundle"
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
    result = {"schema": "e8-phase8-shifted-second-source-freeze-receipt-v1",
        "status": "PHASE8_SHIFTED_SECOND_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "phase8_shifted_second_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "source_input_plan_sha256": record["source_input_plan_sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 3, "printed_endpoints": 7, "literal_modules": 0, "proof_modules": 3,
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




