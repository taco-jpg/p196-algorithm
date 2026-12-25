#!/usr/bin/env python3
"""Publish one already reviewed Git object graph to one new archival ref.
No mathematical verifier, Lean command, source edit, force push, or owned-ref update.
"""
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import urllib.error
import urllib.parse
import urllib.request

REPO = "taco-jpg/p196-algorithm"
OWNED_BRANCH = "research/serotine95-mixed-prefix-20261224"
PUBLISHER_BRANCH = "research/serotine95-publication-recovery-20261224"
EXPECTED_OWNED = "bb707528373b52e5dc38b893be0e310fcf150c73"
CANDIDATE = "95c18eee8416b5b6c59c28c48ce509916a046847"
CANDIDATE_TREE = "3caee6dbd35dcdd31cb85e17b409eeaefbc62487"
ORIGINAL_PACKET = "145a41bcd5af2d7b82d8bcfd5494092a09c430cb"
ARCHIVE_BRANCH = "research/serotine95-arithmetic3-published-95c18eee"
PACKETS = [
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/",
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/",
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/"
]
EXPECTED_PARENTS = [EXPECTED_OWNED, "46abee9d9a5ae7949c7aa2e5936bacbd6a55217f", "0e6589c228941625bdc26ac4397375e827d04114", "7a3f4f3a1cc447dc6f8433bc070be8cf1b35bc65", "a8cf3ac0d2ac37924206010620b699c5be545349", "be5319ace22fbeae5d02fd99b5844b76448a13cc"]
EXPECTED_FILES = {
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/baseline-controller.py.txt": [
        "100644",
        "7b73cf51670940181bcfd95fabaf8cc0f13442f1",
        58826
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/baseline-workflow.yml.txt": [
        "100644",
        "9896513117aacb0cb339e4af5278eb7d55bc38cd",
        3210
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/CHECKPOINT.md": [
        "100644",
        "750c6e1ad4b6feaac9b0b11278dc48b89bd89f42",
        1757
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/CONTINUATION.json": [
        "100644",
        "32e5793b9d445b12bbc799c453f40f167110419b",
        1417
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/CONTROL_DELTA.json": [
        "100644",
        "7f39d7ad439a2c3603afecc792e715243789a61a",
        22312
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/DEPENDENCY_GRAPH.json": [
        "100644",
        "31287a352729ff0db0e19d44489245df145b6a71",
        4760
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/independent_control_review/COMBINED_REVIEW.json": [
        "100644",
        "7ad50f029d669e205a2aa5d7590bbbf8e1a21282",
        19536
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/INTAKE.json": [
        "100644",
        "a76a54800b73f32cf4ce9ed91e84474173ba0f9e",
        22833
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/minimal-dependency-closure.json": [
        "100644",
        "215d8b0e6898f2353e822dc3c56c56773cc1aadf",
        7470
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original_control4_gate.py.txt": [
        "100644",
        "2403f4dbe56ffee984684058ff9b2e71c8a06dec",
        43401
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/ORIGINAL_INPUT_BINDINGS.json": [
        "100644",
        "f4f76b33f464f9f67b2902eef407fdc89c4b1fd3",
        7283
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original_provider.py": [
        "100644",
        "e969a2dce43251a5076fdee82d5aaaca212e3c95",
        21943
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original-control4-acceptance-review.json": [
        "100644",
        "a175938eea5f450bef85e7413926164de4a58123",
        11218
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original-control4-api-artifacts.json": [
        "100644",
        "3afda1afbe37a983ac8b98b28a675ec395e6f114",
        1552
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original-control4-api-jobs.json": [
        "100644",
        "3e35776738c121003124e06042fef07f2f44011d",
        2826
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original-control4-api-run.json": [
        "100644",
        "e2b58f32609b80086741899c6b6d3d017636c8df",
        12580
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original-control4-evidence.zip": [
        "100644",
        "e603333896453fc942ca3ed46e2487550e8e967e",
        7221277
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original-control4-reuse-bindings.json": [
        "100644",
        "e5e41f4f0b8ddaa132029fdf017f2a357a49289a",
        5104
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original-foundation-acceptance.json": [
        "100644",
        "3f9e0ac8e7b560815d66ffa1e8ae2dcbe2ae016e",
        226922
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original-temporal-evidence.tar.gz": [
        "100644",
        "6467eac5e5b75e570a1fa647ad5c7d852dc73e4d",
        1582581
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original92_SHA256SUMS.json": [
        "100644",
        "9774d37c27055bf6448d8563eaf72d4535e70341",
        11100
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/original92-actual-evidence.tar.gz": [
        "100644",
        "1f70556031ef5f7113c9a85e8c8b6829f9af1c4f",
        5577941
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/prepare_fifth_tuple_cover_arithmetic4_gate.py": [
        "100644",
        "84f7719fd0bc4295bd471ac353fe9449f96f096f",
        61410
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/READINESS.json": [
        "100644",
        "bca0a84e58b3c38dfd2a8505902770944fdd26d4",
        1377
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/research-serotine95-fifth-tuple-cover-arithmetic4.yml.txt": [
        "100644",
        "02fa148729de0d581e6f97fd6dfe08dcc060b040",
        3267
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/reviews/Baseline.ROOT_CONTROL_REVIEW.json": [
        "100644",
        "4a3a09f1c3adda485b6d333d2e27acafafb27a9c",
        12936
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/reviews/FiveFuture.COMBINED_REVIEW.json": [
        "100644",
        "484d83341b976254342dfe4b529a4caa77c82e41",
        17099
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/reviews/FiveIncoming.COMBINED_REVIEW.json": [
        "100644",
        "de5c8544035c460384ffa3aa294155ab0e0613fe",
        41740
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/reviews/Nine.COMBINED_REVIEW.json": [
        "100644",
        "acf6e7c83a4b9009253f50b260242e5102114131",
        11022
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/reviews/Six.COMBINED_REVIEW.json": [
        "100644",
        "ff5dee59e7d24501f94b760a0fd0f9f53dd1bdbb",
        6276
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/scope.json": [
        "100644",
        "1d4bb96f724d53e80e37fcf27026a32ce920f2e5",
        12074
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/SOURCE_MANIFEST.json": [
        "100644",
        "3e55783b4ac351c37963d510156e79dfe36e8273",
        18391
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/FiveFutureImportedAudit.lean.txt": [
        "100644",
        "504ed287610946c88bdfea9da3a0d4dd703d4c8c",
        1021
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/FiveIncomingImportedAudit.lean.txt": [
        "100644",
        "66c6fd8e1762d059ce37ed4f6e34f812ca48bdec",
        2597
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/NineImportedAudit.lean.txt": [
        "100644",
        "958f71789305f6178834ca1b0e2116f1b9f77289",
        8386
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/OuterElevenNineFifthTupleFiveFutureArithmetic.lean.txt": [
        "100644",
        "c25a5c5039fdaad5637eddf0d98e2dce97e0a61f",
        3905
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/OuterElevenNineFifthTupleFiveIncomingArithmetic.lean.txt": [
        "100644",
        "8f778862536eb9c81befcb4cd287f4829b45fb26",
        15036
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/OuterElevenNineFifthTupleNineArithmetic.lean.txt": [
        "100644",
        "cce94bca09c2649cd2d5cc563054e36d947d5884",
        28858
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/OuterElevenNineFifthTupleSixArithmetic.lean.txt": [
        "100644",
        "30dd5e01fe3df152b536ef5d62a0b00a19f37ed2",
        4807
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/SixImportedAudit.lean.txt": [
        "100644",
        "b3ba14fd094b7795634b4bcba57d2f6863564c9f",
        1260
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/STATIC_BINDING_CHECKS.json": [
        "100644",
        "0556ecec500ffe50249d46f952ff5170d145b039",
        15515
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/baseline-controller.py.txt": [
        "100644",
        "72dbcfff03c6a5cff9455f23a84a23616d2a69a3",
        58640
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/baseline-workflow.yml.txt": [
        "100644",
        "bb06329752eff4baf0a8d461303f5fc9caef92cd",
        3114
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/CHECKPOINT.md": [
        "100644",
        "bb0b22f836a27847c4d7739ea82d7851748b9156",
        2305
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/CONTINUATION.json": [
        "100644",
        "191496a801df98ca99cba88532d432933c462a29",
        1521
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/CONTROL_DELTA.json": [
        "100644",
        "bbb2b21bde100137e70cd54aa59e247cfd867a9b",
        28983
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/INTAKE.json": [
        "100644",
        "a76a54800b73f32cf4ce9ed91e84474173ba0f9e",
        22833
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/minimal-dependency-closure.json": [
        "100644",
        "215d8b0e6898f2353e822dc3c56c56773cc1aadf",
        7470
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original_control4_gate.py.txt": [
        "100644",
        "2403f4dbe56ffee984684058ff9b2e71c8a06dec",
        43401
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/ORIGINAL_INPUT_BINDINGS.json": [
        "100644",
        "e3d272c70704f396bc0c991bf03316ae7076a9f7",
        10761
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original_provider.py": [
        "100644",
        "e969a2dce43251a5076fdee82d5aaaca212e3c95",
        21943
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original-control4-acceptance-review.json": [
        "100644",
        "a175938eea5f450bef85e7413926164de4a58123",
        11218
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original-control4-api-artifacts.json": [
        "100644",
        "3afda1afbe37a983ac8b98b28a675ec395e6f114",
        1552
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original-control4-api-jobs.json": [
        "100644",
        "3e35776738c121003124e06042fef07f2f44011d",
        2826
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original-control4-api-run.json": [
        "100644",
        "e2b58f32609b80086741899c6b6d3d017636c8df",
        12580
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original-control4-evidence.zip": [
        "100644",
        "e603333896453fc942ca3ed46e2487550e8e967e",
        7221277
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original-control4-reuse-bindings.json": [
        "100644",
        "e5e41f4f0b8ddaa132029fdf017f2a357a49289a",
        5104
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original-foundation-acceptance.json": [
        "100644",
        "3f9e0ac8e7b560815d66ffa1e8ae2dcbe2ae016e",
        226922
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original-temporal-evidence.tar.gz": [
        "100644",
        "6467eac5e5b75e570a1fa647ad5c7d852dc73e4d",
        1582581
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original92_SHA256SUMS.json": [
        "100644",
        "9774d37c27055bf6448d8563eaf72d4535e70341",
        11100
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/original92-actual-evidence.tar.gz": [
        "100644",
        "1f70556031ef5f7113c9a85e8c8b6829f9af1c4f",
        5577941
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/prepare_fifth_tuple_four_arithmetic_gate.py": [
        "100644",
        "7b73cf51670940181bcfd95fabaf8cc0f13442f1",
        58826
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/READBACKS.json": [
        "100644",
        "960ad92e06d65bc642b7e30defa6bf93112326d0",
        12971
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/READINESS.json": [
        "100644",
        "ca2a4c8186e18361d29b1bc5e5adcf7150c74607",
        1675
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/research-serotine95-fifth-tuple-four-arithmetic.yml.txt": [
        "100644",
        "9896513117aacb0cb339e4af5278eb7d55bc38cd",
        3210
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/reviews/Arithmetic.COMBINED_REVIEW.json": [
        "100644",
        "c1f217e19f7df57582b73fcfeaa9500bc7a8c0e5",
        15134
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/reviews/Baseline.ROOT_CONTROL_REVIEW.json": [
        "100644",
        "33c62d104f6299128318ce98547de94b2b70d054",
        12825
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/ROOT_CONTROL_REVIEW.json": [
        "100644",
        "4a3a09f1c3adda485b6d333d2e27acafafb27a9c",
        12936
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/scope.json": [
        "100644",
        "6ad346dfe6aaa49cf4f68ff0129cef5397b9d208",
        4359
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/SOURCE_MANIFEST.json": [
        "100644",
        "bc977192e39481afd4546db205e008a89ad16fce",
        2844
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/sources/ImportedAudit.lean.txt": [
        "100644",
        "4c3ff18c4e8a14c5aa19d41ef2a7c3749e5ed648",
        2197
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/sources/OuterElevenNineFifthTupleFourArithmetic.lean.txt": [
        "100644",
        "1170c518fa8e6b4262b7a4718eaf1691a1222ef5",
        8231
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/STATIC_BINDING_CHECKS.json": [
        "100644",
        "39fd75c68dc1137cea577095d5246c2f6901b7a7",
        35102
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/ANCESTRY_BINDINGS.json": [
        "100644",
        "0c2e8fc44ceb97c6edf66b19836d59039a4734ab",
        3746
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/baseline-controller.py.txt": [
        "100644",
        "a713dadc819fe9a7dbcab66f822eb10807b24472",
        59927
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/baseline-root-control-review.json": [
        "100644",
        "917d65f2f9f8782dd9034e943c2e64bbc3185779",
        11973
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/baseline-workflow.yml.txt": [
        "100644",
        "44f4b0d75c1cf85849ec14609a69401cc7cf0306",
        3171
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/CHECKPOINT.md": [
        "100644",
        "6adb7782838619ff3e78b72667d80ab389d5c8b9",
        2757
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/COHORT_GRAPH.json": [
        "100644",
        "7e5cce640f472bbd2f88171c73097dc26b2409b6",
        5415
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/CONTINUATION.json": [
        "100644",
        "21774c921fc5adb1e262c4616ea6cffd1bd97744",
        1792
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/CONTROL_DELTA.json": [
        "100644",
        "973c1d680c3535345dcc32b3f72578fb5adb5af6",
        16974
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/independent_control_review/COMBINED_REVIEW.json": [
        "100644",
        "b8bad99b0e5126c5bb9b3747e35740396dba42fa",
        14814
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/INTAKE.json": [
        "100644",
        "a76a54800b73f32cf4ce9ed91e84474173ba0f9e",
        22833
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/MANIFEST.json": [
        "100644",
        "5e04056a997cf23987cc43fc5c404b2ffe6cc502",
        14096
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/minimal-dependency-closure.json": [
        "100644",
        "215d8b0e6898f2353e822dc3c56c56773cc1aadf",
        7470
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original_control4_gate.py.txt": [
        "100644",
        "2403f4dbe56ffee984684058ff9b2e71c8a06dec",
        43401
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/ORIGINAL_INPUT_BINDINGS.json": [
        "100644",
        "4f6481a2f59ab029869970be83d3cd11f17f7e7c",
        11730
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original_provider.py": [
        "100644",
        "e969a2dce43251a5076fdee82d5aaaca212e3c95",
        21943
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original-control4-acceptance-review.json": [
        "100644",
        "a175938eea5f450bef85e7413926164de4a58123",
        11218
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original-control4-api-artifacts.json": [
        "100644",
        "3afda1afbe37a983ac8b98b28a675ec395e6f114",
        1552
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original-control4-api-jobs.json": [
        "100644",
        "3e35776738c121003124e06042fef07f2f44011d",
        2826
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original-control4-api-run.json": [
        "100644",
        "e2b58f32609b80086741899c6b6d3d017636c8df",
        12580
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original-control4-evidence.zip": [
        "100644",
        "e603333896453fc942ca3ed46e2487550e8e967e",
        7221277
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original-control4-reuse-bindings.json": [
        "100644",
        "e5e41f4f0b8ddaa132029fdf017f2a357a49289a",
        5104
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original-foundation-acceptance.json": [
        "100644",
        "3f9e0ac8e7b560815d66ffa1e8ae2dcbe2ae016e",
        226922
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original-source-deltas/FourEight.SOURCE_DELTA.json": [
        "100644",
        "fc2237887eec8e08cfebbbc251d744e9791f846b",
        1698
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original-temporal-evidence.tar.gz": [
        "100644",
        "6467eac5e5b75e570a1fa647ad5c7d852dc73e4d",
        1582581
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original92_SHA256SUMS.json": [
        "100644",
        "9774d37c27055bf6448d8563eaf72d4535e70341",
        11100
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/original92-actual-evidence.tar.gz": [
        "100644",
        "1f70556031ef5f7113c9a85e8c8b6829f9af1c4f",
        5577941
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/POST_PUBLICATION_VERIFICATION.json": [
        "100644",
        "f12b3b9ff5de6c094e218c2b510692ee5b7384a4",
        18470
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/prepare_final_sixth_arithmetic2_gate.py": [
        "100644",
        "f466de0e86ddc8401cca47b3fb89373e4477fee6",
        59428
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/READINESS.json": [
        "100644",
        "2a49218d56bb808766de3f38a89c50a0b61812df",
        1193
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/research-serotine95-final-sixth-arithmetic2.yml.txt": [
        "100644",
        "31c11f58ed13cd89c8cb6571b6554e10c1e1cd27",
        3157
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/reviews/FourEight.COMBINED_REVIEW.json": [
        "100644",
        "0e6f075f4f6e2a2f41e5d3672cf4e6bb38a2d001",
        19664
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/reviews/SmallFourFive.COMBINED_REVIEW.json": [
        "100644",
        "67e753e0e8b317fa3f9a2014f074ca33a573b41d",
        12817
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/reviews/SmallFourFive.ROOT_SYNTAX_DELTA_REVIEW.json": [
        "100644",
        "e2f187494fd03753b85eaa79219779fbdccf6440",
        2361
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/ROOT_CONTROL_REVIEW.json": [
        "100644",
        "b9dbffb3168c0fd69b859c37462404bef696ed1a",
        11214
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/scope.json": [
        "100644",
        "7174a0c93d761a1c5a2bc03e36ff4da4ff523e57",
        9189
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/SOURCE_MANIFEST.json": [
        "100644",
        "486be9249e83bfdd1c76a29b757a311fa9a70b39",
        10666
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/sources/ImportedAudit1.lean.txt": [
        "100644",
        "7b7a4d5492c755c89fcb49c97a63f84bd3c21bf5",
        1848
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/sources/ImportedAudit2.lean.txt": [
        "100644",
        "6e380116059df35a280d395d5c49ec8e885a8a4e",
        1783
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/sources/OuterElevenNineSixthColumnFourEightArithmetic.lean.txt": [
        "100644",
        "3f5ee2978f767d993fa34a6deaf3fa4fc4fcb271",
        12530
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/sources/OuterElevenNineSixthColumnTwoSixFiveSmallArithmetic.lean.txt": [
        "100644",
        "75fc6a307428f50caed72a01a144e4c70109a335",
        9297
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/STATIC_BINDING_CHECKS.json": [
        "100644",
        "25a6f4967ec6ea5a2e56eec0694857419ace4d8f",
        8494
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/VALIDATE_PACKET.js": [
        "100644",
        "ab310f56a0a65cf570bc4029ee335d4b1051bbc0",
        10649
    ]
}
EXACT_SHA256_PINS = {
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/prepare_fifth_tuple_four_arithmetic_gate.py": [
        58826,
        "621149200fa65c5cfb4e67d29c2e51e6efc78bda5a06a4d2d5b9b30c61cdcd05"
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/research-serotine95-fifth-tuple-four-arithmetic.yml.txt": [
        3210,
        "95a0a5a920857640de9d972573ed4525e904a068cc2b48a68b96c12a44282a26"
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/scope.json": [
        4359,
        "308acca795913ae5f887c27e781c77fdb7daae1ea989ff493b91881b0c835c59"
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/sources/OuterElevenNineFifthTupleFourArithmetic.lean.txt": [
        8231,
        "a638aafb74300702dd9a1b45e340f8892634d84006aeb3e517ed29f1981e2a19"
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/sources/ImportedAudit.lean.txt": [
        2197,
        "f31a9379e085efb73f2283c5449cba3563ca661d884697d0727fafe445705a1a"
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/reviews/Arithmetic.COMBINED_REVIEW.json": [
        15134,
        "a39f324be99e4d2d27b141712c13d862451703db03855eb94243f33ed7dd0640"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/prepare_fifth_tuple_cover_arithmetic4_gate.py": [
        61410,
        "d3490b77b12630cd655221520fbaa8e5a09a7b04765eed1a56035be2cbe0a71b"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/research-serotine95-fifth-tuple-cover-arithmetic4.yml.txt": [
        3267,
        "bed19d03f39af0a5492c99be845355ed03a1dfa3109d24efdf700e48b90a3714"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/scope.json": [
        12074,
        "37bb66559b3b9b8443e8867c5e92e131b16cab8ff2dd14d2d5bfcfc60e023061"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/OuterElevenNineFifthTupleFiveFutureArithmetic.lean.txt": [
        3905,
        "1d9d78242e55a612d0e922b17185d2584352a68360c2144381986a90ed9134cb"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/FiveFutureImportedAudit.lean.txt": [
        1021,
        "ebf1ee914f94f67fee5b623f421b8b056bcf83c3c6fabd09d8103e018387e62f"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/reviews/FiveFuture.COMBINED_REVIEW.json": [
        17099,
        "f0edd591c341ea7fd50a70a256d903992311cd2952e6feaa28aa0c2954ff3e7c"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/OuterElevenNineFifthTupleFiveIncomingArithmetic.lean.txt": [
        15036,
        "bad6894f8486df26a465f8a2c70a268c4cf08c5763caa94d38b6aaf806389187"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/FiveIncomingImportedAudit.lean.txt": [
        2597,
        "79cbbde16d3b5daddd37ecc759df5287dfe06b3b9b96b26e9ea08816d74ab259"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/reviews/FiveIncoming.COMBINED_REVIEW.json": [
        41740,
        "baa95a03fb6f9b205371306b336276409f541f297abee441e891b0442d72d16f"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/OuterElevenNineFifthTupleSixArithmetic.lean.txt": [
        4807,
        "18c80e4a2d4f07cfa35d565bfa5aaffbe8bfe280077b74af23f6761a7f35f37f"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/SixImportedAudit.lean.txt": [
        1260,
        "692780532bb38422f96bf67216f1ae64ea9543cf3cbd17f8def25c7a0dd1a4d8"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/reviews/Six.COMBINED_REVIEW.json": [
        6276,
        "41479c9771c97c742496a93e219f67a22e94b8bc3d4d0631fc646af537546cfa"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/OuterElevenNineFifthTupleNineArithmetic.lean.txt": [
        28858,
        "dbb67cc7897d7bf4c2b65db3a44783f42f551218574eb7d52520176d8c3331c0"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/sources/NineImportedAudit.lean.txt": [
        8386,
        "2c172ca7b5d0ce3d9b0282a5114830d9e3330a45f4c03e05a6a0bb4af3b5f221"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/reviews/Nine.COMBINED_REVIEW.json": [
        11022,
        "4455454df1ba919e5baa638fcf97f6de99f29da5d4d043712677c645685f0398"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/prepare_final_sixth_arithmetic2_gate.py": [
        59428,
        "a3abc19a0b18a7973c1df9c388df946d4415dbe8fff1fe200d7274f948ad3170"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/research-serotine95-final-sixth-arithmetic2.yml.txt": [
        3157,
        "6bf0d0081edfb2cfad6b42229e9dd1ca6f79b9607b2c920e67480d0cebbc7dbe"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/scope.json": [
        9189,
        "7f3a6fca86ad2eca506a70cdc21d00f55c088320a70c073f0e620557e1b5eedb"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/sources/OuterElevenNineSixthColumnFourEightArithmetic.lean.txt": [
        12530,
        "025c84c59e333e746595a72fcad61571341da144d784b7e8e6dbce17dc23e2ee"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/sources/ImportedAudit1.lean.txt": [
        1848,
        "f2586a2f13d09118a915bb3e3e289e8378940d62a273d6851bbc162511d4f4b4"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/reviews/FourEight.COMBINED_REVIEW.json": [
        19664,
        "09ed6ace6efd9056672098302d25a824ce09200faae394cda6c2906dd75a5398"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/sources/OuterElevenNineSixthColumnTwoSixFiveSmallArithmetic.lean.txt": [
        9297,
        "41e0124a08aeb4ba65456972c140f9ef79de2f63edc56bff23a96f2579985235"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/sources/ImportedAudit2.lean.txt": [
        1783,
        "a3d457025c68800f4988f800dc512a99e757954c61d13b4b632576347a84c0b1"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/reviews/SmallFourFive.COMBINED_REVIEW.json": [
        12817,
        "3a8813e960cd50d939296284a488fc40b2d5130e63aab709b5b28097851255cb"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/reviews/SmallFourFive.ROOT_SYNTAX_DELTA_REVIEW.json": [
        2361,
        "f8a2bf6f09f0e261f6d987a407928ab13588f3494a6c4e803898eeb0cb00b385"
    ],
    "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/ROOT_CONTROL_REVIEW.json": [
        12936,
        "32288cceae4147ccd4512de74034a98969803e73143dc2f6861c6796dd002cd0"
    ],
    "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/independent_control_review/COMBINED_REVIEW.json": [
        19536,
        "9a0b29aa5ca7a0000cf0f26d9a3ed897fd8be314e5f9f59c07feb390b06c74a5"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/independent_control_review/COMBINED_REVIEW.json": [
        14814,
        "e35dee8d6d3c8db37990b44fbcf9375dacbd9b8984a98020bdf02791caa4324b"
    ],
    "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/ROOT_CONTROL_REVIEW.json": [
        11214,
        "5536eb93326b6f312db1795593de1b9fffab7520fe9503819c52a2c7ab9860e0"
    ]
}
CONTROL_REVIEW_PINS = [
    [
        "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/ROOT_CONTROL_REVIEW.json",
        "PASS"
    ],
    [
        "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/independent_control_review/COMBINED_REVIEW.json",
        "PASS_STATIC_CONTROL_REVIEW_NATIVE_PENDING"
    ],
    [
        "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/independent_control_review/COMBINED_REVIEW.json",
        "CONTROL_REVIEW_PASS_ACTIVATION_PENDING"
    ],
    [
        "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/ROOT_CONTROL_REVIEW.json",
        "PASS"
    ]
]
SCOPE_CONTRACTS = [
    [
        "research/checkpoints/serotine95-fifth-tuple-four-arithmetic-gate/scope.json",
        [
            "activation_base",
            "root_control_review"
        ],
        1,
        2
    ],
    [
        "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/scope.json",
        [
            "activation_base",
            "root_control_review"
        ],
        4,
        10
    ],
    [
        "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/scope.json",
        [
            "activation_base",
            "root_control_review",
            "activation_head",
            "source_snapshot_commit"
        ],
        2,
        2
    ]
]
EXPECTED_ANCESTRY = [
    "d07c21736707393685df7afd2465562ed8a6a073",
    "da76ad3132e742ada0fd4e6a71270f20e4c52564",
    "a8cf3ac0d2ac37924206010620b699c5be545349",
    "46abee9d9a5ae7949c7aa2e5936bacbd6a55217f",
    "4f94429712ba7b515d68425668f1192da5dd9a31",
    "b135959ef50daf44e4688eee3cee3237a6c41d42",
    "3e159d8612e34c43342d9feaa538176fc107a525",
    "1d66f38ef8b50035fe75f76347f97f1a52080dba",
    "6855bc1247836da980e30c526dffe41d7446aef0",
    "d450983856f7a337c736129833c13693c1afc52d",
    "b3a4a4a5a9efc3a0fb1c2b6cb43760a1d9836953",
    "62983361fa25d145b73d3bfdc305f1e68f84d1f2",
    "e872d092e02ddfcfebab15ca4ff31c3333712fc0",
    "b9c962534a1d08517cd9e77fd08594830305bd52",
    "3b133b46af02b558e6586b465f87a711bb3162f7",
    "c8e8991dcb41d46340017bf7de89b4aeca0686fc",
    "be5319ace22fbeae5d02fd99b5844b76448a13cc",
    "74a084cfaf0bb8939c75a5dc05da22f826a11326",
    "0e6589c228941625bdc26ac4397375e827d04114",
    "9d2e38c9897531b69bac1be51e80f273343ae0c6",
    "7a3f4f3a1cc447dc6f8433bc070be8cf1b35bc65"
]
SCRIPT_PATH = "research/checkpoints/serotine95-remaining-arithmetic-publication/publish_exact_git_objects.py"
WORKFLOW_PATH = ".github/workflows/research-serotine95-publish-exact-git.yml"
MAX_API = 1800
MAX_COMMITS = 128
MAX_TREES = 1024
MAX_BLOBS = 512
MAX_BYTES = 96 * 1024 * 1024
MAX_BLOB_BYTES = 12 * 1024 * 1024
stats = {"api_calls": 0, "commits": 0, "trees": 0, "blobs": 0, "new_object_bytes": 0}
visiting = set()
receipt_path = Path(os.environ["RUNNER_TEMP"]) / "r95-exact-git-publication.json"

def require(ok, label):
    if not ok:
        raise RuntimeError(label)

def oid(value):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value), "invalid Git object identity")
    return value

def git(*args, data=None, allow_failure=False):
    result = subprocess.run(["git", *args], input=data, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=180, check=False)
    if result.returncode != 0 and not allow_failure:
        raise RuntimeError("git command failed: " + args[0] + " code=" + str(result.returncode)
                           + " stderr=" + result.stderr.decode("utf-8", "replace")[-3000:])
    return result

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("unexpected Git API redirect")

opener = urllib.request.build_opener(NoRedirect)

def api(path, absent_ok=False):
    require(path.startswith("/git/"), "unexpected API scope")
    stats["api_calls"] += 1
    require(stats["api_calls"] <= MAX_API, "API bound exceeded")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPO + path,
        headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-r95-exact-git-publication"})
    try:
        with opener.open(request, timeout=60) as response:
            body = response.read(20 * 1024 * 1024 + 1)
        require(len(body) <= 20 * 1024 * 1024, "API response bound exceeded")
        return json.loads(body)
    except urllib.error.HTTPError as error:
        if error.code == 404 and absent_ok:
            return None
        raise RuntimeError("Git API HTTP " + str(error.code) + " for " + path) from None

def present(identity, kind):
    result = git("cat-file", "-t", oid(identity), allow_failure=True)
    if result.returncode != 0:
        return False
    require(result.stdout.strip().decode() == kind, "existing object type mismatch")
    return True

def install(identity, kind, data):
    require(isinstance(data, bytes), "object bytes required")
    expected = hashlib.sha1((kind + " " + str(len(data))).encode() + b"\0" + data).hexdigest()
    require(expected == identity, "immutable " + kind + " bytes do not reproduce original identity")
    stats["new_object_bytes"] += len(data)
    require(stats["new_object_bytes"] <= MAX_BYTES, "object byte bound exceeded")
    result = git("hash-object", "-w", "-t", kind, "--stdin", data=data)
    require(result.stdout.strip().decode() == identity, "Git object write identity mismatch")

def blob(identity):
    if present(identity, "blob"):
        return
    stats["blobs"] += 1
    require(stats["blobs"] <= MAX_BLOBS, "blob bound exceeded")
    value = api("/git/blobs/" + oid(identity))
    require(value["sha"] == identity and value["encoding"] == "base64", "blob API identity mismatch")
    require(type(value["size"]) is int and 0 <= value["size"] <= MAX_BLOB_BYTES, "blob size bound")
    data = base64.b64decode("".join(value["content"].splitlines()), validate=True)
    require(len(data) == value["size"], "blob size mismatch")
    install(identity, "blob", data)

def tree(identity):
    if present(identity, "tree"):
        return
    stats["trees"] += 1
    require(stats["trees"] <= MAX_TREES, "tree bound exceeded")
    value = api("/git/trees/" + oid(identity))
    require(value["sha"] == identity and value.get("truncated") is False, "tree API identity mismatch")
    pieces = []
    names = set()
    for entry in value["tree"]:
        name, mode, kind, child = entry["path"], entry["mode"], entry["type"], oid(entry["sha"])
        require(isinstance(name, str) and name not in ("", ".", "..")
                and "/" not in name and "\0" not in name and name not in names, "invalid tree entry")
        names.add(name)
        require((mode, kind) in {("040000", "tree"), ("100644", "blob"),
                ("100755", "blob"), ("120000", "blob"), ("160000", "commit")}, "unexpected Git mode")
        if kind == "tree":
            tree(child)
        elif kind == "blob":
            blob(child)
        raw_mode = "40000" if mode == "040000" else mode
        pieces.append((raw_mode + " " + name).encode("utf-8") + b"\0" + bytes.fromhex(child))
    install(identity, "tree", b"".join(pieces))

def identity_line(value):
    name, email = value["name"], value["email"]
    require(all(isinstance(s, str) and "\n" not in s and "\r" not in s and "\0" not in s
                for s in (name, email)), "invalid commit identity")
    require("<" not in name and ">" not in name and "<" not in email and ">" not in email,
            "invalid commit identity delimiter")
    date = datetime.datetime.fromisoformat(value["date"].replace("Z", "+00:00"))
    require(date.tzinfo is not None, "commit date lacks timezone")
    return name + " <" + email + "> " + str(int(date.timestamp())) + " -0800"

def commit(identity):
    if present(identity, "commit"):
        return
    require(identity not in visiting, "commit graph cycle")
    visiting.add(identity)
    stats["commits"] += 1
    require(stats["commits"] <= MAX_COMMITS, "commit bound exceeded")
    value = api("/git/commits/" + oid(identity))
    require(value["sha"] == identity and value["verification"]["reason"] == "unsigned"
            and value["verification"]["signature"] is None, "unsupported original commit encoding")
    parents = [oid(p["sha"]) for p in value["parents"]]
    require(len(parents) == len(set(parents)) and len(parents) <= 8, "invalid original parents")
    root_tree = oid(value["tree"]["sha"])
    message = value["message"]
    require(isinstance(message, str) and "\0" not in message, "invalid original message")
    raw = ("tree " + root_tree + "\n"
           + "".join("parent " + parent + "\n" for parent in parents)
           + "author " + identity_line(value["author"]) + "\n"
           + "committer " + identity_line(value["committer"]) + "\n\n" + message).encode("utf-8")
    # This exact encoding was independently checked against three actual commits.
    # Any different original encoding is a hard failure; no metadata is invented.
    require(hashlib.sha1(b"commit " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == identity,
            "original commit metadata does not reproduce exact bytes")
    for parent in parents:
        commit(parent)
    tree(root_tree)
    install(identity, "commit", raw)
    visiting.remove(identity)

def ref(branch, absent_ok=False):
    value = api("/git/ref/heads/" + urllib.parse.quote(branch, safe="/"), absent_ok)
    if value is None:
        return None
    require(value["ref"] == "refs/heads/" + branch and value["object"]["type"] == "commit",
            "unexpected reference response")
    return oid(value["object"]["sha"])

def file_at(commit_id, path):
    return git("show", oid(commit_id) + ":" + path).stdout

def main():
    require(os.environ.get("GITHUB_ACTIONS") == "true", "Actions execution required")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "repository mismatch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "push event required")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + PUBLISHER_BRANCH, "publisher branch mismatch")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "repeated attempt prohibited")
    for identity in (EXPECTED_OWNED, CANDIDATE, CANDIDATE_TREE):
        oid(identity)
    require(ARCHIVE_BRANCH != "UNBOUND", "archival case binding pending")
    head = git("rev-parse", "HEAD").stdout.strip().decode()
    require(head == os.environ["GITHUB_SHA"], "checkout identity mismatch")
    expected_parent = oid(os.environ["EXPECTED_ACTIVATION_PARENT"])
    require(git("rev-parse", "HEAD^").stdout.strip().decode() == expected_parent,
            "activation parent mismatch")
    require(git("diff", "--name-only", expected_parent, "HEAD").stdout.decode().splitlines()
            == [WORKFLOW_PATH], "activation changed unrelated paths")
    require(git("show", expected_parent + ":" + SCRIPT_PATH).stdout
            == Path(SCRIPT_PATH).read_bytes(), "publisher script changed during activation")
    require(git("diff", "--exit-code").returncode == 0, "dirty checkout")
    remote = git("remote", "get-url", "origin").stdout.decode().strip()
    allowed_urls = ("https://github.com/" + REPO, "https://github.com/" + REPO + ".git")
    require(remote.rstrip("/") in allowed_urls, "unexpected Git fetch remote")
    push_urls = git("remote", "get-url", "--push", "--all", "origin").stdout.decode().splitlines()
    require(len(push_urls) == 1 and push_urls[0].rstrip("/") in allowed_urls,
            "unexpected or multiple Git push remotes")
    require(ref(OWNED_BRANCH) == EXPECTED_OWNED, "owned branch changed; no publication allowed")
    require(ref(ARCHIVE_BRANCH, True) is None, "archive already exists; do not repeat publication")
    candidate_metadata = api("/git/commits/" + CANDIDATE)
    require(candidate_metadata["tree"]["sha"] == CANDIDATE_TREE
            and [p["sha"] for p in candidate_metadata["parents"]] == EXPECTED_PARENTS,
            "candidate graph mismatch")
    commit(CANDIDATE)
    require(git("rev-parse", CANDIDATE + "^{tree}").stdout.strip().decode() == CANDIDATE_TREE,
            "candidate tree mismatch")
    changed = git("diff", "--name-only", EXPECTED_OWNED, CANDIDATE).stdout.decode().splitlines()
    require(len(PACKETS) == 3 and len(EXPECTED_FILES) == 115, "fixed integration scope mismatch")
    require(changed and all(any(path.startswith(prefix) for prefix in PACKETS) for path in changed),
            "candidate scope mismatch")
    require(len(changed) == 115 and set(changed) == set(EXPECTED_FILES),
            "candidate exact changed path mismatch")
    for path, (mode, identity, size) in EXPECTED_FILES.items():
        entry = git("ls-tree", CANDIDATE, "--", path).stdout.decode().splitlines()
        require(len(entry) == 1, "candidate exact file entry missing")
        metadata, actual_path = entry[0].split("\t", 1)
        require(actual_path == path and metadata == mode + " blob " + oid(identity),
                "candidate exact file object mismatch")
        require(len(file_at(CANDIDATE, path)) == size, "candidate exact file size mismatch")
    require(git("diff", "--exit-code", EXPECTED_OWNED, CANDIDATE, "--", "lean", "tools", ".github").returncode == 0,
            "canonical source tools or workflows changed")
    for path, expected_status in CONTROL_REVIEW_PINS:
        review = json.loads(file_at(CANDIDATE, path))
        require(review["status"] == expected_status and review["blockers"] == [],
                "authentic control review not passed")
        if path == "research/checkpoints/serotine95-fifth-tuple-cover-arithmetic4-gate/independent_control_review/COMBINED_REVIEW.json":
            require(review["mechanical_checks_failed"] == 0, "raw4 control checks failed")
        elif path == "research/checkpoints/serotine95-final-sixth-arithmetic2-gate/independent_control_review/COMBINED_REVIEW.json":
            require(review["executed_independent_checks"] == 96
                    and all(item["status"] == "PASS" for item in review["review_summary"]),
                    "final2 independent control checks failed")
        else:
            require(review["checks_failed"] == 0, "root control checks failed")
    for identity in EXPECTED_ANCESTRY:
        require(git("merge-base", "--is-ancestor", oid(identity), CANDIDATE).returncode == 0,
                "original reviewed ancestry missing")
    for path, null_fields, modules, endpoints in SCOPE_CONTRACTS:
        scope = json.loads(file_at(CANDIDATE, path))
        require(scope["status"] == "UNFROZEN" and all(scope[key] is None for key in null_fields),
                "mathematical activation must remain inactive")
        require(scope["new_module_count"] == modules and scope["new_endpoint_count"] == endpoints
                and scope["old_module_count"] == 4, "original separate gate count mismatch")
    for path, (size, digest) in EXACT_SHA256_PINS.items():
        data = file_at(CANDIDATE, path)
        require(len(data) == size and hashlib.sha256(data).hexdigest() == digest, "reviewed file mismatch")
    require(ref(OWNED_BRANCH) == EXPECTED_OWNED, "owned branch changed before archive publication")
    require(ref(ARCHIVE_BRANCH, True) is None, "archive ref appeared; stop")
    hook_dir = Path(os.environ["RUNNER_TEMP"]) / "r95-exact-git-create-only-hooks"
    require(not hook_dir.exists() and not hook_dir.is_symlink(), "hook directory already exists")
    hook_dir.mkdir(mode=0o700)
    hook = hook_dir / "pre-push"
    hook_source = (
        "#!/usr/bin/env python3\n"
        "import sys\n"
        "expected = " + repr(CANDIDATE) + "\n"
        "target = " + repr("refs/heads/" + ARCHIVE_BRANCH) + "\n"
        "urls = " + repr(allowed_urls) + "\n"
        "lines = sys.stdin.read().splitlines()\n"
        "ok = len(sys.argv) == 3 and sys.argv[1] == 'origin' and sys.argv[2].rstrip('/') in urls\n"
        "ok = ok and len(lines) == 1\n"
        "fields = lines[0].split() if len(lines) == 1 else []\n"
        "ok = ok and len(fields) == 4 and fields[1] == expected and fields[2] == target and fields[3] == '0' * 40\n"
        "if not ok:\n"
        "    print('Refusing push: exact single new archival ref required', file=sys.stderr)\n"
        "    sys.exit(1)\n"
    )
    hook.write_text(hook_source, encoding="utf-8")
    hook.chmod(0o700)
    result = git("-c", "core.hooksPath=" + str(hook_dir), "push", "--porcelain", "origin",
                 CANDIDATE + ":refs/heads/" + ARCHIVE_BRANCH)
    require(ref(ARCHIVE_BRANCH) == CANDIDATE, "archive publication readback mismatch")
    require(ref(OWNED_BRANCH) == EXPECTED_OWNED, "owned branch changed independently")
    receipt = {"schema": "p196-r95-exact-git-archive-publication-v1", "status": "PASS",
               "candidate": CANDIDATE, "candidate_tree": CANDIDATE_TREE, "archive_branch": ARCHIVE_BRANCH,
               "owned_branch_unchanged": EXPECTED_OWNED, "objects": stats, "changed_paths": changed,
               "source_edits": 0, "lean_calls": 0, "native_proof_calls": 0, "force_pushes": 0,
               "owned_ref_updates": 0, "mathematical_acceptance": None,
               "push_stdout": result.stdout.decode("utf-8", "replace")}
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        receipt_path.write_text(json.dumps({"status": "FAILED", "candidate": CANDIDATE,
            "objects": stats, "error_type": type(error).__name__, "error": str(error),
            "lean_calls": 0, "mathematical_acceptance": None}, indent=2) + "\n")
        raise
