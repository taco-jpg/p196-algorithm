#!/usr/bin/env python3
"""Verify thirty-six Remaining97 finite sources using forty-eight immutable original imports."""
from __future__ import annotations
import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "ci/494839-remaining97-finite36-source-verification"
WORKFLOW = ".github/workflows/p196_remaining97_finite36_source_verification.yml"
GATE = "research/checkpoints/494839-remaining97-finite36-source-verification"
SUBJECTS = (
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateSource", "93a2c7bead9ab1750cedfd781c070fc16ca97a7c"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0000", "f3077f28a29c9c043ebca635648dce88bb7efcd3"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0001", "11674757ef766c2c2383aba9665a9b828bf16b70"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0002", "37b6977807399703d27f73d4b65107e3c8e3cb47"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateData", "374e47be41cc34a7dab0e4cb1d0e90a9780ffec4"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateFiniteSupport", "ad5d2367f99a7f5088b8e3fe7dfde854a5cdcf2a"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindowDeadParts0000", "1253a680958f42df7b6ba7710242b113fbbbe640"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindowDeadParts0001", "2419436b157b17adbd97bec4d5b7c0a8b6e98476"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindowLiveParts0000", "f889ee87b226070c540da8493d0a686d2506691f"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindow", "0aff894e49d1866af40ae84bf45fc258edeec1a5"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep57Parts0000", "8c6dfe598bee2d408b9cd7c7039f57713937a265"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep57", "673deeea6056b299e006961c583165e6a872a276"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep58Parts0000", "5f56f963968543990aad0945e50ae5944c2a9385"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep58", "a7a585d5bcdc5840dd5fdfc9ad1a371d609ab6a3"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep59Parts0000", "49f5e6189226276a1cd35337ff3dfab9141963e8"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep59", "4dbebfa7cee1a1711f4953bd2a9ce602e01df496"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep60Parts0000", "042adc1746a2440609d9430e9220238d991144ac"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep60", "2c2426946a3d7a68d801086f1e293750a455eaa7"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep61Parts0000", "343b80f32818fc5acab5133612efb56be1060e1a"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep61", "9225053d4f2719ce11246e3ee30087adb3eeb9bd"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep62Parts0000", "1fe97fc3acbe9eefeb27c9e5277bd553bdad0bd6"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep62", "6d20216e306af679a72aa9db9394e9e3e29cd6c1"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep63Parts0000", "14ee5e71c543488a3c7ff20a1da4baec877bb3ad"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep63", "0819195110e5e0c8321a8b190acd877e7b087953"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep64Parts0000", "d55f009b8e166249a467a302011fa5e739dfca3b"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep64", "a16e0dfa433a1bf6d0ee30094809b7935840dcb8"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep65Parts0000", "fd42112ffa936a782e04c019da65c1f6d679f8ce"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep65", "c430ddc840e8be9fa1a9ccf83b180e4042f1fb5c"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep66Parts0000", "57aee9048a623ef7d83c8ab3e28a0ce6d1b602bf"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep66", "bd2f225f955847a901739297918f4617ff4450d8"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep67Parts0000", "209323d7bb91bd66d27de6a8cf8013746a0b462a"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep67", "7c468f76c70dd1831c8871c6df026a24e01da738"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep68Parts0000", "cec6f8d69db1f4e331a9e1d3908666a522c8c423"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep68", "97083423f62e70531b8aede584b2ca0af6811637"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateFinite", "b188a48399ea8f056f32984d12dac232900d6fef"),
    ("P196.W20ScalarT240.Terminal22Selected16Remaining97LateActual", "82b2405846bb9f8d147ceba72fc5a917a40b49db"),
)
PREVIOUS_SOURCE_PINS = {
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateSource": "93a2c7bead9ab1750cedfd781c070fc16ca97a7c",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0000": "f3077f28a29c9c043ebca635648dce88bb7efcd3",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0001": "11674757ef766c2c2383aba9665a9b828bf16b70",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0002": "37b6977807399703d27f73d4b65107e3c8e3cb47",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateData": "374e47be41cc34a7dab0e4cb1d0e90a9780ffec4",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateFiniteSupport": "ad5d2367f99a7f5088b8e3fe7dfde854a5cdcf2a",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindowDeadParts0000": "1253a680958f42df7b6ba7710242b113fbbbe640",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindowDeadParts0001": "2419436b157b17adbd97bec4d5b7c0a8b6e98476",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindowLiveParts0000": "f889ee87b226070c540da8493d0a686d2506691f",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindow": "0aff894e49d1866af40ae84bf45fc258edeec1a5",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep57Parts0000": "8c6dfe598bee2d408b9cd7c7039f57713937a265",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep57": "673deeea6056b299e006961c583165e6a872a276",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep58Parts0000": "5f56f963968543990aad0945e50ae5944c2a9385",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep58": "a7a585d5bcdc5840dd5fdfc9ad1a371d609ab6a3",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep59Parts0000": "49f5e6189226276a1cd35337ff3dfab9141963e8",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep59": "4dbebfa7cee1a1711f4953bd2a9ce602e01df496",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep60Parts0000": "042adc1746a2440609d9430e9220238d991144ac",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep60": "2c2426946a3d7a68d801086f1e293750a455eaa7",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep61Parts0000": "343b80f32818fc5acab5133612efb56be1060e1a",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep61": "9225053d4f2719ce11246e3ee30087adb3eeb9bd",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep62Parts0000": "1fe97fc3acbe9eefeb27c9e5277bd553bdad0bd6",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep62": "6d20216e306af679a72aa9db9394e9e3e29cd6c1",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep63Parts0000": "14ee5e71c543488a3c7ff20a1da4baec877bb3ad",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep63": "0819195110e5e0c8321a8b190acd877e7b087953",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep64Parts0000": "d55f009b8e166249a467a302011fa5e739dfca3b",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep64": "a16e0dfa433a1bf6d0ee30094809b7935840dcb8",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep65Parts0000": "fd42112ffa936a782e04c019da65c1f6d679f8ce",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep65": "c430ddc840e8be9fa1a9ccf83b180e4042f1fb5c",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep66Parts0000": "57aee9048a623ef7d83c8ab3e28a0ce6d1b602bf",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep66": "bd2f225f955847a901739297918f4617ff4450d8",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep67Parts0000": "209323d7bb91bd66d27de6a8cf8013746a0b462a",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep67": "7c468f76c70dd1831c8871c6df026a24e01da738",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep68Parts0000": "cec6f8d69db1f4e331a9e1d3908666a522c8c423",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep68": "97083423f62e70531b8aede584b2ca0af6811637",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateFinite": "b188a48399ea8f056f32984d12dac232900d6fef",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateActual": "82b2405846bb9f8d147ceba72fc5a917a40b49db"
}
SUBJECT_PRIOR_STATUS = {
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateSource": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0001": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0002": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateData": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateFiniteSupport": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindowDeadParts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindowDeadParts0001": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindowLiveParts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateWindow": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep57Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep57": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep58Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep58": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep59Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep59": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep60Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep60": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep61Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep61": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep62Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep62": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep63Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep63": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep64Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep64": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep65Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep65": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep66Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep66": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep67Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep67": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep68Parts0000": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep68": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateFinite": "NOT_INVOKED",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateActual": "NOT_INVOKED"
}
OFFICIAL_AUTHENTICATION_BASIS = {
    "git_blob": "94bde0aed28def17d7f73a6892972297475c6bfc",
    "bytes": 367622,
    "sha256": "f0fa1798c2473d63a63b1e59805ab8f3708ca1563fb77303456c0cf1b86f5d5e"
}
SELECTED_OFFICIAL_MODULES = ()

REUSED_OFFICIAL_OBJECTS = {
    "P196.W20ScalarT240.Terminal20TwelveFiveOneForced": {
        "source": {
            "bytes": 1702,
            "git_blob": "93454b3b92f56a73be730dc57e87d9392936501d",
            "sha256": "4fb245171aa944ff08a16b234135358698b634495ed2d6b4e8bea9876bd102c9"
        },
        "object": {
            "bytes": 43360,
            "git_blob": "f94d0dc320dad37664b7502f6918ff83559b6ba8",
            "sha256": "d6919354c085611f77383482f480dc7dfbf3ea25327b321287189e07e3f7d7f0"
        },
        "elapsed_seconds": 0.9059202500000083,
        "axiom_commands": [
            "caps_phase20_low_twelve_five_one_forced"
        ]
    },
    "P196.W20ScalarT240.Terminal45TenNineCut": {
        "source": {
            "bytes": 3787,
            "git_blob": "e7a0aa951212d960b6af9438dc33ce7b6af998a3",
            "sha256": "a242aa3b4123ba953a72280f30b485ae6b3c1cf945277f720e633e0e567a73ac"
        },
        "object": {
            "bytes": 89552,
            "git_blob": "5d9fdee7b465e29ec2ec80bf36c107c3d5a0dccf",
            "sha256": "44b2b4eb4bbb28195ed8f97c0bfcb6f6faf0cfca7c4445888a34e2b3b644d6f6"
        },
        "elapsed_seconds": 0.6055005900000197,
        "axiom_commands": [
            "step45",
            "step46",
            "step47",
            "caps_phase45_ten_nine_impossible"
        ]
    }
}
PRIOR_OFFICIAL_RESULT = {
    "git_blob": "c1da7ab9b9200792967bbfed11c1c9ab3f9ad9fa",
    "bytes": 156512,
    "sha256": "852f9dd8ef0e905e99338e767e8d9f4a5c15a5fb3b5e9154ffae54c9a9a31f85"
}
PRIOR_OFFICIAL_AUTHENTICATION = {
    "git_blob": "a23243e4d0bb27d0c22995e726e0e0df91aae82d",
    "bytes": 6451,
    "sha256": "44f66f2157c6b429ed16f667ac883f0286a15a5c6d096d22dea20a03f64cfadc"
}
REUSED_OFFICIAL_TRANSPORTS = {
    "P196.W20ScalarT240.Terminal20TwelveFiveOneForced": {
        "kind": "raw",
        "pin": {
            "bytes": 43360,
            "git_blob": "f94d0dc320dad37664b7502f6918ff83559b6ba8",
            "sha256": "d6919354c085611f77383482f480dc7dfbf3ea25327b321287189e07e3f7d7f0"
        },
        "retained_commit": "a72ef951376adce3ac8b90fc1cb84d4c59e8b224",
        "retained_path": "research/checkpoints/494839-cp114-six-source-verification/failure/51898050315/raw/p196-cp114-six-source-evidence/subjects/P196.W20ScalarT240.Terminal20TwelveFiveOneForced/ORIGINAL.olean.bin",
        "custody_manifest": {
            "git_blob": "ea5a83fe54a863e6f7836b1a09c448cc9105e665",
            "bytes": 27938,
            "sha256": "2d2f5acfe9a1a13dcb7c8120f2e8cb12e99cff20710f9a923e8c97b657d68851"
        },
        "authentication": {
            "git_blob": "a23243e4d0bb27d0c22995e726e0e0df91aae82d",
            "bytes": 6451,
            "sha256": "44f66f2157c6b429ed16f667ac883f0286a15a5c6d096d22dea20a03f64cfadc"
        }
    },
    "P196.W20ScalarT240.Terminal45TenNineCut": {
        "kind": "raw",
        "pin": {
            "bytes": 89552,
            "git_blob": "5d9fdee7b465e29ec2ec80bf36c107c3d5a0dccf",
            "sha256": "44b2b4eb4bbb28195ed8f97c0bfcb6f6faf0cfca7c4445888a34e2b3b644d6f6"
        },
        "retained_commit": "a72ef951376adce3ac8b90fc1cb84d4c59e8b224",
        "retained_path": "research/checkpoints/494839-cp114-six-source-verification/failure/51898050315/raw/p196-cp114-six-source-evidence/subjects/P196.W20ScalarT240.Terminal45TenNineCut/ORIGINAL.olean.bin",
        "custody_manifest": {
            "git_blob": "ea5a83fe54a863e6f7836b1a09c448cc9105e665",
            "bytes": 27938,
            "sha256": "2d2f5acfe9a1a13dcb7c8120f2e8cb12e99cff20710f9a923e8c97b657d68851"
        },
        "authentication": {
            "git_blob": "a23243e4d0bb27d0c22995e726e0e0df91aae82d",
            "bytes": 6451,
            "sha256": "44f66f2157c6b429ed16f667ac883f0286a15a5c6d096d22dea20a03f64cfadc"
        }
    }
}

CURRENT_REUSED_OFFICIAL_OBJECTS = {
    "P196.W20ScalarT240.Terminal20TwelveWidthTwelve": {
        "source": {
            "bytes": 3657,
            "git_blob": "cd119746b8cfe1443c6c44d95421bfbf181d6e03",
            "sha256": "46d40a23f31893d9d0acc6d9322b83e0a502974b803e063837bf01d14bd9506d"
        },
        "object": {
            "bytes": 103200,
            "git_blob": "0b843abb0b1878f58752bac9f6c5f6402822a59a",
            "sha256": "1b2e6623b567c57dc3c8b4e48c442a0abf400df5883d3d20badffd95ddc996d7"
        },
        "elapsed_seconds": 1.3082920350000222,
        "axiom_commands": [
            "caps_phase20_tail_nine_not_width_eleven",
            "caps_phase20_low_twelve_five_width_twelve",
            "caps_phase20_low_twelve_width_twelve"
        ]
    },
    "P196.W20ScalarT240.Terminal45TwelveFourteenCut": {
        "source": {
            "bytes": 5241,
            "git_blob": "f9bcc1ebc3e3f8886c3ce4bf9790a95fdb972551",
            "sha256": "eec1159348aa37a6f4e6345d8d395237622e85dbd4009b298025c4b52c90bc04"
        },
        "object": {
            "bytes": 131104,
            "git_blob": "015cde5ec78165dbce78cf453793bc29daa3dd1c",
            "sha256": "1b901c7218d33db70d7bd30dd265ba55318133f892b124c1162bbac485f0b904"
        },
        "elapsed_seconds": 1.2086735139999973,
        "axiom_commands": [
            "step45",
            "step46",
            "step47",
            "step48",
            "caps_phase45_twelve_fourteen_at49",
            "caps_phase45_twelve_fourteen_third53_ne_six"
        ]
    }
}
CURRENT_REUSED_OFFICIAL_TRANSPORTS = {
    "P196.W20ScalarT240.Terminal20TwelveWidthTwelve": {
        "kind": "raw",
        "pin": {
            "bytes": 103200,
            "git_blob": "0b843abb0b1878f58752bac9f6c5f6402822a59a",
            "sha256": "1b2e6623b567c57dc3c8b4e48c442a0abf400df5883d3d20badffd95ddc996d7"
        },
        "retained_commit": "b3d327e42af68c6d64936a71d58790780e730047",
        "retained_path": "research/checkpoints/494839-cp114-six-source-verification/failure/51901969723/raw/p196-cp114-six-source-evidence/subjects/P196.W20ScalarT240.Terminal20TwelveWidthTwelve/ORIGINAL.olean.bin",
        "custody_manifest": {
            "git_blob": "371f3af7a7a59b9b3d1cfe914a22ce603fa34746",
            "bytes": 10703,
            "sha256": "92a5371f114ccd56f1b04408bb7843f9f32547e23b5698b19d7d588ebb701c68"
        },
        "authentication": {
            "git_blob": "0f931f3426614bd38fc8f25c932d0a7453b54dee",
            "bytes": 16523,
            "sha256": "13f389532af4bb6fd43159a3c8e6f7619b424b4e844c088791ce988c6e3d1be4"
        }
    },
    "P196.W20ScalarT240.Terminal45TwelveFourteenCut": {
        "kind": "raw",
        "pin": {
            "bytes": 131104,
            "git_blob": "015cde5ec78165dbce78cf453793bc29daa3dd1c",
            "sha256": "1b901c7218d33db70d7bd30dd265ba55318133f892b124c1162bbac485f0b904"
        },
        "retained_commit": "b3d327e42af68c6d64936a71d58790780e730047",
        "retained_path": "research/checkpoints/494839-cp114-six-source-verification/failure/51901969723/raw/p196-cp114-six-source-evidence/subjects/P196.W20ScalarT240.Terminal45TwelveFourteenCut/ORIGINAL.olean.bin",
        "custody_manifest": {
            "git_blob": "371f3af7a7a59b9b3d1cfe914a22ce603fa34746",
            "bytes": 10703,
            "sha256": "92a5371f114ccd56f1b04408bb7843f9f32547e23b5698b19d7d588ebb701c68"
        },
        "authentication": {
            "git_blob": "0f931f3426614bd38fc8f25c932d0a7453b54dee",
            "bytes": 16523,
            "sha256": "13f389532af4bb6fd43159a3c8e6f7619b424b4e844c088791ce988c6e3d1be4"
        }
    }
}
CURRENT_OFFICIAL_RESULT = {
    "git_blob": "6a0164b36a723fb7d39dadbf9b9dafd07b4525ce",
    "bytes": 160710,
    "sha256": "098e12d6e270903bd896b84971b17dd5faacb5f34d8c9a1b9afc5fc17f252758"
}
CURRENT_OFFICIAL_AUTHENTICATION = {
    "git_blob": "0f931f3426614bd38fc8f25c932d0a7453b54dee",
    "bytes": 16523,
    "sha256": "13f389532af4bb6fd43159a3c8e6f7619b424b4e844c088791ce988c6e3d1be4"
}
ALL_REUSED_OFFICIAL_OBJECTS = {**REUSED_OFFICIAL_OBJECTS, **CURRENT_REUSED_OFFICIAL_OBJECTS}
ALL_REUSED_OFFICIAL_TRANSPORTS = {**REUSED_OFFICIAL_TRANSPORTS, **CURRENT_REUSED_OFFICIAL_TRANSPORTS}

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE_RE = re.compile(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+")
ACTIVE = set()
HTTP_CALLS = []
START = time.monotonic()

LATE_MODULE = "P196.W20ScalarT240.LatePrefixTransport"
LATE_METADATA_BINDINGS = json.loads(r'''{
  "LATE_RESULT.json": {
    "git_blob": "299a79299e199c68e1a755a58258d339787b0f19",
    "bytes": 54983,
    "sha256": "ce9b1585b225764abebc62414ebeb56fbabf979042966758d5b2eb95fce148e7"
  },
  "LATE_AUTHENTICATION.json": {
    "git_blob": "573e9ac56be6e05fa8a466da1348c73b15155e7f",
    "bytes": 14442,
    "sha256": "8596e05c589e7eb2dfccf52a0d729b1b8011a5c90b2ecb892100e29360635611"
  },
  "LATE_OBJECT_LOCATORS.json": {
    "git_blob": "1d7f7e595f46d30f9561285f6b0c6e5039e5acfd",
    "bytes": 4199,
    "sha256": "240674348f632a66648d051984c74dace330b14b43b2076a21a14a2365d2171a"
  },
  "LATE_RETENTION.json": {
    "git_blob": "ca4684393780980d93ffe2156cbc054962bb252c",
    "bytes": 1082,
    "sha256": "8efb8d4039b2681c68aa6bb42e7b9e42df2ffd2829790d7b857f887a4ca0b604"
  },
  "LATE_CUSTODY_HANDOFF.json": {
    "git_blob": "2026dee3ddf9502e00889706f3ce21d0daa8b0bf",
    "bytes": 2849,
    "sha256": "b233e2f5aec9daa2822148e966c6a2d65d95a289651918a907aa3a37fecec3e8"
  },
  "LATE_SOURCE_RESTORATION.json": {
    "git_blob": "9c18cb8186f53ac9eff3c402e5138408fcf3ca94",
    "bytes": 192693,
    "sha256": "d11bcfb24f8d4159bff68611410b511493bd7026c6dbbbdbfcac74622126f1d0"
  },
  "LATE_ROOT_REVIEW.json": {
    "git_blob": "5825d5aeca97a8f1b6de2e1717cee48afe0f82b3",
    "bytes": 2266,
    "sha256": "cda1da494ffffd004ad80cfd506ffd39ac02f21da88baf26d00161428dbdf5bf"
  },
  "LATE_PUBLICATION.json": {
    "git_blob": "d319c9f1fe4d431b005b317953e12c8994ac5b76",
    "bytes": 1918,
    "sha256": "c8a6265fecf205ca513a0b241b712f0091b8a8811fe9954ffe9fe1db3092fff5"
  }
}''')
LATE_ORIGINAL_ROW = json.loads(r'''{
  "module": "P196.W20ScalarT240.LatePrefixTransport",
  "source": {
    "bytes": 4374,
    "git_blob": "38c226ac2c25589206660c9cc8fd6ff851f64afc",
    "sha256": "dd36e4b6b28f98efd501ec3bb6993d5f5a6b60b52f08a2feb2c32b2198229513"
  },
  "object": {
    "bytes": 550992,
    "git_blob": "4a59f8f2ed50ffe5df82e585dc85e70cd0a3623b",
    "sha256": "50546e2566de4440001149ded6f0906e278d1c9acd745c9e37882f8482e4462a"
  },
  "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
  "transport": {
    "kind": "gzip",
    "pin": {
      "git_blob": "f1ff961ea8270ed85121475fb41e6a15dea9fda0",
      "bytes": 183456,
      "sha256": "da4e6b73ad274ffb926d1292bc9c7a8c5572d3f15830a5008d46aa442a09fbfb"
    },
    "retained_commit": "6787e27de0832c0ba3cc57e582d625508d43e40c",
    "retained_path": "research/checkpoints/494839-late-prefix-transport-evidence-52103274600/objects/P196/W20ScalarT240/LatePrefixTransport.olean.gz"
  },
  "original_execution": {
    "address_space_limit_bytes": 6442450944,
    "command": [
      "/home/runner/work/_temp/p196-late-prefix-transport-source-work/toolchain/lean-4.19.0-linux/bin/lean",
      "-j1",
      "-o",
      "/home/runner/work/_temp/p196-late-prefix-transport-source-work/new-lib/P196/W20ScalarT240/LatePrefixTransport.olean",
      "P196/W20ScalarT240/LatePrefixTransport.lean"
    ],
    "elapsed_seconds": 1.207038377999993,
    "peak_rss_kib": 460876,
    "returncode": 0,
    "stderr": {
      "bytes": 0,
      "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
      "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    },
    "stdout": {
      "bytes": 361,
      "git_blob": "423940f280ec69f0ba46ebbb9e6c6376ae3692a6",
      "sha256": "6a9697f59b0e6d90833689901de0eb867995dc55bca3626c55c601e1638a7c0e"
    },
    "system_seconds": 0.060030999999999994,
    "termination": null,
    "user_seconds": 1.145605,
    "wall_limit_seconds": 1200
  },
  "printed_axioms": [
    {
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_partial_edge"
    },
    {
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_guarded_forward_mem"
    },
    {
      "axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_head_guard"
    }
  ],
  "original_run": {
    "run_id": 52103274600,
    "job_id": 161108968629,
    "run_attempt": 1,
    "head_sha": "947407d754862e11c1691747373ed4d419424300",
    "branch": "ci/494839-late-prefix-transport-source-verification",
    "workflow_id": 470250094
  },
  "source_result": {
    "git_blob": "299a79299e199c68e1a755a58258d339787b0f19",
    "bytes": 54983,
    "sha256": "ce9b1585b225764abebc62414ebeb56fbabf979042966758d5b2eb95fce148e7"
  },
  "source_authentication": {
    "git_blob": "573e9ac56be6e05fa8a466da1348c73b15155e7f",
    "bytes": 14442,
    "sha256": "8596e05c589e7eb2dfccf52a0d729b1b8011a5c90b2ecb892100e29360635611"
  }
}''')
LATE_ORIGINAL_VERIFICATION = json.loads(r'''{
  "schema": "p196-live118-reused-late-prefix-original-v1",
  "module": "P196.W20ScalarT240.LatePrefixTransport",
  "original_run": {
    "run_id": 52103274600,
    "job_id": 161108968629,
    "run_attempt": 1,
    "head_sha": "947407d754862e11c1691747373ed4d419424300",
    "branch": "ci/494839-late-prefix-transport-source-verification",
    "workflow_id": 470250094
  },
  "result": {
    "git_blob": "299a79299e199c68e1a755a58258d339787b0f19",
    "bytes": 54983,
    "sha256": "ce9b1585b225764abebc62414ebeb56fbabf979042966758d5b2eb95fce148e7"
  },
  "authentication": {
    "git_blob": "573e9ac56be6e05fa8a466da1348c73b15155e7f",
    "bytes": 14442,
    "sha256": "8596e05c589e7eb2dfccf52a0d729b1b8011a5c90b2ecb892100e29360635611"
  },
  "locators": {
    "git_blob": "1d7f7e595f46d30f9561285f6b0c6e5039e5acfd",
    "bytes": 4199,
    "sha256": "240674348f632a66648d051984c74dace330b14b43b2076a21a14a2365d2171a"
  },
  "retention": {
    "git_blob": "ca4684393780980d93ffe2156cbc054962bb252c",
    "bytes": 1082,
    "sha256": "8efb8d4039b2681c68aa6bb42e7b9e42df2ffd2829790d7b857f887a4ca0b604"
  },
  "source_restoration": {
    "git_blob": "9c18cb8186f53ac9eff3c402e5138408fcf3ca94",
    "bytes": 192693,
    "sha256": "d11bcfb24f8d4159bff68611410b511493bd7026c6dbbbdbfcac74622126f1d0"
  },
  "custody": {
    "commit": "6787e27de0832c0ba3cc57e582d625508d43e40c",
    "tree": "7923a0ce3990948b9cf24f84a2fb04bf2d394084",
    "sole_parent": "947407d754862e11c1691747373ed4d419424300",
    "prefix": "research/checkpoints/494839-late-prefix-transport-evidence-52103274600",
    "reference": "research/494839-late-prefix-transport-evidence-52103274600",
    "handoff": {
      "git_blob": "2026dee3ddf9502e00889706f3ce21d0daa8b0bf",
      "bytes": 2849,
      "sha256": "b233e2f5aec9daa2822148e966c6a2d65d95a289651918a907aa3a37fecec3e8"
    },
    "root_review": {
      "git_blob": "5825d5aeca97a8f1b6de2e1717cee48afe0f82b3",
      "bytes": 2266,
      "sha256": "cda1da494ffffd004ad80cfd506ffd39ac02f21da88baf26d00161428dbdf5bf"
    },
    "publication": {
      "git_blob": "d319c9f1fe4d431b005b317953e12c8994ac5b76",
      "bytes": 1918,
      "sha256": "c8a6265fecf205ca513a0b241b712f0091b8a8811fe9954ffe9fe1db3092fff5"
    }
  },
  "original_subject": {
    "axioms": [
      {
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_partial_edge"
      },
      {
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_guarded_forward_mem"
      },
      {
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_head_guard"
      }
    ],
    "execution": {
      "address_space_limit_bytes": 6442450944,
      "command": [
        "/home/runner/work/_temp/p196-late-prefix-transport-source-work/toolchain/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/p196-late-prefix-transport-source-work/new-lib/P196/W20ScalarT240/LatePrefixTransport.olean",
        "P196/W20ScalarT240/LatePrefixTransport.lean"
      ],
      "elapsed_seconds": 1.207038377999993,
      "peak_rss_kib": 460876,
      "returncode": 0,
      "stderr": {
        "bytes": 0,
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "stdout": {
        "bytes": 361,
        "git_blob": "423940f280ec69f0ba46ebbb9e6c6376ae3692a6",
        "sha256": "6a9697f59b0e6d90833689901de0eb867995dc55bca3626c55c601e1638a7c0e"
      },
      "system_seconds": 0.060030999999999994,
      "termination": null,
      "user_seconds": 1.145605,
      "wall_limit_seconds": 1200
    },
    "module": "P196.W20ScalarT240.LatePrefixTransport",
    "object": {
      "bytes": 550992,
      "git_blob": "4a59f8f2ed50ffe5df82e585dc85e70cd0a3623b",
      "sha256": "50546e2566de4440001149ded6f0906e278d1c9acd745c9e37882f8482e4462a"
    },
    "prior_status": "NOT_INVOKED",
    "retained_log_copies": [
      {
        "kind": "stdout",
        "log_emitted": true,
        "module": "P196.W20ScalarT240.LatePrefixTransport",
        "part_byte_limit": 262144,
        "part_pins": [
          {
            "bytes": 361,
            "git_blob": "423940f280ec69f0ba46ebbb9e6c6376ae3692a6",
            "index": 0,
            "sha256": "6a9697f59b0e6d90833689901de0eb867995dc55bca3626c55c601e1638a7c0e"
          }
        ],
        "parts": 1,
        "schema": "p196-late-prefix-transport-retained-text-parts-v1",
        "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
        "whole": {
          "bytes": 361,
          "git_blob": "423940f280ec69f0ba46ebbb9e6c6376ae3692a6",
          "sha256": "6a9697f59b0e6d90833689901de0eb867995dc55bca3626c55c601e1638a7c0e"
        }
      },
      {
        "kind": "stderr",
        "log_emitted": true,
        "module": "P196.W20ScalarT240.LatePrefixTransport",
        "part_byte_limit": 262144,
        "part_pins": [
          {
            "bytes": 0,
            "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
            "index": 0,
            "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
          }
        ],
        "parts": 1,
        "schema": "p196-late-prefix-transport-retained-text-parts-v1",
        "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
        "whole": {
          "bytes": 0,
          "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
          "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        }
      },
      {
        "kind": "original_object_envelope",
        "log_emitted": true,
        "module": "P196.W20ScalarT240.LatePrefixTransport",
        "part_byte_limit": 262144,
        "part_pins": [
          {
            "bytes": 246383,
            "git_blob": "cae7670b6ea1d3563ff05f7fce790eb82076e481",
            "index": 0,
            "sha256": "d1a5b05ddd3a1979685cebe5cb93aa7d286958f5588311f9752d6cddc80df8d6"
          }
        ],
        "parts": 1,
        "schema": "p196-late-prefix-transport-retained-text-parts-v1",
        "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
        "whole": {
          "bytes": 246383,
          "git_blob": "cae7670b6ea1d3563ff05f7fce790eb82076e481",
          "sha256": "d1a5b05ddd3a1979685cebe5cb93aa7d286958f5588311f9752d6cddc80df8d6"
        }
      }
    ],
    "retained_original_object": {
      "bytes": 550992,
      "git_blob": "4a59f8f2ed50ffe5df82e585dc85e70cd0a3623b",
      "sha256": "50546e2566de4440001149ded6f0906e278d1c9acd745c9e37882f8482e4462a"
    },
    "source": {
      "bytes": 4374,
      "git_blob": "38c226ac2c25589206660c9cc8fd6ff851f64afc",
      "sha256": "dd36e4b6b28f98efd501ec3bb6993d5f5a6b60b52f08a2feb2c32b2198229513"
    },
    "source_changed": false,
    "source_git_blob": "38c226ac2c25589206660c9cc8fd6ff851f64afc",
    "status": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"
  },
  "toolchain": {
    "asset_id": 250981932,
    "authentication": "official GitHub immutable asset ID and HTTPS release transport",
    "bytes": 343842845,
    "decompression": {
      "address_space_limit_bytes": 2147483648,
      "command": [
        "zstd",
        "-d",
        "--no-progress",
        "-o",
        "/home/runner/work/_temp/p196-late-prefix-transport-source-work/official-lean.tar",
        "/home/runner/work/_temp/p196-late-prefix-transport-source-work/official-lean-4.19.0.tar.zst"
      ],
      "elapsed_seconds": 2.1095785120000414,
      "peak_rss_kib": 37812,
      "returncode": 0,
      "stderr": {
        "bytes": 111,
        "git_blob": "864144f760cf425ad9802511862f54cf052b4dcc",
        "sha256": "f8a8b61c63cd14e1de2fdaa6f05b16ede57edf459f55b7c6141776b3bb0dc3ab"
      },
      "stdout": {
        "bytes": 0,
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "system_seconds": 0.784631,
      "termination": null,
      "user_seconds": 2.10461,
      "wall_limit_seconds": 300
    },
    "executable": {
      "bytes": 8880,
      "git_blob": "1d71eb1937c09bbb698499dfa83dc5cdd5900c7d",
      "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
    },
    "historical_research_dependencies_reauthenticated_as_compiled": false,
    "observed_archive_sha256": "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
    "unpacked_bytes": 1672908404,
    "unpacked_members": 5066,
    "upstream_asset_digest": null,
    "url": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
    "version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n",
    "version_process": {
      "address_space_limit_bytes": 2147483648,
      "command": [
        "/home/runner/work/_temp/p196-late-prefix-transport-source-work/toolchain/lean-4.19.0-linux/bin/lean",
        "--version"
      ],
      "elapsed_seconds": 0.05403144600006726,
      "peak_rss_kib": 66296,
      "returncode": 0,
      "stderr": {
        "bytes": 0,
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "stdout": {
        "bytes": 78,
        "git_blob": "507e58dc270fb40a999f3a0a9f2245cc58f7fa19",
        "sha256": "5362a246ce2545424db10a77de8fd4694f4cf8b0170dfd43fa727acf7f7f259b"
      },
      "system_seconds": 0.009072,
      "termination": null,
      "user_seconds": 0.026209999999999997,
      "wall_limit_seconds": 30
    }
  },
  "inherited_forward_qualification": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
  "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_REUSE",
  "canonical_acceptance": false,
  "ledger_adoption": false,
  "old_proof_replays": 0
}''')

RECENT_ORIGINALS_API = json.loads(r'''{
  "git_blob": "1ac48992ba0ad66be8f8cadcd8fe001f239e56c0",
  "bytes": 137494,
  "sha256": "cf81f49fa4456e69c2cc8a7a110c54c73d9836393ec91639450b4ee8eae192a7"
}''')

RECENT_METADATA_BINDINGS = json.loads(r'''{
  "RECENT_FOREST7_RESULT.json": {
    "git_blob": "befc0a8b9536494fdbdb33f8e8788c26db084801",
    "bytes": 89857,
    "sha256": "580f3067e616822b2dc81b0eeb27139dea18712bac9155351872579e846a421a"
  },
  "RECENT_FOREST7_AUTH.json": {
    "git_blob": "8165caa57d383d562bbc95e48826460b963d56ca",
    "bytes": 72019,
    "sha256": "c7c3fdb6ba3888147cb5599e73558a586e904509ea97b4fe8773b1b5d4569131"
  },
  "RECENT_FOREST7_OBJECTS.json": {
    "git_blob": "fbf794280247991bcba24a9cb227aa0508f56c52",
    "bytes": 37435,
    "sha256": "ad703c00b5c1f930c148b3a7f2ae2b8546f8c5ab70bb4f4c25ca855d0810475f"
  },
  "RECENT_FOREST7_PUBLICATION.json": {
    "git_blob": "8b776c17a48331c49172912694baa7164c373205",
    "bytes": 4684,
    "sha256": "df236e07f8cdda879197d513214f6b34164726b496b122aac2f37dd81ff60a29"
  },
  "RECENT_LOCAL2_RESULT.json": {
    "git_blob": "4d3ac46318b8999b1fa029c740f25e9449869a08",
    "bytes": 67474,
    "sha256": "2bce47b13bfe17fa37a7315f11ea952ef25213fda356ccc014cf6426681e4dc4"
  },
  "RECENT_LOCAL2_AUTH.json": {
    "git_blob": "d6ac4df39016fef45f51f69df4410795d7a43b8a",
    "bytes": 40968,
    "sha256": "d5dd9a855484fb94be61904615e8b309083a37c85f6fcf8bb9fe21a2bca2e73b"
  },
  "RECENT_LOCAL2_OBJECTS.json": {
    "git_blob": "4a6603d379fbe294a94f8484d922657eff30009e",
    "bytes": 7524,
    "sha256": "93edb58fc4c76bdda3e7cc7b50176eeefd4b5744653df5fce8ae91bee6702689"
  },
  "RECENT_LOCAL2_PUBLICATION.json": {
    "git_blob": "3aed00666285124f8bd7045d76db9228133cc1b1",
    "bytes": 1829,
    "sha256": "95ebc9b92991f85582123c582c70a7e415fa23abc7816e7f74fb989ebb553c87"
  },
  "RECENT_FORWARD_OFFICIAL_RESULT.json": {
    "git_blob": "cfcf6e065e6f2343e1675a8587bd307708be71ff",
    "bytes": 64383,
    "sha256": "c93d748521485dca4243254d1d152beb10802bc3ccadc42b7541be47e1296516"
  },
  "RECENT_FORWARD_OFFICIAL_AUTH.json": {
    "git_blob": "ce5183424a9841feb2218ee2abfb7fcd411dfc4e",
    "bytes": 63802,
    "sha256": "9ba66d3cc376eab40b0c0638cec710972bc0a7039ba55a315f545442bc6b2753"
  },
  "RECENT_FORWARD_OFFICIAL_OBJECTS.json": {
    "git_blob": "e5adcf9fb33a510e41d10d155b42a0938b89154b",
    "bytes": 7787,
    "sha256": "99bf8217b6f7ca16973640a7c6db0376c129480d504b132ef53dce121d6a5ed3"
  },
  "RECENT_FORWARD_OFFICIAL_PUBLICATION.json": {
    "git_blob": "6a8b7c8d2fe44c9b8a909ebe4332fa1710c28474",
    "bytes": 2543,
    "sha256": "a52b2efa9191faa7e33f7e4ab982fd37f130ca8a371cde622fbd32cefc88b3bf"
  },
  "RECENT_LOCAL2_CUSTODY_HANDOFF.json": {
    "git_blob": "be47f9f5703a6fbc71f122fee1674cdb39c5380b",
    "bytes": 3087,
    "sha256": "41ab6daaacca0a389b087430004907ddeaed5714686a46459c7c989a991f1243"
  },
  "RECENT_LOCAL2_ROOT_REVIEW.json": {
    "git_blob": "07a5fff9b1b6dba81d373e1c6588768bc1e1a6f3",
    "bytes": 2304,
    "sha256": "fb000090bfd889c150669624d87abda909fb6829a36e133da9fa40901b46ae3c"
  },
  "RECENT_FORWARD_OFFICIAL_CUSTODY_HANDOFF.json": {
    "git_blob": "5e2255b5bf87dee72b1bfa58bf6a177f6fc916f6",
    "bytes": 4699,
    "sha256": "a8dcc10b579eb53562c71a0bcd06cab5dcfe6cad8b03845d53132035d535b34b"
  }
}''')

SELECTED_RECENT_MODULES = json.loads(r'''[
  "P196.W20ScalarT240.PrefixTreeUnion",
  "P196.W20ScalarT240.PrefixTreeForest",
  "P196.W20ScalarT240.Terminal22Selected16Live118ObstructionFinite",
  "P196.W20ScalarT240.Terminal22Selected16Live118ObstructionActual",
  "P196.W20ScalarT240.ActualPrefixForward"
]''')

FORWARD_PROVENANCE_BINDING = json.loads(r'''{
  "git_blob": "1a87baaac283364646a629deaed459fb4295e204",
  "bytes": 13385,
  "sha256": "b80d31f39c75a162e52da8c6a019868d0733d3c3c69c4eee61c849841494439f"
}''')

FORWARD_PROVENANCE_REVIEW = json.loads(r'''{
  "git_blob": "a12132bbb895a7e598dae9b4b96c4f5f6b582905",
  "bytes": 2996,
  "sha256": "96d250927d580cd3b75dc6c1875592587c723e493e82807b6c951a4edbe313a6"
}''')

HISTORICAL_FORWARD_ROW = json.loads(r'''{
  "module": "P196.W20ScalarT240.ActualPrefixForward",
  "source": {
    "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
    "bytes": 3329,
    "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
  },
  "object": {
    "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
    "bytes": 106968,
    "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
  },
  "qualification": "ORIGINAL_QUALIFIED_PASS",
  "transport": {
    "kind": "envelope",
    "pin": {
      "git_blob": "0e3fbb37172c0a950adf2278b422a8241304160a",
      "bytes": 143790,
      "sha256": "2a562cfb116751c34d071424cfdf14e5d23dfa4f749c952607a89d2efa7d816d"
    },
    "envelope": {
      "schema": "p196-qualified-new-forward-object-original-bytes-v1",
      "encoding": "base64",
      "content_field": "content",
      "original_field": "object"
    }
  }
}''')

EXPECTED_ORIGINAL_ROWS = json.loads(r'''[
  {
    "module": "P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards",
    "source": {
      "git_blob": "54a0d2fcde031876937696a7524349d4eb8a1d3b",
      "bytes": 7806,
      "sha256": "6e13a86ac2b3a0b0a0f1d5b927370d0953a94509bc03cfd7ed50ca3316d39791"
    },
    "object": {
      "bytes": 605736,
      "git_blob": "de966bd63210846b98591fffbb167b232592bb81",
      "sha256": "061183139ff0d6aaa95b342ba13b10eab879c8b23dbb14ff3ebe9ff6bea9b390"
    },
    "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
    "original_execution": {
      "address_space_limit_bytes": 6442450944,
      "command": [
        "/home/runner/work/_temp/p196-phase53-actual-guards-four-source-work/toolchain/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/p196-phase53-actual-guards-four-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Phase53ActualCarryGuards.olean",
        "P196/W20ScalarT240/Terminal22Selected16Phase53ActualCarryGuards.lean"
      ],
      "elapsed_seconds": 1.257501872000006,
      "peak_rss_kib": 454756,
      "returncode": 0,
      "stderr": {
        "bytes": 0,
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "stdout": {
        "bytes": 1099,
        "git_blob": "749e24f9575a823c0e7ad15c196e33e70dcb05a4",
        "sha256": "5e9181d0437188a00daaa42fca86ff31e0a91f2693d9aac1632691c4253558da"
      },
      "system_seconds": 0.034989,
      "termination": null,
      "user_seconds": 1.213643,
      "wall_limit_seconds": 1200
    },
    "printed_axioms": [
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_depth3Of5_eq",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_history_at_base",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.history_guards",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_sourceInlet53B",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_history55B",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_history56B",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.nine_nine_inlet",
        "axioms": [
          "propext",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_nine_nine_inlet",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      }
    ],
    "original_run": {
      "run_id": 52154390542,
      "job_id": 161272573664,
      "attempt": 1,
      "head": "f65e0d94057e94b089855a640183e38745634f94"
    },
    "source_result": {
      "git_blob": "6ed2d09046a5b705150069a7cd6df2d1ae568864",
      "bytes": 70367,
      "sha256": "dcca9b5a64f77820bca72b053672e7c5a7c917a356ae9427b4e80d8939f70495"
    },
    "source_authentication": {
      "git_blob": "5ae0fcfd4c1b06d7ee4efd3c8837b73b51415ba3",
      "bytes": 85265,
      "sha256": "0541598644218f574800d219eedb66d6373a794557ec470a11c7910b4f109615"
    },
    "object_locators": {
      "git_blob": "96c4422d53c09e04e89572792cd9f6eaf6232f90",
      "bytes": 16271,
      "sha256": "f040a2f8937ffa20b511053a7df3fb0d72b29695722411f1a20330edc9900afb"
    },
    "original_envelope": {
      "git_blob": "a76bab9aa97b2ea56461cbe7fa91c5c8dd03f8ab",
      "bytes": 270345,
      "sha256": "f1aae59f234cb9ad4fe650a46dd5ccdc49fee039d6d10da9c6e857627fb80452"
    },
    "transport": {
      "kind": "gzip",
      "pin": {
        "git_blob": "6bf28ad7496dbfc33f3054518aa788ae716a274f",
        "bytes": 201371,
        "sha256": "20a43f70be46f0b4266d1602740cf7c2ed744c08df1222d9a17447afe58be0a8"
      },
      "retained_path": "research/checkpoints/494839-phase53-actual-guards-four-source-verification/originals/52154390542/subjects/P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards/ORIGINAL.olean.gz",
      "retained_commit": "4291bf33fc4ea0a08b1c3cb86ca434f690105555",
      "custody_status": "COMPLETE_COMMITTED_COMPRESSED_READBACK_PUBLICATION_PENDING",
      "bounded_decode_and_raw_identity_check_required_before_installation": true,
      "expected_raw_object": {
        "bytes": 605736,
        "git_blob": "de966bd63210846b98591fffbb167b232592bb81",
        "sha256": "061183139ff0d6aaa95b342ba13b10eab879c8b23dbb14ff3ebe9ff6bea9b390"
      }
    },
    "custody_handoff": {
      "git_blob": "f382e3989d4a6dd8a69a35a9034bdc5dc7e100fb",
      "bytes": 7136,
      "sha256": "1156ce8f08489a3e0e93660569dc20917b8633c927f1b65b0612f5e1fdb56c11"
    },
    "committed_readback": {
      "git_blob": "c914a74022f9564799feb9da7a93e3fa0783181d",
      "bytes": 40333,
      "sha256": "23665bee9ea486688225a7c30949ddd98a8184d1bc992f785476e2b2bc1c1dcb"
    },
    "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL",
    "raw_identity_verified": false,
    "installed": false,
    "canonical_acceptance": false,
    "ledger_adoption": false
  },
  {
    "module": "P196.W20ScalarT240.ActualPrefixForward",
    "source": {
      "bytes": 3329,
      "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
      "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
    },
    "object": {
      "bytes": 106968,
      "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
      "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
    },
    "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
    "transport": {
      "kind": "gzip",
      "pin": {
        "git_blob": "71f47a835ed6d1d56b0e7b5afe0e34208776e577",
        "bytes": 35169,
        "sha256": "edb372d2e55701eac14cd98dbbc4ab46f776bf6a81069d71e5dfe326d3e31e70"
      },
      "retained_commit": "019b571c08ced74ccfb68226c1c7609d0ec007f7",
      "retained_path": "research/checkpoints/494839-actual-prefix-forward-official-evidence-52121440808/objects/P196/W20ScalarT240/ActualPrefixForward.olean.gz"
    },
    "original_execution": {
      "address_space_limit_bytes": 6442450944,
      "command": [
        "/home/runner/work/_temp/p196-actual-prefix-forward-official-source-work/toolchain/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/p196-actual-prefix-forward-official-source-work/new-lib/P196/W20ScalarT240/ActualPrefixForward.olean",
        "P196/W20ScalarT240/ActualPrefixForward.lean"
      ],
      "elapsed_seconds": 0.4555065830000018,
      "peak_rss_kib": 440376,
      "returncode": 0,
      "stderr": {
        "bytes": 0,
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "stdout": {
        "bytes": 313,
        "git_blob": "5d9bb3538fab7a9000771b26163ddbfc9ffea8cc",
        "sha256": "7753def24111dc65341af5f0c12a5296290076a845d951dbf30d84c37ec913e1"
      },
      "system_seconds": 0.061128999999999996,
      "termination": null,
      "user_seconds": 0.354749,
      "wall_limit_seconds": 1200
    },
    "printed_axioms": [
      {
        "declaration": "W20ScalarT240.ActualPrefixForward.partial_edge_forward",
        "axioms": [
          "propext"
        ]
      },
      {
        "declaration": "W20ScalarT240.ActualPrefixForward.caps_forward_prefix",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.ActualPrefixForward.caps_forward_mem",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      }
    ],
    "original_run": {
      "run_id": 52121440808,
      "job_id": 161167014237,
      "run_attempt": 1,
      "head_sha": "7ed97f6b38a2575b8ae167c0fed316e3dc08b4e4",
      "head_branch": "ci/494839-actual-prefix-forward-official-verification",
      "workflow_id": 470397949,
      "created_at": "2026-12-27T14:16:59Z",
      "run_started_at": "2026-12-27T14:16:59Z"
    },
    "source_result": {
      "git_blob": "cfcf6e065e6f2343e1675a8587bd307708be71ff",
      "bytes": 64383,
      "sha256": "c93d748521485dca4243254d1d152beb10802bc3ccadc42b7541be47e1296516"
    },
    "source_authentication": {
      "git_blob": "ce5183424a9841feb2218ee2abfb7fcd411dfc4e",
      "bytes": 63802,
      "sha256": "9ba66d3cc376eab40b0c0638cec710972bc0a7039ba55a315f545442bc6b2753"
    },
    "original_custody": {
      "git_blob": "5e2255b5bf87dee72b1bfa58bf6a177f6fc916f6",
      "bytes": 4699,
      "sha256": "a8dcc10b579eb53562c71a0bcd06cab5dcfe6cad8b03845d53132035d535b34b"
    },
    "historical_object_match": {
      "automatic_downstream_adoption": false,
      "canonical_acceptance": false,
      "downstream_recompiles": 0,
      "downstream_reuse_decision": "PENDING_ORIGINAL_CUSTODY_AND_ROOT_BINDING",
      "historical_execution": {
        "bytes": 1120,
        "git_blob": "b40943ea3e4cceabbc599ed846231589e710cc37",
        "sha256": "329cd3def2867fd7ad8b8de4c353c854cd28669499c0ebf78b437d70a845cfe6"
      },
      "historical_raw_object": {
        "bytes": 106968,
        "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
        "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
      },
      "ledger_changed": false,
      "module": "P196.W20ScalarT240.ActualPrefixForward",
      "new_official_process": {
        "address_space_limit_bytes": 6442450944,
        "command": [
          "/home/runner/work/_temp/p196-actual-prefix-forward-official-source-work/toolchain/lean-4.19.0-linux/bin/lean",
          "-j1",
          "-o",
          "/home/runner/work/_temp/p196-actual-prefix-forward-official-source-work/new-lib/P196/W20ScalarT240/ActualPrefixForward.olean",
          "P196/W20ScalarT240/ActualPrefixForward.lean"
        ],
        "elapsed_seconds": 0.4555065830000018,
        "peak_rss_kib": 440376,
        "returncode": 0,
        "stderr": {
          "bytes": 0,
          "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
          "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        },
        "stdout": {
          "bytes": 313,
          "git_blob": "5d9bb3538fab7a9000771b26163ddbfc9ffea8cc",
          "sha256": "7753def24111dc65341af5f0c12a5296290076a845d951dbf30d84c37ec913e1"
        },
        "system_seconds": 0.061128999999999996,
        "termination": null,
        "user_seconds": 0.354749,
        "wall_limit_seconds": 1200
      },
      "new_official_raw_object": {
        "bytes": 106968,
        "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
        "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
      },
      "official_producer_authenticated": true,
      "printed_axioms": [
        {
          "axioms": [
            "propext"
          ],
          "declaration": "W20ScalarT240.ActualPrefixForward.partial_edge_forward"
        },
        {
          "axioms": [
            "propext",
            "Classical.choice",
            "Quot.sound"
          ],
          "declaration": "W20ScalarT240.ActualPrefixForward.caps_forward_prefix"
        },
        {
          "axioms": [
            "propext",
            "Classical.choice",
            "Quot.sound"
          ],
          "declaration": "W20ScalarT240.ActualPrefixForward.caps_forward_mem"
        }
      ],
      "producer_gap_resolved_for_identical_bytes": true,
      "schema": "p196-forward-official-original-object-comparison-v1",
      "source": {
        "bytes": 3329,
        "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
        "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
      },
      "status": "MATCH"
    },
    "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL",
    "automatic_downstream_adoption": false,
    "canonical_acceptance": false,
    "ledger_adoption": false
  },
  {
    "module": "P196.W20ScalarT240.LatePrefixTransport",
    "source": {
      "bytes": 4374,
      "git_blob": "38c226ac2c25589206660c9cc8fd6ff851f64afc",
      "sha256": "dd36e4b6b28f98efd501ec3bb6993d5f5a6b60b52f08a2feb2c32b2198229513"
    },
    "object": {
      "bytes": 550992,
      "git_blob": "4a59f8f2ed50ffe5df82e585dc85e70cd0a3623b",
      "sha256": "50546e2566de4440001149ded6f0906e278d1c9acd745c9e37882f8482e4462a"
    },
    "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
    "transport": {
      "kind": "gzip",
      "pin": {
        "git_blob": "f1ff961ea8270ed85121475fb41e6a15dea9fda0",
        "bytes": 183456,
        "sha256": "da4e6b73ad274ffb926d1292bc9c7a8c5572d3f15830a5008d46aa442a09fbfb"
      },
      "retained_commit": "6787e27de0832c0ba3cc57e582d625508d43e40c",
      "retained_path": "research/checkpoints/494839-late-prefix-transport-evidence-52103274600/objects/P196/W20ScalarT240/LatePrefixTransport.olean.gz"
    },
    "original_execution": {
      "address_space_limit_bytes": 6442450944,
      "command": [
        "/home/runner/work/_temp/p196-late-prefix-transport-source-work/toolchain/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/p196-late-prefix-transport-source-work/new-lib/P196/W20ScalarT240/LatePrefixTransport.olean",
        "P196/W20ScalarT240/LatePrefixTransport.lean"
      ],
      "elapsed_seconds": 1.207038377999993,
      "peak_rss_kib": 460876,
      "returncode": 0,
      "stderr": {
        "bytes": 0,
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "stdout": {
        "bytes": 361,
        "git_blob": "423940f280ec69f0ba46ebbb9e6c6376ae3692a6",
        "sha256": "6a9697f59b0e6d90833689901de0eb867995dc55bca3626c55c601e1638a7c0e"
      },
      "system_seconds": 0.060030999999999994,
      "termination": null,
      "user_seconds": 1.145605,
      "wall_limit_seconds": 1200
    },
    "printed_axioms": [
      {
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_partial_edge"
      },
      {
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_guarded_forward_mem"
      },
      {
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_head_guard"
      }
    ],
    "original_run": {
      "run_id": 52103274600,
      "job_id": 161108968629,
      "run_attempt": 1,
      "head_sha": "947407d754862e11c1691747373ed4d419424300",
      "branch": "ci/494839-late-prefix-transport-source-verification",
      "workflow_id": 470250094
    },
    "source_result": {
      "git_blob": "299a79299e199c68e1a755a58258d339787b0f19",
      "bytes": 54983,
      "sha256": "ce9b1585b225764abebc62414ebeb56fbabf979042966758d5b2eb95fce148e7"
    },
    "source_authentication": {
      "git_blob": "573e9ac56be6e05fa8a466da1348c73b15155e7f",
      "bytes": 14442,
      "sha256": "8596e05c589e7eb2dfccf52a0d729b1b8011a5c90b2ecb892100e29360635611"
    }
  },
  {
    "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
    "source": {
      "git_blob": "7d2e535afe77d2cd69b030b6b8372c4aacd11356",
      "bytes": 2328,
      "sha256": "e0854269c4a0f82f20c98d917e699b6f8da18091f25feda1ad8079d12efeb3ed"
    },
    "object": {
      "git_blob": "499c53b50ce0a67c6e167e6e979806d573812ab8",
      "bytes": 54256,
      "sha256": "216a8dfde0f280e49801fef5f6adca5ad48ce1372266bb3c330373032a222f6f"
    },
    "qualification": "QUALIFIED_LOCAL_PASS",
    "transport": {
      "kind": "envelope",
      "pin": {
        "git_blob": "cd86fa166a7b1ac155bec214c8c4a9f4a337e1fb",
        "bytes": 73184,
        "sha256": "32706c4a811193625d2bfec7a3f45b865453ed669bb5f34deeaf75347d6b2796"
      },
      "envelope": {
        "schema": "p196-qualified-original-object-base64-v1",
        "encoding": "base64",
        "content_field": "content",
        "original_field": "object"
      }
    }
  },
  {
    "module": "P196.W20ScalarT240.PrefixTreeMembership",
    "source": {
      "git_blob": "2f83223eb780074ee8cacee6047fb16f8db62dd2",
      "bytes": 3018,
      "sha256": "af5e27cabcff278c3630f12b656b60f00c7777c8270466438ad2f7d6f6669dc3"
    },
    "object": {
      "git_blob": "8b38e4942c684d12d0857e03c3ffd6bcb82177ac",
      "bytes": 155312,
      "sha256": "2affacd24eed00ea9127883829283c49a10f23bc5e589bd42f6834f79530ad40"
    },
    "qualification": "QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING",
    "transport": {
      "kind": "envelope",
      "pin": {
        "git_blob": "b74be57348cbfac8e620a3d41a82e67ee4170076",
        "bytes": 207847,
        "sha256": "cda84dccdfe79930200e6d46cf41f981e14333d7e91e130b156b721d72aabf4e"
      },
      "envelope": {
        "schema": "p196-original-lean-object-base64-v1",
        "encoding": "base64",
        "content_field": "content",
        "original_field": "object"
      }
    }
  },
  {
    "module": "P196.W20ScalarT240.PrefixTreeUnion",
    "source": {
      "bytes": 2863,
      "git_blob": "0f25b865367e8b2d4ddc31a7e3e6f70ccfcad3fe",
      "sha256": "6b57f8b6d9ca0fc995cb159b1fbbbe442954c8ac3d72f6ec9e972729e8330c35"
    },
    "object": {
      "bytes": 70120,
      "git_blob": "d6d3a8b1b0326a2e25aedf633956d08333afa81b",
      "sha256": "2b8549add9a5ac0e6984f7c4e1c8544bf3ddf92d56cb2e4499274f83437699e2"
    },
    "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
    "original_execution": {
      "address_space_limit_bytes": 6442450944,
      "command": [
        "/home/runner/work/_temp/p196-generic-forest-seven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/p196-generic-forest-seven-source-work/new-lib/P196/W20ScalarT240/PrefixTreeUnion.olean",
        "P196/W20ScalarT240/PrefixTreeUnion.lean"
      ],
      "elapsed_seconds": 0.25446621700000094,
      "peak_rss_kib": 438416,
      "returncode": 0,
      "stderr": {
        "bytes": 0,
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "stdout": {
        "bytes": 118,
        "git_blob": "c13c375472e0d6cbc31093c5ed1393f60a3d8306",
        "sha256": "55c07e8cf35c9a87721053ea65db942b93c6327d2c3b0d6a12d28becbd363282"
      },
      "system_seconds": 0.038138,
      "termination": null,
      "user_seconds": 0.206751,
      "wall_limit_seconds": 1200
    },
    "printed_axioms": [
      {
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.PrefixTreeUnion.caps_pair_tree_forward_mem"
      }
    ],
    "original_toolchain": {
      "asset_id": 250981932,
      "authentication": "official GitHub immutable asset ID and HTTPS release transport",
      "bytes": 343842845,
      "decompression": {
        "address_space_limit_bytes": 2147483648,
        "command": [
          "zstd",
          "-d",
          "--no-progress",
          "-o",
          "/home/runner/work/_temp/p196-generic-forest-seven-source-work/official-lean.tar",
          "/home/runner/work/_temp/p196-generic-forest-seven-source-work/official-lean-4.19.0.tar.zst"
        ],
        "elapsed_seconds": 2.1600594669999964,
        "peak_rss_kib": 39012,
        "returncode": 0,
        "stderr": {
          "bytes": 110,
          "git_blob": "913aebc1fb516a8327ee7b786aab299699e1cb19",
          "sha256": "fcbc7f66e344a5ee62e61ceebd6a27751d8105bc21579430f2cb8d4cc4824dee"
        },
        "stdout": {
          "bytes": 0,
          "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
          "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        },
        "system_seconds": 0.722945,
        "termination": null,
        "user_seconds": 2.132386,
        "wall_limit_seconds": 300
      },
      "executable": {
        "bytes": 8880,
        "git_blob": "1d71eb1937c09bbb698499dfa83dc5cdd5900c7d",
        "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
      },
      "historical_research_dependencies_reauthenticated_as_compiled": false,
      "observed_archive_sha256": "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
      "unpacked_bytes": 1672908404,
      "unpacked_members": 5066,
      "upstream_asset_digest": null,
      "url": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
      "version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n",
      "version_process": {
        "address_space_limit_bytes": 2147483648,
        "command": [
          "/home/runner/work/_temp/p196-generic-forest-seven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
          "--version"
        ],
        "elapsed_seconds": 0.05338748199999088,
        "peak_rss_kib": 66272,
        "returncode": 0,
        "stderr": {
          "bytes": 0,
          "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
          "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        },
        "stdout": {
          "bytes": 78,
          "git_blob": "507e58dc270fb40a999f3a0a9f2245cc58f7fa19",
          "sha256": "5362a246ce2545424db10a77de8fd4694f4cf8b0170dfd43fa727acf7f7f259b"
        },
        "system_seconds": 0.006944,
        "termination": null,
        "user_seconds": 0.022816,
        "wall_limit_seconds": 30
      }
    },
    "transport": {
      "kind": "gzip",
      "pin": {
        "git_blob": "45ace289bae03ef852d178908766a0326531bb0d",
        "bytes": 23168,
        "sha256": "78cecb33041040cf4d8026d9a4fe5860ee07eddd91027cfc9da6ef0a971c9f53"
      },
      "retained_path": "research/checkpoints/494839-generic-forest-seven-evidence-52047547982/objects/P196.W20ScalarT240.PrefixTreeUnion/ORIGINAL_OBJECT.gzip",
      "bounded_decode_and_raw_identity_check_required_before_installation": true,
      "expected_raw_object": {
        "bytes": 70120,
        "git_blob": "d6d3a8b1b0326a2e25aedf633956d08333afa81b",
        "sha256": "2b8549add9a5ac0e6984f7c4e1c8544bf3ddf92d56cb2e4499274f83437699e2"
      },
      "retained_commit": "f1c8aba1528a3858741e8bf87dfe6b3e7a3e6944"
    },
    "custody_reference": "research/494839-generic-forest-seven-evidence-52047547982",
    "result": {
      "git_blob": "befc0a8b9536494fdbdb33f8e8788c26db084801",
      "bytes": 89857,
      "sha256": "580f3067e616822b2dc81b0eeb27139dea18712bac9155351872579e846a421a"
    },
    "authentication": {
      "git_blob": "8165caa57d383d562bbc95e48826460b963d56ca",
      "bytes": 72019,
      "sha256": "c7c3fdb6ba3888147cb5599e73558a586e904509ea97b4fe8773b1b5d4569131"
    },
    "object_locators": {
      "git_blob": "fbf794280247991bcba24a9cb227aa0508f56c52",
      "bytes": 37435,
      "sha256": "ad703c00b5c1f930c148b3a7f2ae2b8546f8c5ab70bb4f4c25ca855d0810475f"
    },
    "publication": {
      "git_blob": "8b776c17a48331c49172912694baa7164c373205",
      "bytes": 4684,
      "sha256": "df236e07f8cdda879197d513214f6b34164726b496b122aac2f37dd81ff60a29"
    },
    "raw_verification": "PENDING_BEFORE_INSTALL",
    "historical_qualified_forward_preserved": {
      "basis_record": {
        "module": "P196.W20ScalarT240.ActualPrefixForward",
        "object": {
          "bytes": 106968,
          "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
          "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
        },
        "qualification": "ORIGINAL_QUALIFIED_PASS",
        "source": {
          "bytes": 3329,
          "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
          "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
        },
        "transport": {
          "envelope": {
            "content_field": "content",
            "encoding": "base64",
            "original_field": "object",
            "schema": "p196-qualified-new-forward-object-original-bytes-v1"
          },
          "kind": "envelope",
          "pin": {
            "bytes": 143790,
            "git_blob": "0e3fbb37172c0a950adf2278b422a8241304160a",
            "sha256": "2a562cfb116751c34d071424cfdf14e5d23dfa4f749c952607a89d2efa7d816d"
          }
        }
      },
      "canonical_acceptance": false,
      "envelope": {
        "bytes": 143790,
        "git_blob": "0e3fbb37172c0a950adf2278b422a8241304160a",
        "sha256": "2a562cfb116751c34d071424cfdf14e5d23dfa4f749c952607a89d2efa7d816d"
      },
      "execution": {
        "bytes": 1120,
        "git_blob": "b40943ea3e4cceabbc599ed846231589e710cc37",
        "sha256": "329cd3def2867fd7ad8b8de4c353c854cd28669499c0ebf78b437d70a845cfe6"
      },
      "ledger_adoption": false,
      "module": "P196.W20ScalarT240.ActualPrefixForward",
      "object": {
        "bytes": 106968,
        "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
        "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
      },
      "official_acceptance": false,
      "old_proof_replays": 0,
      "old_source_compiles": 0,
      "original_process": {
        "attempt": "attempt03",
        "bounds": {
          "address_space_bytes": 6442450944,
          "seconds": 1200,
          "threads": 1
        },
        "elapsed_seconds": 0.7277872729973751,
        "exit_code": 0,
        "log": {
          "bytes": 313,
          "git_blob": "5d9bb3538fab7a9000771b26163ddbfc9ffea8cc",
          "sha256": "7753def24111dc65341af5f0c12a5296290076a845d951dbf30d84c37ec913e1"
        },
        "object": {
          "bytes": 106968,
          "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
          "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
        },
        "object_adoption": false,
        "official_native_acceptance": false,
        "old_proof_compiles": 0,
        "old_proof_replays": 0,
        "peak_rss_kib": 434828,
        "runtime_provenance": "qualified reported Lean4.19; full distribution not authenticated",
        "schema": "p196-new-actual-forward-proof-qualified-local-diagnostic-v1",
        "source": {
          "bytes": 3329,
          "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
          "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
        },
        "source_unchanged": true,
        "subject": "P196/W20ScalarT240/ActualPrefixForward.lean"
      },
      "original_status": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
      "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL",
      "source": {
        "bytes": 3329,
        "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
        "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
      }
    },
    "canonical_acceptance": false,
    "ledger_adoption": false
  },
  {
    "module": "P196.W20ScalarT240.PrefixTreeForest",
    "source": {
      "bytes": 4494,
      "git_blob": "2ec31051e51a7ab287a3d417fe5e7216b0aa1b38",
      "sha256": "c848a154671a94ec8667cb2f1e5f727e62c4863cff2357435baeeac48fd2f011"
    },
    "object": {
      "bytes": 140648,
      "git_blob": "3d59fb36c37fa954759ecec577f0f6cd48b0f7eb",
      "sha256": "ec7013579d93fe15c815534e0f76204bdc82f76e2286009e90b40c9ff0340354"
    },
    "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
    "original_execution": {
      "address_space_limit_bytes": 6442450944,
      "command": [
        "/home/runner/work/_temp/p196-generic-forest-seven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/p196-generic-forest-seven-source-work/new-lib/P196/W20ScalarT240/PrefixTreeForest.olean",
        "P196/W20ScalarT240/PrefixTreeForest.lean"
      ],
      "elapsed_seconds": 0.35502543600000536,
      "peak_rss_kib": 441472,
      "returncode": 0,
      "stderr": {
        "bytes": 0,
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "stdout": {
        "bytes": 518,
        "git_blob": "119e3e2e8ca5e33c8ba3c4567ed939d43c59563f",
        "sha256": "a4de480f67f3d5442eb750048984cc497634e687b31aebc81519472cea6b4ca1"
      },
      "system_seconds": 0.049947,
      "termination": null,
      "user_seconds": 0.271712,
      "wall_limit_seconds": 1200
    },
    "printed_axioms": [
      {
        "axioms": [
          "propext"
        ],
        "declaration": "W20ScalarT240.PrefixTreeForest.forest_contains_mem"
      },
      {
        "axioms": [],
        "declaration": "W20ScalarT240.PrefixTreeForest.from_tree_step"
      },
      {
        "axioms": [],
        "declaration": "W20ScalarT240.PrefixTreeForest.from_pair_step"
      },
      {
        "axioms": [
          "propext",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.PrefixTreeForest.extend_right"
      },
      {
        "axioms": [
          "propext"
        ],
        "declaration": "W20ScalarT240.PrefixTreeForest.append_sources"
      },
      {
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.PrefixTreeForest.caps_forest_forward_mem"
      }
    ],
    "original_toolchain": {
      "asset_id": 250981932,
      "authentication": "official GitHub immutable asset ID and HTTPS release transport",
      "bytes": 343842845,
      "decompression": {
        "address_space_limit_bytes": 2147483648,
        "command": [
          "zstd",
          "-d",
          "--no-progress",
          "-o",
          "/home/runner/work/_temp/p196-generic-forest-seven-source-work/official-lean.tar",
          "/home/runner/work/_temp/p196-generic-forest-seven-source-work/official-lean-4.19.0.tar.zst"
        ],
        "elapsed_seconds": 2.1600594669999964,
        "peak_rss_kib": 39012,
        "returncode": 0,
        "stderr": {
          "bytes": 110,
          "git_blob": "913aebc1fb516a8327ee7b786aab299699e1cb19",
          "sha256": "fcbc7f66e344a5ee62e61ceebd6a27751d8105bc21579430f2cb8d4cc4824dee"
        },
        "stdout": {
          "bytes": 0,
          "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
          "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        },
        "system_seconds": 0.722945,
        "termination": null,
        "user_seconds": 2.132386,
        "wall_limit_seconds": 300
      },
      "executable": {
        "bytes": 8880,
        "git_blob": "1d71eb1937c09bbb698499dfa83dc5cdd5900c7d",
        "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
      },
      "historical_research_dependencies_reauthenticated_as_compiled": false,
      "observed_archive_sha256": "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
      "unpacked_bytes": 1672908404,
      "unpacked_members": 5066,
      "upstream_asset_digest": null,
      "url": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
      "version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n",
      "version_process": {
        "address_space_limit_bytes": 2147483648,
        "command": [
          "/home/runner/work/_temp/p196-generic-forest-seven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
          "--version"
        ],
        "elapsed_seconds": 0.05338748199999088,
        "peak_rss_kib": 66272,
        "returncode": 0,
        "stderr": {
          "bytes": 0,
          "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
          "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        },
        "stdout": {
          "bytes": 78,
          "git_blob": "507e58dc270fb40a999f3a0a9f2245cc58f7fa19",
          "sha256": "5362a246ce2545424db10a77de8fd4694f4cf8b0170dfd43fa727acf7f7f259b"
        },
        "system_seconds": 0.006944,
        "termination": null,
        "user_seconds": 0.022816,
        "wall_limit_seconds": 30
      }
    },
    "transport": {
      "kind": "gzip",
      "pin": {
        "git_blob": "5db78354bbb2242354f84ae381ebd4d4421107cf",
        "bytes": 45172,
        "sha256": "213f7ae70aa5aecea9ef14a0f04c1db9da1a574a131bb794fc6bae3c5f5e9b7d"
      },
      "retained_path": "research/checkpoints/494839-generic-forest-seven-evidence-52047547982/objects/P196.W20ScalarT240.PrefixTreeForest/ORIGINAL_OBJECT.gzip",
      "bounded_decode_and_raw_identity_check_required_before_installation": true,
      "expected_raw_object": {
        "bytes": 140648,
        "git_blob": "3d59fb36c37fa954759ecec577f0f6cd48b0f7eb",
        "sha256": "ec7013579d93fe15c815534e0f76204bdc82f76e2286009e90b40c9ff0340354"
      },
      "retained_commit": "f1c8aba1528a3858741e8bf87dfe6b3e7a3e6944"
    },
    "custody_reference": "research/494839-generic-forest-seven-evidence-52047547982",
    "result": {
      "git_blob": "befc0a8b9536494fdbdb33f8e8788c26db084801",
      "bytes": 89857,
      "sha256": "580f3067e616822b2dc81b0eeb27139dea18712bac9155351872579e846a421a"
    },
    "authentication": {
      "git_blob": "8165caa57d383d562bbc95e48826460b963d56ca",
      "bytes": 72019,
      "sha256": "c7c3fdb6ba3888147cb5599e73558a586e904509ea97b4fe8773b1b5d4569131"
    },
    "object_locators": {
      "git_blob": "fbf794280247991bcba24a9cb227aa0508f56c52",
      "bytes": 37435,
      "sha256": "ad703c00b5c1f930c148b3a7f2ae2b8546f8c5ab70bb4f4c25ca855d0810475f"
    },
    "publication": {
      "git_blob": "8b776c17a48331c49172912694baa7164c373205",
      "bytes": 4684,
      "sha256": "df236e07f8cdda879197d513214f6b34164726b496b122aac2f37dd81ff60a29"
    },
    "raw_verification": "PENDING_BEFORE_INSTALL",
    "historical_qualified_forward_preserved": {
      "basis_record": {
        "module": "P196.W20ScalarT240.ActualPrefixForward",
        "object": {
          "bytes": 106968,
          "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
          "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
        },
        "qualification": "ORIGINAL_QUALIFIED_PASS",
        "source": {
          "bytes": 3329,
          "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
          "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
        },
        "transport": {
          "envelope": {
            "content_field": "content",
            "encoding": "base64",
            "original_field": "object",
            "schema": "p196-qualified-new-forward-object-original-bytes-v1"
          },
          "kind": "envelope",
          "pin": {
            "bytes": 143790,
            "git_blob": "0e3fbb37172c0a950adf2278b422a8241304160a",
            "sha256": "2a562cfb116751c34d071424cfdf14e5d23dfa4f749c952607a89d2efa7d816d"
          }
        }
      },
      "canonical_acceptance": false,
      "envelope": {
        "bytes": 143790,
        "git_blob": "0e3fbb37172c0a950adf2278b422a8241304160a",
        "sha256": "2a562cfb116751c34d071424cfdf14e5d23dfa4f749c952607a89d2efa7d816d"
      },
      "execution": {
        "bytes": 1120,
        "git_blob": "b40943ea3e4cceabbc599ed846231589e710cc37",
        "sha256": "329cd3def2867fd7ad8b8de4c353c854cd28669499c0ebf78b437d70a845cfe6"
      },
      "ledger_adoption": false,
      "module": "P196.W20ScalarT240.ActualPrefixForward",
      "object": {
        "bytes": 106968,
        "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
        "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
      },
      "official_acceptance": false,
      "old_proof_replays": 0,
      "old_source_compiles": 0,
      "original_process": {
        "attempt": "attempt03",
        "bounds": {
          "address_space_bytes": 6442450944,
          "seconds": 1200,
          "threads": 1
        },
        "elapsed_seconds": 0.7277872729973751,
        "exit_code": 0,
        "log": {
          "bytes": 313,
          "git_blob": "5d9bb3538fab7a9000771b26163ddbfc9ffea8cc",
          "sha256": "7753def24111dc65341af5f0c12a5296290076a845d951dbf30d84c37ec913e1"
        },
        "object": {
          "bytes": 106968,
          "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
          "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
        },
        "object_adoption": false,
        "official_native_acceptance": false,
        "old_proof_compiles": 0,
        "old_proof_replays": 0,
        "peak_rss_kib": 434828,
        "runtime_provenance": "qualified reported Lean4.19; full distribution not authenticated",
        "schema": "p196-new-actual-forward-proof-qualified-local-diagnostic-v1",
        "source": {
          "bytes": 3329,
          "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
          "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
        },
        "source_unchanged": true,
        "subject": "P196/W20ScalarT240/ActualPrefixForward.lean"
      },
      "original_status": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
      "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL",
      "source": {
        "bytes": 3329,
        "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
        "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
      }
    },
    "canonical_acceptance": false,
    "ledger_adoption": false
  },
  {
    "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
    "source": {
      "bytes": 1353,
      "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
      "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
    },
    "object": {
      "bytes": 40920,
      "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
      "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
    },
    "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
    "native_metadata_binding": {
      "git_blob": "27822c103c1be0f5bc7c35bc7fc9d32f2ca1f19c",
      "bytes": 40482,
      "sha256": "85601c482a69df9352c8ec7ad7254a7d423de4a098ca0292de0a6a1ae707e493"
    },
    "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_NEW_INSTALL",
    "full_retained_original_binding": {
      "result_row": {
        "axioms": [
          {
            "axioms": [
              "propext",
              "Quot.sound"
            ],
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard"
          },
          {
            "axioms": [
              "propext",
              "Quot.sound"
            ],
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members"
          }
        ],
        "execution": {
          "address_space_limit_bytes": 6442450944,
          "command": [
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
            "-j1",
            "-o",
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
            "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
          ],
          "elapsed_seconds": 0.20549591099999986,
          "peak_rss_kib": 435416,
          "returncode": 0,
          "stderr": {
            "bytes": 0,
            "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
            "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
          },
          "stdout": {
            "bytes": 247,
            "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
            "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
          },
          "system_seconds": 0.051970999999999996,
          "termination": null,
          "user_seconds": 0.147917,
          "wall_limit_seconds": 1200
        },
        "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
        "object": {
          "bytes": 40920,
          "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
          "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
        },
        "prior_status": "NOT_INVOKED",
        "retained_log_copies": [
          {
            "kind": "stdout",
            "log_emitted": true,
            "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
            "part_byte_limit": 262144,
            "part_pins": [
              {
                "bytes": 247,
                "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
                "index": 0,
                "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
              }
            ],
            "parts": 1,
            "schema": "p196-fresh18-eleven-retained-text-parts-v1",
            "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
            "whole": {
              "bytes": 247,
              "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
              "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
            }
          },
          {
            "kind": "stderr",
            "log_emitted": true,
            "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
            "part_byte_limit": 262144,
            "part_pins": [
              {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "index": 0,
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
              }
            ],
            "parts": 1,
            "schema": "p196-fresh18-eleven-retained-text-parts-v1",
            "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
            "whole": {
              "bytes": 0,
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            }
          },
          {
            "kind": "original_object_envelope",
            "log_emitted": true,
            "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
            "part_byte_limit": 262144,
            "part_pins": [
              {
                "bytes": 19209,
                "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
                "index": 0,
                "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
              }
            ],
            "parts": 1,
            "schema": "p196-fresh18-eleven-retained-text-parts-v1",
            "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
            "whole": {
              "bytes": 19209,
              "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
              "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
            }
          }
        ],
        "retained_original_object": {
          "bytes": 40920,
          "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
          "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
        },
        "source": {
          "bytes": 1353,
          "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
          "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
        },
        "source_changed": false,
        "source_git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
        "status": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"
      },
      "authentication": {
        "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
        "source": {
          "bytes": 1353,
          "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
          "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
        },
        "object": {
          "bytes": 40920,
          "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
          "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
        },
        "execution": {
          "address_space_limit_bytes": 6442450944,
          "command": [
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
            "-j1",
            "-o",
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
            "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
          ],
          "elapsed_seconds": 0.20549591099999986,
          "peak_rss_kib": 435416,
          "returncode": 0,
          "stderr": {
            "bytes": 0,
            "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
            "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
          },
          "stdout": {
            "bytes": 247,
            "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
            "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
          },
          "system_seconds": 0.051970999999999996,
          "termination": null,
          "user_seconds": 0.147917,
          "wall_limit_seconds": 1200
        },
        "printed_axioms": [
          {
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard",
            "axioms": [
              "propext",
              "Quot.sound"
            ]
          },
          {
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members",
            "axioms": [
              "propext",
              "Quot.sound"
            ]
          }
        ],
        "original_envelope": {
          "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
          "bytes": 19209,
          "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_NEW_INSTALL",
        "canonical_acceptance": false,
        "ledger_adoption": false
      },
      "cohort_counts": {
        "pass": 3,
        "failed": 1,
        "blocked": 7
      },
      "qualification": {
        "official_lean_producer_authenticated": true,
        "current_forward_official_same_object_binding_preserved": true,
        "remaining_legacy_qualifications": [
          {
            "basis_record": {
              "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
              "object": {
                "bytes": 54256,
                "git_blob": "499c53b50ce0a67c6e167e6e979806d573812ab8",
                "sha256": "216a8dfde0f280e49801fef5f6adca5ad48ce1372266bb3c330373032a222f6f"
              },
              "qualification": "QUALIFIED_LOCAL_PASS",
              "source": {
                "bytes": 2328,
                "git_blob": "7d2e535afe77d2cd69b030b6b8372c4aacd11356",
                "sha256": "e0854269c4a0f82f20c98d917e699b6f8da18091f25feda1ad8079d12efeb3ed"
              },
              "transport": {
                "envelope": {
                  "content_field": "content",
                  "encoding": "base64",
                  "original_field": "object",
                  "schema": "p196-qualified-original-object-base64-v1"
                },
                "kind": "envelope",
                "pin": {
                  "bytes": 73184,
                  "git_blob": "cd86fa166a7b1ac155bec214c8c4a9f4a337e1fb",
                  "sha256": "32706c4a811193625d2bfec7a3f45b865453ed669bb5f34deeaf75347d6b2796"
                }
              }
            },
            "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
            "official_producer_inferred": false,
            "qualification_changed": false,
            "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL"
          },
          {
            "basis_record": {
              "module": "P196.W20ScalarT240.PrefixTreeMembership",
              "object": {
                "bytes": 155312,
                "git_blob": "8b38e4942c684d12d0857e03c3ffd6bcb82177ac",
                "sha256": "2affacd24eed00ea9127883829283c49a10f23bc5e589bd42f6834f79530ad40"
              },
              "qualification": "QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING",
              "source": {
                "bytes": 3018,
                "git_blob": "2f83223eb780074ee8cacee6047fb16f8db62dd2",
                "sha256": "af5e27cabcff278c3630f12b656b60f00c7777c8270466438ad2f7d6f6669dc3"
              },
              "transport": {
                "envelope": {
                  "content_field": "content",
                  "encoding": "base64",
                  "original_field": "object",
                  "schema": "p196-original-lean-object-base64-v1"
                },
                "kind": "envelope",
                "pin": {
                  "bytes": 207847,
                  "git_blob": "b74be57348cbfac8e620a3d41a82e67ee4170076",
                  "sha256": "cda84dccdfe79930200e6d46cf41f981e14333d7e91e130b156b721d72aabf4e"
                }
              }
            },
            "module": "P196.W20ScalarT240.PrefixTreeMembership",
            "official_producer_inferred": false,
            "qualification_changed": false,
            "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL"
          }
        ],
        "new_raw_object_decode_pending": true,
        "canonical_acceptance": false,
        "ledger_adoption": false
      },
      "locator": {
        "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
        "source": {
          "bytes": 1353,
          "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
          "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
        },
        "object": {
          "bytes": 40920,
          "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
          "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "original_execution": {
          "address_space_limit_bytes": 6442450944,
          "command": [
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
            "-j1",
            "-o",
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
            "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
          ],
          "elapsed_seconds": 0.20549591099999986,
          "peak_rss_kib": 435416,
          "returncode": 0,
          "stderr": {
            "bytes": 0,
            "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
            "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
          },
          "stdout": {
            "bytes": 247,
            "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
            "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
          },
          "system_seconds": 0.051970999999999996,
          "termination": null,
          "user_seconds": 0.147917,
          "wall_limit_seconds": 1200
        },
        "printed_axioms": [
          {
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard",
            "axioms": [
              "propext",
              "Quot.sound"
            ]
          },
          {
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members",
            "axioms": [
              "propext",
              "Quot.sound"
            ]
          }
        ],
        "original_envelope": {
          "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
          "bytes": 19209,
          "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
        },
        "original_result": {
          "git_blob": "053812132a1c8e8d575f05c53a775a261fc81a98",
          "bytes": 109335,
          "sha256": "087a1c08b1572d59b4e486c808608c7557f5f2df15f58b96ef4ff3aed25438b5"
        },
        "original_authentication": {
          "git_blob": "f8ca4e12bec1b7c862c23f0263bc50e0c9cc0e4e",
          "bytes": 53778,
          "sha256": "a54f0b654555f9c10679dc86ee47344cdd0b68afcd2ac00573cd9ae30427815c"
        },
        "original_run": {
          "run_id": 52132614268,
          "job_id": 161202774733,
          "run_attempt": 1,
          "head_sha": "bb40d53f2cdfb2bd7a350d42ca49bc969c49dbea"
        },
        "transport": {
          "kind": "gzip",
          "pin": {
            "git_blob": "b376b93e541c1735d32fd1579e83bc43b7528bfc",
            "bytes": 13013,
            "sha256": "d24b1c9c368c18131ad7aed365a07495ebbea6aa3f72a43f4305b2675f20e638"
          },
          "retained_commit": "68eec7f0f75f69dc0e2d85c21e5921abac289349",
          "retained_path": "research/checkpoints/494839-fresh18-eleven-evidence-52132614268/objects/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean.gz",
          "bounded_decode_and_raw_identity_check_required_before_installation": true,
          "expected_raw_object": {
            "bytes": 40920,
            "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
            "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
          }
        },
        "compressed_git_readback": "FULL_CANONICAL_BASE64_EQUAL",
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_NEW_INSTALL",
        "inherited_legacy_qualifications": [
          {
            "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
            "object": {
              "bytes": 54256,
              "git_blob": "499c53b50ce0a67c6e167e6e979806d573812ab8",
              "sha256": "216a8dfde0f280e49801fef5f6adca5ad48ce1372266bb3c330373032a222f6f"
            },
            "qualification": "QUALIFIED_LOCAL_PASS",
            "source": {
              "bytes": 2328,
              "git_blob": "7d2e535afe77d2cd69b030b6b8372c4aacd11356",
              "sha256": "e0854269c4a0f82f20c98d917e699b6f8da18091f25feda1ad8079d12efeb3ed"
            },
            "transport": {
              "envelope": {
                "content_field": "content",
                "encoding": "base64",
                "original_field": "object",
                "schema": "p196-qualified-original-object-base64-v1"
              },
              "kind": "envelope",
              "pin": {
                "bytes": 73184,
                "git_blob": "cd86fa166a7b1ac155bec214c8c4a9f4a337e1fb",
                "sha256": "32706c4a811193625d2bfec7a3f45b865453ed669bb5f34deeaf75347d6b2796"
              }
            }
          },
          {
            "module": "P196.W20ScalarT240.PrefixTreeMembership",
            "object": {
              "bytes": 155312,
              "git_blob": "8b38e4942c684d12d0857e03c3ffd6bcb82177ac",
              "sha256": "2affacd24eed00ea9127883829283c49a10f23bc5e589bd42f6834f79530ad40"
            },
            "qualification": "QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING",
            "source": {
              "bytes": 3018,
              "git_blob": "2f83223eb780074ee8cacee6047fb16f8db62dd2",
              "sha256": "af5e27cabcff278c3630f12b656b60f00c7777c8270466438ad2f7d6f6669dc3"
            },
            "transport": {
              "envelope": {
                "content_field": "content",
                "encoding": "base64",
                "original_field": "object",
                "schema": "p196-original-lean-object-base64-v1"
              },
              "kind": "envelope",
              "pin": {
                "bytes": 207847,
                "git_blob": "b74be57348cbfac8e620a3d41a82e67ee4170076",
                "sha256": "cda84dccdfe79930200e6d46cf41f981e14333d7e91e130b156b721d72aabf4e"
              }
            }
          }
        ],
        "current_official_forward_binding": {
          "bytes": 13385,
          "git_blob": "1a87baaac283364646a629deaed459fb4295e204",
          "sha256": "b80d31f39c75a162e52da8c6a019868d0733d3c3c69c4eee61c849841494439f"
        },
        "historical_forward_qualification_preserved": true,
        "canonical_acceptance": false,
        "ledger_adoption": false
      },
      "custody_commit": "68eec7f0f75f69dc0e2d85c21e5921abac289349"
    },
    "transport": {
      "kind": "gzip",
      "pin": {
        "git_blob": "b376b93e541c1735d32fd1579e83bc43b7528bfc",
        "bytes": 13013,
        "sha256": "d24b1c9c368c18131ad7aed365a07495ebbea6aa3f72a43f4305b2675f20e638"
      },
      "retained_commit": "68eec7f0f75f69dc0e2d85c21e5921abac289349",
      "retained_path": "research/checkpoints/494839-fresh18-eleven-evidence-52132614268/objects/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean.gz",
      "bounded_decode_and_raw_identity_check_required_before_installation": true,
      "expected_raw_object": {
        "bytes": 40920,
        "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
        "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
      }
    },
    "original_execution": {
      "address_space_limit_bytes": 6442450944,
      "command": [
        "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
        "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
      ],
      "elapsed_seconds": 0.20549591099999986,
      "peak_rss_kib": 435416,
      "returncode": 0,
      "stderr": {
        "bytes": 0,
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "stdout": {
        "bytes": 247,
        "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
        "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
      },
      "system_seconds": 0.051970999999999996,
      "termination": null,
      "user_seconds": 0.147917,
      "wall_limit_seconds": 1200
    },
    "printed_axioms": [
      {
        "axioms": [
          "propext",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard"
      },
      {
        "axioms": [
          "propext",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members"
      }
    ],
    "original_run": {
      "run_id": 52132614268,
      "job_id": 161202774733,
      "run_attempt": 1,
      "head_sha": "bb40d53f2cdfb2bd7a350d42ca49bc969c49dbea"
    }
  }
]''')

LEGACY_QUALIFIED_ROWS = json.loads(r'''[
  {
    "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
    "source": {
      "git_blob": "7d2e535afe77d2cd69b030b6b8372c4aacd11356",
      "bytes": 2328,
      "sha256": "e0854269c4a0f82f20c98d917e699b6f8da18091f25feda1ad8079d12efeb3ed"
    },
    "object": {
      "git_blob": "499c53b50ce0a67c6e167e6e979806d573812ab8",
      "bytes": 54256,
      "sha256": "216a8dfde0f280e49801fef5f6adca5ad48ce1372266bb3c330373032a222f6f"
    },
    "qualification": "QUALIFIED_LOCAL_PASS",
    "transport": {
      "kind": "envelope",
      "pin": {
        "git_blob": "cd86fa166a7b1ac155bec214c8c4a9f4a337e1fb",
        "bytes": 73184,
        "sha256": "32706c4a811193625d2bfec7a3f45b865453ed669bb5f34deeaf75347d6b2796"
      },
      "envelope": {
        "schema": "p196-qualified-original-object-base64-v1",
        "encoding": "base64",
        "content_field": "content",
        "original_field": "object"
      }
    }
  },
  {
    "module": "P196.W20ScalarT240.PrefixTreeMembership",
    "source": {
      "git_blob": "2f83223eb780074ee8cacee6047fb16f8db62dd2",
      "bytes": 3018,
      "sha256": "af5e27cabcff278c3630f12b656b60f00c7777c8270466438ad2f7d6f6669dc3"
    },
    "object": {
      "git_blob": "8b38e4942c684d12d0857e03c3ffd6bcb82177ac",
      "bytes": 155312,
      "sha256": "2affacd24eed00ea9127883829283c49a10f23bc5e589bd42f6834f79530ad40"
    },
    "qualification": "QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING",
    "transport": {
      "kind": "envelope",
      "pin": {
        "git_blob": "b74be57348cbfac8e620a3d41a82e67ee4170076",
        "bytes": 207847,
        "sha256": "cda84dccdfe79930200e6d46cf41f981e14333d7e91e130b156b721d72aabf4e"
      },
      "envelope": {
        "schema": "p196-original-lean-object-base64-v1",
        "encoding": "base64",
        "content_field": "content",
        "original_field": "object"
      }
    }
  }
]''')

RECENT_BATCH_CONTRACT = json.loads(r'''{
  "forest7": {
    "modules": [
      "P196.W20ScalarT240.PrefixTreeUnion",
      "P196.W20ScalarT240.PrefixTreeForest"
    ],
    "original_run": {
      "run_id": 52047547982,
      "job_id": 160930649182,
      "attempt": 1,
      "head_sha": "8a09417faadcf5191fad4bd7f2b6df1cc28b7e13"
    },
    "result_schema": "p196-generic-forest-seven-source-verification-result-v1",
    "result_status": "GENERIC_FOREST_SEVEN_OFFICIAL_VERIFICATION_PASS",
    "subject_count": 7,
    "restored_original_count": 26,
    "original_activation": {
      "commit": "8a09417faadcf5191fad4bd7f2b6df1cc28b7e13",
      "parent": "bb4d89e27d239e71770fef69c976d5082c5904f3",
      "ready_only_inverse": true,
      "run_attempt": 1,
      "run_id": "52047547982",
      "stage": "acd27cc73db20c247b0d97d80502a1cacba45169",
      "stage_tree": "d2d6645da367c3df8d949c353acc07ee1b1e89c2",
      "workflow_hash_only_inverse": true
    },
    "run_id": 52047547982,
    "job_id": 160930649182,
    "authentication_schema": "p196-generic-forest-seven-original-metadata-authentication-v1",
    "authentication_status": "SEVEN_ORIGINAL_PROCESSES_OUTPUTS_ENVELOPES_COMPRESSED_BYTES_AND_AXIOMS_MATCH_RAW_DECODE_PENDING",
    "printed_axioms": 23,
    "publication_status": "PUBLISHED_EXACT_ORIGINAL_CUSTODY_RAW_VERIFICATION_PENDING"
  },
  "local2": {
    "modules": [
      "P196.W20ScalarT240.Terminal22Selected16Live118ObstructionFinite",
      "P196.W20ScalarT240.Terminal22Selected16Live118ObstructionActual"
    ],
    "original_run": {
      "run_id": 52115208889,
      "job_id": 161147108029,
      "run_attempt": 1,
      "head_sha": "c0d2140957867355ea5729088c36e541278be14c",
      "branch": "ci/494839-live118-obstruction-two-source-verification",
      "workflow_id": 470347298
    },
    "result_schema": "p196-live118-obstruction-two-source-verification-result-v1",
    "result_status": "LIVE118_OBSTRUCTION_TWO_OFFICIAL_VERIFICATION_PASS",
    "subject_count": 2,
    "restored_original_count": 25,
    "original_activation": {
      "commit": "c0d2140957867355ea5729088c36e541278be14c",
      "parent": "3d2dce18b1188d65f6070a142d3ac32c2aeb7892",
      "ready_only_inverse": true,
      "run_attempt": 1,
      "run_id": "52115208889",
      "stage": "4ee9329d4ccf3fb3537356075d4d6fa4236eaed0",
      "stage_tree": "cd92253ebb615a6511633a3ad980228681695a62",
      "workflow_hash_only_inverse": true
    },
    "run_id": 52115208889,
    "job_id": 161147108029,
    "authentication_schema": "p196-live118-two-original-authentication-v1",
    "authentication_status": "TWO_OFFICIAL_PROCESSES_AND_SIX_AXIOM_PRINTS_AUTHENTICATED_RAW_OBJECTS_PENDING",
    "printed_axioms": 6,
    "publication_status": "PUBLISHED_EXACT_REFERENCE"
  },
  "forward_official": {
    "modules": [
      "P196.W20ScalarT240.ActualPrefixForward"
    ],
    "original_run": {
      "run_id": 52121440808,
      "job_id": 161167014237,
      "run_attempt": 1,
      "head_sha": "7ed97f6b38a2575b8ae167c0fed316e3dc08b4e4",
      "head_branch": "ci/494839-actual-prefix-forward-official-verification",
      "workflow_id": 470397949,
      "created_at": "2026-12-27T14:16:59Z",
      "run_started_at": "2026-12-27T14:16:59Z"
    },
    "result_schema": "p196-actual-prefix-forward-official-source-verification-result-v1",
    "result_status": "ACTUAL_PREFIX_FORWARD_OFFICIAL_VERIFICATION_PASS",
    "subject_count": 1,
    "restored_original_count": 23,
    "original_activation": {
      "commit": "7ed97f6b38a2575b8ae167c0fed316e3dc08b4e4",
      "parent": "a6522ee24d968a5dc4dbec9da86e2be0b6536d0f",
      "ready_only_inverse": true,
      "run_attempt": 1,
      "run_id": "52121440808",
      "stage": "b3199f77fadaeee59ef0fd375d1f43f1be77f7ea",
      "stage_tree": "d2499361bd23515dd5a532faa877d1f65c6c3361",
      "workflow_hash_only_inverse": true
    },
    "run_id": 52121440808,
    "job_id": 161167014237,
    "authentication_schema": "p196-forward-official-producer-original-authentication-v1",
    "authentication_status": "OFFICIAL_PRODUCER_AND_HISTORICAL_OBJECT_PIN_MATCH_AUTHENTICATED_RAW_REUSE_PENDING",
    "printed_axioms": 3,
    "publication_status": "PUBLISHED_EXACT_REFERENCE"
  }
}''')

CORE97_ADDITIONAL_ORIGINALS_API = json.loads(r'''{
  "git_blob": "67d00d0a7090eb54cf40c1802288fc983ebf4e6a",
  "bytes": 101325,
  "sha256": "a8ae437c8b67a0b72ecc185f1ac5561bd1bd35a4aa91a3f93c253dbdb57fd24c"
}''')

CORE97_ADDITIONAL_METADATA_BINDINGS = json.loads(r'''{
  "CORE97_GUARD4_RESULT.json": {
    "git_blob": "6ed2d09046a5b705150069a7cd6df2d1ae568864",
    "bytes": 70367,
    "sha256": "dcca9b5a64f77820bca72b053672e7c5a7c917a356ae9427b4e80d8939f70495"
  },
  "CORE97_GUARD4_AUTHENTICATION.json": {
    "git_blob": "5ae0fcfd4c1b06d7ee4efd3c8837b73b51415ba3",
    "bytes": 85265,
    "sha256": "0541598644218f574800d219eedb66d6373a794557ec470a11c7910b4f109615"
  },
  "CORE97_GUARD4_OBJECT_LOCATORS.json": {
    "git_blob": "96c4422d53c09e04e89572792cd9f6eaf6232f90",
    "bytes": 16271,
    "sha256": "f040a2f8937ffa20b511053a7df3fb0d72b29695722411f1a20330edc9900afb"
  },
  "CORE97_GUARD4_CUSTODY_HANDOFF.json": {
    "git_blob": "f382e3989d4a6dd8a69a35a9034bdc5dc7e100fb",
    "bytes": 7136,
    "sha256": "1156ce8f08489a3e0e93660569dc20917b8633c927f1b65b0612f5e1fdb56c11"
  },
  "CORE97_GUARD4_COMMITTED_READBACK.json": {
    "git_blob": "c914a74022f9564799feb9da7a93e3fa0783181d",
    "bytes": 40333,
    "sha256": "23665bee9ea486688225a7c30949ddd98a8184d1bc992f785476e2b2bc1c1dcb"
  },
  "CORE97_GUARD4_ROOT_RELEASE.json": {
    "git_blob": "aa7896e24bbd612190a0dd21d13a85eb8c8e7d0a",
    "bytes": 13275,
    "sha256": "63b2da12688e407cea9eeb20e69283be672dd13a6d75d8b90cc575c860ef28ce"
  },
  "CORE97_GUARD4_PUBLICATION.json": {
    "git_blob": "b89a3f3455b4b8c89a059ad678eb850630b0914a",
    "bytes": 3635,
    "sha256": "32d7e896e5e91f554a4bfe4b564a8959825d53374485952b4b6f91d4e11dea1e"
  },
  "CORE97_SMALL11_RESULT.json": {
    "git_blob": "053812132a1c8e8d575f05c53a775a261fc81a98",
    "bytes": 109335,
    "sha256": "087a1c08b1572d59b4e486c808608c7557f5f2df15f58b96ef4ff3aed25438b5"
  },
  "CORE97_SMALL11_AUTHENTICATION.json": {
    "git_blob": "f8ca4e12bec1b7c862c23f0263bc50e0c9cc0e4e",
    "bytes": 53778,
    "sha256": "a54f0b654555f9c10679dc86ee47344cdd0b68afcd2ac00573cd9ae30427815c"
  },
  "CORE97_SMALL11_OBJECT_LOCATORS.json": {
    "git_blob": "d478e1f617498ac947c7aabb4a34bc44d08e6322",
    "bytes": 20807,
    "sha256": "c7e28f140d93695d4f4274727f84e56b07001e6cf5db6cd81519268f4f534d2c"
  },
  "CORE97_SMALL11_ROOT_RELEASE.json": {
    "git_blob": "8ae95b8b78e126bf955dd40f1d3f3e00cc10bb93",
    "bytes": 1867,
    "sha256": "b9cd01c120b5fd0002a1c3238500618110a786b34f11fd7f288b0dea157d9759"
  },
  "CORE97_SMALL11_REFERENCE.json": {
    "git_blob": "53ded7d0c8ad873622644e5e359f185bd8ea5b41",
    "bytes": 1330,
    "sha256": "601a349ea79d871b236bf57bd750287e586be500326721e5092a56aa35c40dcb"
  }
}''')

CORE97_ADDITIONAL_MODULES = json.loads(r'''[
  "P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards",
  "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards"
]''')

CORE97_ADDITIONAL_ROWS = json.loads(r'''[
  {
    "module": "P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards",
    "source": {
      "git_blob": "54a0d2fcde031876937696a7524349d4eb8a1d3b",
      "bytes": 7806,
      "sha256": "6e13a86ac2b3a0b0a0f1d5b927370d0953a94509bc03cfd7ed50ca3316d39791"
    },
    "object": {
      "bytes": 605736,
      "git_blob": "de966bd63210846b98591fffbb167b232592bb81",
      "sha256": "061183139ff0d6aaa95b342ba13b10eab879c8b23dbb14ff3ebe9ff6bea9b390"
    },
    "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
    "original_execution": {
      "address_space_limit_bytes": 6442450944,
      "command": [
        "/home/runner/work/_temp/p196-phase53-actual-guards-four-source-work/toolchain/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/p196-phase53-actual-guards-four-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Phase53ActualCarryGuards.olean",
        "P196/W20ScalarT240/Terminal22Selected16Phase53ActualCarryGuards.lean"
      ],
      "elapsed_seconds": 1.257501872000006,
      "peak_rss_kib": 454756,
      "returncode": 0,
      "stderr": {
        "bytes": 0,
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "stdout": {
        "bytes": 1099,
        "git_blob": "749e24f9575a823c0e7ad15c196e33e70dcb05a4",
        "sha256": "5e9181d0437188a00daaa42fca86ff31e0a91f2693d9aac1632691c4253558da"
      },
      "system_seconds": 0.034989,
      "termination": null,
      "user_seconds": 1.213643,
      "wall_limit_seconds": 1200
    },
    "printed_axioms": [
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_depth3Of5_eq",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_history_at_base",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.history_guards",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_sourceInlet53B",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_history55B",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_history56B",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.nine_nine_inlet",
        "axioms": [
          "propext",
          "Quot.sound"
        ]
      },
      {
        "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_nine_nine_inlet",
        "axioms": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ]
      }
    ],
    "original_run": {
      "run_id": 52154390542,
      "job_id": 161272573664,
      "attempt": 1,
      "head": "f65e0d94057e94b089855a640183e38745634f94"
    },
    "source_result": {
      "git_blob": "6ed2d09046a5b705150069a7cd6df2d1ae568864",
      "bytes": 70367,
      "sha256": "dcca9b5a64f77820bca72b053672e7c5a7c917a356ae9427b4e80d8939f70495"
    },
    "source_authentication": {
      "git_blob": "5ae0fcfd4c1b06d7ee4efd3c8837b73b51415ba3",
      "bytes": 85265,
      "sha256": "0541598644218f574800d219eedb66d6373a794557ec470a11c7910b4f109615"
    },
    "object_locators": {
      "git_blob": "96c4422d53c09e04e89572792cd9f6eaf6232f90",
      "bytes": 16271,
      "sha256": "f040a2f8937ffa20b511053a7df3fb0d72b29695722411f1a20330edc9900afb"
    },
    "original_envelope": {
      "git_blob": "a76bab9aa97b2ea56461cbe7fa91c5c8dd03f8ab",
      "bytes": 270345,
      "sha256": "f1aae59f234cb9ad4fe650a46dd5ccdc49fee039d6d10da9c6e857627fb80452"
    },
    "transport": {
      "kind": "gzip",
      "pin": {
        "git_blob": "6bf28ad7496dbfc33f3054518aa788ae716a274f",
        "bytes": 201371,
        "sha256": "20a43f70be46f0b4266d1602740cf7c2ed744c08df1222d9a17447afe58be0a8"
      },
      "retained_path": "research/checkpoints/494839-phase53-actual-guards-four-source-verification/originals/52154390542/subjects/P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards/ORIGINAL.olean.gz",
      "retained_commit": "4291bf33fc4ea0a08b1c3cb86ca434f690105555",
      "custody_status": "COMPLETE_COMMITTED_COMPRESSED_READBACK_PUBLICATION_PENDING",
      "bounded_decode_and_raw_identity_check_required_before_installation": true,
      "expected_raw_object": {
        "bytes": 605736,
        "git_blob": "de966bd63210846b98591fffbb167b232592bb81",
        "sha256": "061183139ff0d6aaa95b342ba13b10eab879c8b23dbb14ff3ebe9ff6bea9b390"
      }
    },
    "custody_handoff": {
      "git_blob": "f382e3989d4a6dd8a69a35a9034bdc5dc7e100fb",
      "bytes": 7136,
      "sha256": "1156ce8f08489a3e0e93660569dc20917b8633c927f1b65b0612f5e1fdb56c11"
    },
    "committed_readback": {
      "git_blob": "c914a74022f9564799feb9da7a93e3fa0783181d",
      "bytes": 40333,
      "sha256": "23665bee9ea486688225a7c30949ddd98a8184d1bc992f785476e2b2bc1c1dcb"
    },
    "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL",
    "raw_identity_verified": false,
    "installed": false,
    "canonical_acceptance": false,
    "ledger_adoption": false
  },
  {
    "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
    "source": {
      "bytes": 1353,
      "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
      "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
    },
    "object": {
      "bytes": 40920,
      "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
      "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
    },
    "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
    "native_metadata_binding": {
      "git_blob": "27822c103c1be0f5bc7c35bc7fc9d32f2ca1f19c",
      "bytes": 40482,
      "sha256": "85601c482a69df9352c8ec7ad7254a7d423de4a098ca0292de0a6a1ae707e493"
    },
    "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_NEW_INSTALL",
    "full_retained_original_binding": {
      "result_row": {
        "axioms": [
          {
            "axioms": [
              "propext",
              "Quot.sound"
            ],
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard"
          },
          {
            "axioms": [
              "propext",
              "Quot.sound"
            ],
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members"
          }
        ],
        "execution": {
          "address_space_limit_bytes": 6442450944,
          "command": [
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
            "-j1",
            "-o",
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
            "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
          ],
          "elapsed_seconds": 0.20549591099999986,
          "peak_rss_kib": 435416,
          "returncode": 0,
          "stderr": {
            "bytes": 0,
            "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
            "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
          },
          "stdout": {
            "bytes": 247,
            "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
            "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
          },
          "system_seconds": 0.051970999999999996,
          "termination": null,
          "user_seconds": 0.147917,
          "wall_limit_seconds": 1200
        },
        "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
        "object": {
          "bytes": 40920,
          "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
          "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
        },
        "prior_status": "NOT_INVOKED",
        "retained_log_copies": [
          {
            "kind": "stdout",
            "log_emitted": true,
            "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
            "part_byte_limit": 262144,
            "part_pins": [
              {
                "bytes": 247,
                "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
                "index": 0,
                "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
              }
            ],
            "parts": 1,
            "schema": "p196-fresh18-eleven-retained-text-parts-v1",
            "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
            "whole": {
              "bytes": 247,
              "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
              "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
            }
          },
          {
            "kind": "stderr",
            "log_emitted": true,
            "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
            "part_byte_limit": 262144,
            "part_pins": [
              {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "index": 0,
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
              }
            ],
            "parts": 1,
            "schema": "p196-fresh18-eleven-retained-text-parts-v1",
            "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
            "whole": {
              "bytes": 0,
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            }
          },
          {
            "kind": "original_object_envelope",
            "log_emitted": true,
            "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
            "part_byte_limit": 262144,
            "part_pins": [
              {
                "bytes": 19209,
                "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
                "index": 0,
                "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
              }
            ],
            "parts": 1,
            "schema": "p196-fresh18-eleven-retained-text-parts-v1",
            "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
            "whole": {
              "bytes": 19209,
              "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
              "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
            }
          }
        ],
        "retained_original_object": {
          "bytes": 40920,
          "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
          "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
        },
        "source": {
          "bytes": 1353,
          "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
          "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
        },
        "source_changed": false,
        "source_git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
        "status": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"
      },
      "authentication": {
        "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
        "source": {
          "bytes": 1353,
          "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
          "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
        },
        "object": {
          "bytes": 40920,
          "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
          "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
        },
        "execution": {
          "address_space_limit_bytes": 6442450944,
          "command": [
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
            "-j1",
            "-o",
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
            "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
          ],
          "elapsed_seconds": 0.20549591099999986,
          "peak_rss_kib": 435416,
          "returncode": 0,
          "stderr": {
            "bytes": 0,
            "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
            "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
          },
          "stdout": {
            "bytes": 247,
            "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
            "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
          },
          "system_seconds": 0.051970999999999996,
          "termination": null,
          "user_seconds": 0.147917,
          "wall_limit_seconds": 1200
        },
        "printed_axioms": [
          {
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard",
            "axioms": [
              "propext",
              "Quot.sound"
            ]
          },
          {
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members",
            "axioms": [
              "propext",
              "Quot.sound"
            ]
          }
        ],
        "original_envelope": {
          "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
          "bytes": 19209,
          "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_NEW_INSTALL",
        "canonical_acceptance": false,
        "ledger_adoption": false
      },
      "cohort_counts": {
        "pass": 3,
        "failed": 1,
        "blocked": 7
      },
      "qualification": {
        "official_lean_producer_authenticated": true,
        "current_forward_official_same_object_binding_preserved": true,
        "remaining_legacy_qualifications": [
          {
            "basis_record": {
              "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
              "object": {
                "bytes": 54256,
                "git_blob": "499c53b50ce0a67c6e167e6e979806d573812ab8",
                "sha256": "216a8dfde0f280e49801fef5f6adca5ad48ce1372266bb3c330373032a222f6f"
              },
              "qualification": "QUALIFIED_LOCAL_PASS",
              "source": {
                "bytes": 2328,
                "git_blob": "7d2e535afe77d2cd69b030b6b8372c4aacd11356",
                "sha256": "e0854269c4a0f82f20c98d917e699b6f8da18091f25feda1ad8079d12efeb3ed"
              },
              "transport": {
                "envelope": {
                  "content_field": "content",
                  "encoding": "base64",
                  "original_field": "object",
                  "schema": "p196-qualified-original-object-base64-v1"
                },
                "kind": "envelope",
                "pin": {
                  "bytes": 73184,
                  "git_blob": "cd86fa166a7b1ac155bec214c8c4a9f4a337e1fb",
                  "sha256": "32706c4a811193625d2bfec7a3f45b865453ed669bb5f34deeaf75347d6b2796"
                }
              }
            },
            "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
            "official_producer_inferred": false,
            "qualification_changed": false,
            "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL"
          },
          {
            "basis_record": {
              "module": "P196.W20ScalarT240.PrefixTreeMembership",
              "object": {
                "bytes": 155312,
                "git_blob": "8b38e4942c684d12d0857e03c3ffd6bcb82177ac",
                "sha256": "2affacd24eed00ea9127883829283c49a10f23bc5e589bd42f6834f79530ad40"
              },
              "qualification": "QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING",
              "source": {
                "bytes": 3018,
                "git_blob": "2f83223eb780074ee8cacee6047fb16f8db62dd2",
                "sha256": "af5e27cabcff278c3630f12b656b60f00c7777c8270466438ad2f7d6f6669dc3"
              },
              "transport": {
                "envelope": {
                  "content_field": "content",
                  "encoding": "base64",
                  "original_field": "object",
                  "schema": "p196-original-lean-object-base64-v1"
                },
                "kind": "envelope",
                "pin": {
                  "bytes": 207847,
                  "git_blob": "b74be57348cbfac8e620a3d41a82e67ee4170076",
                  "sha256": "cda84dccdfe79930200e6d46cf41f981e14333d7e91e130b156b721d72aabf4e"
                }
              }
            },
            "module": "P196.W20ScalarT240.PrefixTreeMembership",
            "official_producer_inferred": false,
            "qualification_changed": false,
            "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL"
          }
        ],
        "new_raw_object_decode_pending": true,
        "canonical_acceptance": false,
        "ledger_adoption": false
      },
      "locator": {
        "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
        "source": {
          "bytes": 1353,
          "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
          "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
        },
        "object": {
          "bytes": 40920,
          "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
          "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "original_execution": {
          "address_space_limit_bytes": 6442450944,
          "command": [
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
            "-j1",
            "-o",
            "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
            "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
          ],
          "elapsed_seconds": 0.20549591099999986,
          "peak_rss_kib": 435416,
          "returncode": 0,
          "stderr": {
            "bytes": 0,
            "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
            "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
          },
          "stdout": {
            "bytes": 247,
            "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
            "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
          },
          "system_seconds": 0.051970999999999996,
          "termination": null,
          "user_seconds": 0.147917,
          "wall_limit_seconds": 1200
        },
        "printed_axioms": [
          {
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard",
            "axioms": [
              "propext",
              "Quot.sound"
            ]
          },
          {
            "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members",
            "axioms": [
              "propext",
              "Quot.sound"
            ]
          }
        ],
        "original_envelope": {
          "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
          "bytes": 19209,
          "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
        },
        "original_result": {
          "git_blob": "053812132a1c8e8d575f05c53a775a261fc81a98",
          "bytes": 109335,
          "sha256": "087a1c08b1572d59b4e486c808608c7557f5f2df15f58b96ef4ff3aed25438b5"
        },
        "original_authentication": {
          "git_blob": "f8ca4e12bec1b7c862c23f0263bc50e0c9cc0e4e",
          "bytes": 53778,
          "sha256": "a54f0b654555f9c10679dc86ee47344cdd0b68afcd2ac00573cd9ae30427815c"
        },
        "original_run": {
          "run_id": 52132614268,
          "job_id": 161202774733,
          "run_attempt": 1,
          "head_sha": "bb40d53f2cdfb2bd7a350d42ca49bc969c49dbea"
        },
        "transport": {
          "kind": "gzip",
          "pin": {
            "git_blob": "b376b93e541c1735d32fd1579e83bc43b7528bfc",
            "bytes": 13013,
            "sha256": "d24b1c9c368c18131ad7aed365a07495ebbea6aa3f72a43f4305b2675f20e638"
          },
          "retained_commit": "68eec7f0f75f69dc0e2d85c21e5921abac289349",
          "retained_path": "research/checkpoints/494839-fresh18-eleven-evidence-52132614268/objects/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean.gz",
          "bounded_decode_and_raw_identity_check_required_before_installation": true,
          "expected_raw_object": {
            "bytes": 40920,
            "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
            "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
          }
        },
        "compressed_git_readback": "FULL_CANONICAL_BASE64_EQUAL",
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_NEW_INSTALL",
        "inherited_legacy_qualifications": [
          {
            "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
            "object": {
              "bytes": 54256,
              "git_blob": "499c53b50ce0a67c6e167e6e979806d573812ab8",
              "sha256": "216a8dfde0f280e49801fef5f6adca5ad48ce1372266bb3c330373032a222f6f"
            },
            "qualification": "QUALIFIED_LOCAL_PASS",
            "source": {
              "bytes": 2328,
              "git_blob": "7d2e535afe77d2cd69b030b6b8372c4aacd11356",
              "sha256": "e0854269c4a0f82f20c98d917e699b6f8da18091f25feda1ad8079d12efeb3ed"
            },
            "transport": {
              "envelope": {
                "content_field": "content",
                "encoding": "base64",
                "original_field": "object",
                "schema": "p196-qualified-original-object-base64-v1"
              },
              "kind": "envelope",
              "pin": {
                "bytes": 73184,
                "git_blob": "cd86fa166a7b1ac155bec214c8c4a9f4a337e1fb",
                "sha256": "32706c4a811193625d2bfec7a3f45b865453ed669bb5f34deeaf75347d6b2796"
              }
            }
          },
          {
            "module": "P196.W20ScalarT240.PrefixTreeMembership",
            "object": {
              "bytes": 155312,
              "git_blob": "8b38e4942c684d12d0857e03c3ffd6bcb82177ac",
              "sha256": "2affacd24eed00ea9127883829283c49a10f23bc5e589bd42f6834f79530ad40"
            },
            "qualification": "QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING",
            "source": {
              "bytes": 3018,
              "git_blob": "2f83223eb780074ee8cacee6047fb16f8db62dd2",
              "sha256": "af5e27cabcff278c3630f12b656b60f00c7777c8270466438ad2f7d6f6669dc3"
            },
            "transport": {
              "envelope": {
                "content_field": "content",
                "encoding": "base64",
                "original_field": "object",
                "schema": "p196-original-lean-object-base64-v1"
              },
              "kind": "envelope",
              "pin": {
                "bytes": 207847,
                "git_blob": "b74be57348cbfac8e620a3d41a82e67ee4170076",
                "sha256": "cda84dccdfe79930200e6d46cf41f981e14333d7e91e130b156b721d72aabf4e"
              }
            }
          }
        ],
        "current_official_forward_binding": {
          "bytes": 13385,
          "git_blob": "1a87baaac283364646a629deaed459fb4295e204",
          "sha256": "b80d31f39c75a162e52da8c6a019868d0733d3c3c69c4eee61c849841494439f"
        },
        "historical_forward_qualification_preserved": true,
        "canonical_acceptance": false,
        "ledger_adoption": false
      },
      "custody_commit": "68eec7f0f75f69dc0e2d85c21e5921abac289349"
    },
    "transport": {
      "kind": "gzip",
      "pin": {
        "git_blob": "b376b93e541c1735d32fd1579e83bc43b7528bfc",
        "bytes": 13013,
        "sha256": "d24b1c9c368c18131ad7aed365a07495ebbea6aa3f72a43f4305b2675f20e638"
      },
      "retained_commit": "68eec7f0f75f69dc0e2d85c21e5921abac289349",
      "retained_path": "research/checkpoints/494839-fresh18-eleven-evidence-52132614268/objects/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean.gz",
      "bounded_decode_and_raw_identity_check_required_before_installation": true,
      "expected_raw_object": {
        "bytes": 40920,
        "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
        "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
      }
    },
    "original_execution": {
      "address_space_limit_bytes": 6442450944,
      "command": [
        "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
        "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
      ],
      "elapsed_seconds": 0.20549591099999986,
      "peak_rss_kib": 435416,
      "returncode": 0,
      "stderr": {
        "bytes": 0,
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "stdout": {
        "bytes": 247,
        "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
        "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
      },
      "system_seconds": 0.051970999999999996,
      "termination": null,
      "user_seconds": 0.147917,
      "wall_limit_seconds": 1200
    },
    "printed_axioms": [
      {
        "axioms": [
          "propext",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard"
      },
      {
        "axioms": [
          "propext",
          "Quot.sound"
        ],
        "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members"
      }
    ],
    "original_run": {
      "run_id": 52132614268,
      "job_id": 161202774733,
      "run_attempt": 1,
      "head_sha": "bb40d53f2cdfb2bd7a350d42ca49bc969c49dbea"
    }
  }
]''')

CORE97_ADDITIONAL_BATCHES = json.loads(r'''{
  "guard4": {
    "identity": {
      "run_id": 52154390542,
      "job_id": 161272573664,
      "run_attempt": 1,
      "head_sha": "f65e0d94057e94b089855a640183e38745634f94"
    },
    "selected_modules": [
      "P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards"
    ],
    "counts": {
      "subjects": 4,
      "invocations": 4,
      "pass": 3,
      "failed": 1,
      "blocked": 0,
      "accepted_prints": 14,
      "restored_originals": 25
    },
    "result_schema": "p196-phase53-actual-guards-four-source-verification-result-v1"
  },
  "small11": {
    "identity": {
      "run_id": 52132614268,
      "job_id": 161202774733,
      "run_attempt": 1,
      "head_sha": "bb40d53f2cdfb2bd7a350d42ca49bc969c49dbea"
    },
    "selected_modules": [
      "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards"
    ],
    "counts": {
      "subjects": 11,
      "invocations": 4,
      "pass": 3,
      "failed": 1,
      "blocked": 7,
      "accepted_prints": 8,
      "restored_originals": 31
    },
    "result_schema": "p196-fresh18-eleven-source-verification-result-v1"
  }
}''')

CORE97_CURRENT_RECENT_SELECTION = json.loads(r'''{
  "historical_api_modules": [
    "P196.W20ScalarT240.PrefixTreeUnion",
    "P196.W20ScalarT240.PrefixTreeForest",
    "P196.W20ScalarT240.Terminal22Selected16Live118ObstructionFinite",
    "P196.W20ScalarT240.Terminal22Selected16Live118ObstructionActual",
    "P196.W20ScalarT240.ActualPrefixForward"
  ],
  "current_modules": [
    "P196.W20ScalarT240.PrefixTreeUnion",
    "P196.W20ScalarT240.PrefixTreeForest",
    "P196.W20ScalarT240.ActualPrefixForward",
    "P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards",
    "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards"
  ],
  "metadata_only_modules": [
    "P196.W20ScalarT240.Terminal22Selected16Live118ObstructionFinite",
    "P196.W20ScalarT240.Terminal22Selected16Live118ObstructionActual"
  ],
  "metadata_only_rows": [
    {
      "module": "P196.W20ScalarT240.Terminal22Selected16Live118ObstructionFinite",
      "source": {
        "bytes": 1807,
        "git_blob": "c6935d7775701a0c28316de4dc1281d5544c1f39",
        "sha256": "0069b0d3c75da22314d3ae854fdac409d5b3015af619651c9c9b63008eb7055b"
      },
      "object": {
        "bytes": 45368,
        "git_blob": "b6ea72e18f4bc565413dd2ec8fd2da548a511886",
        "sha256": "ae1f7f7e47cc22442cde478ce094b80bb89661d99cb2606f1336120a19d31cd6"
      },
      "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
      "transport": {
        "kind": "gzip",
        "pin": {
          "git_blob": "2eb9df2189db792ddb64b25a124c7782e9f88bcc",
          "bytes": 14353,
          "sha256": "29a579212647f7dca36e854e59aad48805aa2572c3a9014617f6024574ec555e"
        },
        "retained_commit": "53371b22538f6666d9173680309cbe84716aa829",
        "retained_path": "research/checkpoints/494839-live118-obstruction-two-evidence-52115208889/objects/P196/W20ScalarT240/Terminal22Selected16Live118ObstructionFinite.olean.gz"
      },
      "original_execution": {
        "address_space_limit_bytes": 6442450944,
        "command": [
          "/home/runner/work/_temp/p196-live118-obstruction-two-source-work/toolchain/lean-4.19.0-linux/bin/lean",
          "-j1",
          "-o",
          "/home/runner/work/_temp/p196-live118-obstruction-two-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Live118ObstructionFinite.olean",
          "P196/W20ScalarT240/Terminal22Selected16Live118ObstructionFinite.lean"
        ],
        "elapsed_seconds": 1.0067007689999912,
        "peak_rss_kib": 535700,
        "returncode": 0,
        "stderr": {
          "bytes": 0,
          "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
          "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        },
        "stdout": {
          "bytes": 410,
          "git_blob": "e3d561c01d6a8fed1685a6e00e7cab83153dac3e",
          "sha256": "5c771eda1c2681e7a6e0f272ca9dfab417d1b4a3fcf4bcf85ad760ab51cced3c"
        },
        "system_seconds": 0.056873,
        "termination": null,
        "user_seconds": 0.91696,
        "wall_limit_seconds": 1200
      },
      "printed_axioms": [
        {
          "declaration": "W20ScalarT240.Terminal22Selected16Live118Obstruction.two_steps_force18",
          "axioms": []
        },
        {
          "declaration": "W20ScalarT240.Terminal22Selected16Live118Obstruction.next_force8",
          "axioms": []
        },
        {
          "declaration": "W20ScalarT240.Terminal22Selected16Live118Obstruction.eight_cannot_next1",
          "axioms": []
        },
        {
          "declaration": "W20ScalarT240.Terminal22Selected16Live118Obstruction.no_four_step_profile",
          "axioms": []
        }
      ],
      "original_run": {
        "run_id": 52115208889,
        "job_id": 161147108029,
        "run_attempt": 1,
        "head_sha": "c0d2140957867355ea5729088c36e541278be14c",
        "branch": "ci/494839-live118-obstruction-two-source-verification",
        "workflow_id": 470347298
      },
      "source_result": {
        "git_blob": "4d3ac46318b8999b1fa029c740f25e9449869a08",
        "bytes": 67474,
        "sha256": "2bce47b13bfe17fa37a7315f11ea952ef25213fda356ccc014cf6426681e4dc4"
      },
      "source_authentication": {
        "git_blob": "d6ac4df39016fef45f51f69df4410795d7a43b8a",
        "bytes": 40968,
        "sha256": "d5dd9a855484fb94be61904615e8b309083a37c85f6fcf8bb9fe21a2bca2e73b"
      },
      "inherited_forward_qualification": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
      "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL"
    },
    {
      "module": "P196.W20ScalarT240.Terminal22Selected16Live118ObstructionActual",
      "source": {
        "bytes": 4535,
        "git_blob": "13f64a605c8204ca1e392a0d769214969933967f",
        "sha256": "13578dfcbdd74a7ac8fce308717080a74315cc8a44dbfed1d51901ccbcb079f4"
      },
      "object": {
        "bytes": 184688,
        "git_blob": "998d505ecf4eeedaeeec1b746db4f11ca4766e06",
        "sha256": "7f4cf85ece6b3f3e1511dfa1149687ed5f5f5d545f92ac821d58c61e01c6f087"
      },
      "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
      "transport": {
        "kind": "gzip",
        "pin": {
          "git_blob": "02490ecbd5c22a5bce32b73b046cc37e2d479655",
          "bytes": 62047,
          "sha256": "7ba2f7290c15d04fd3070139431adcd56e293745e948e5c818dfb3bfa1f03a75"
        },
        "retained_commit": "53371b22538f6666d9173680309cbe84716aa829",
        "retained_path": "research/checkpoints/494839-live118-obstruction-two-evidence-52115208889/objects/P196/W20ScalarT240/Terminal22Selected16Live118ObstructionActual.olean.gz"
      },
      "original_execution": {
        "address_space_limit_bytes": 6442450944,
        "command": [
          "/home/runner/work/_temp/p196-live118-obstruction-two-source-work/toolchain/lean-4.19.0-linux/bin/lean",
          "-j1",
          "-o",
          "/home/runner/work/_temp/p196-live118-obstruction-two-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Live118ObstructionActual.olean",
          "P196/W20ScalarT240/Terminal22Selected16Live118ObstructionActual.lean"
        ],
        "elapsed_seconds": 0.45525516099999663,
        "peak_rss_kib": 442800,
        "returncode": 0,
        "stderr": {
          "bytes": 0,
          "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
          "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        },
        "stdout": {
          "bytes": 269,
          "git_blob": "19bff51d3f0723d6e8dda5ec7af0057c88f30b96",
          "sha256": "a472b66ca869646a2265e979bdbc2fc4912ea0b06de8628c5ad92fde6421bb1c"
        },
        "system_seconds": 0.039085,
        "termination": null,
        "user_seconds": 0.36880999999999997,
        "wall_limit_seconds": 1200
      },
      "printed_axioms": [
        {
          "declaration": "W20ScalarT240.Terminal22Selected16Live118Obstruction.caps_step",
          "axioms": [
            "propext",
            "Classical.choice",
            "Quot.sound"
          ]
        },
        {
          "declaration": "W20ScalarT240.Terminal22Selected16Live118Obstruction.caps_profile54_58_excluded",
          "axioms": [
            "propext",
            "Classical.choice",
            "Quot.sound"
          ]
        }
      ],
      "original_run": {
        "run_id": 52115208889,
        "job_id": 161147108029,
        "run_attempt": 1,
        "head_sha": "c0d2140957867355ea5729088c36e541278be14c",
        "branch": "ci/494839-live118-obstruction-two-source-verification",
        "workflow_id": 470347298
      },
      "source_result": {
        "git_blob": "4d3ac46318b8999b1fa029c740f25e9449869a08",
        "bytes": 67474,
        "sha256": "2bce47b13bfe17fa37a7315f11ea952ef25213fda356ccc014cf6426681e4dc4"
      },
      "source_authentication": {
        "git_blob": "d6ac4df39016fef45f51f69df4410795d7a43b8a",
        "bytes": 40968,
        "sha256": "d5dd9a855484fb94be61904615e8b309083a37c85f6fcf8bb9fe21a2bca2e73b"
      },
      "inherited_forward_qualification": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
      "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL"
    }
  ],
  "metadata_only_rows_never_restored": true
}''')


# Current finite36 additions; historical interfaces above remain byte-exact.
FINITE97_EXPECTED_ORIGINAL_ROWS = [
    {
        "module": "P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards",
        "source": {
            "git_blob": "54a0d2fcde031876937696a7524349d4eb8a1d3b",
            "bytes": 7806,
            "sha256": "6e13a86ac2b3a0b0a0f1d5b927370d0953a94509bc03cfd7ed50ca3316d39791"
        },
        "object": {
            "bytes": 605736,
            "git_blob": "de966bd63210846b98591fffbb167b232592bb81",
            "sha256": "061183139ff0d6aaa95b342ba13b10eab879c8b23dbb14ff3ebe9ff6bea9b390"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-phase53-actual-guards-four-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-phase53-actual-guards-four-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Phase53ActualCarryGuards.olean",
                "P196/W20ScalarT240/Terminal22Selected16Phase53ActualCarryGuards.lean"
            ],
            "elapsed_seconds": 1.257501872000006,
            "peak_rss_kib": 454756,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 1099,
                "git_blob": "749e24f9575a823c0e7ad15c196e33e70dcb05a4",
                "sha256": "5e9181d0437188a00daaa42fca86ff31e0a91f2693d9aac1632691c4253558da"
            },
            "system_seconds": 0.034989,
            "termination": None,
            "user_seconds": 1.213643,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [
            {
                "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_depth3Of5_eq",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_history_at_base",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.history_guards",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_sourceInlet53B",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_history55B",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_history56B",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.nine_nine_inlet",
                "axioms": [
                    "propext",
                    "Quot.sound"
                ]
            },
            {
                "declaration": "W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards.caps_nine_nine_inlet",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "original_run": {
            "run_id": 52154390542,
            "job_id": 161272573664,
            "attempt": 1,
            "head": "f65e0d94057e94b089855a640183e38745634f94"
        },
        "source_result": {
            "git_blob": "6ed2d09046a5b705150069a7cd6df2d1ae568864",
            "bytes": 70367,
            "sha256": "dcca9b5a64f77820bca72b053672e7c5a7c917a356ae9427b4e80d8939f70495"
        },
        "source_authentication": {
            "git_blob": "5ae0fcfd4c1b06d7ee4efd3c8837b73b51415ba3",
            "bytes": 85265,
            "sha256": "0541598644218f574800d219eedb66d6373a794557ec470a11c7910b4f109615"
        },
        "object_locators": {
            "git_blob": "96c4422d53c09e04e89572792cd9f6eaf6232f90",
            "bytes": 16271,
            "sha256": "f040a2f8937ffa20b511053a7df3fb0d72b29695722411f1a20330edc9900afb"
        },
        "original_envelope": {
            "git_blob": "a76bab9aa97b2ea56461cbe7fa91c5c8dd03f8ab",
            "bytes": 270345,
            "sha256": "f1aae59f234cb9ad4fe650a46dd5ccdc49fee039d6d10da9c6e857627fb80452"
        },
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "6bf28ad7496dbfc33f3054518aa788ae716a274f",
                "bytes": 201371,
                "sha256": "20a43f70be46f0b4266d1602740cf7c2ed744c08df1222d9a17447afe58be0a8"
            },
            "retained_path": "research/checkpoints/494839-phase53-actual-guards-four-source-verification/originals/52154390542/subjects/P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards/ORIGINAL.olean.gz",
            "retained_commit": "4291bf33fc4ea0a08b1c3cb86ca434f690105555",
            "custody_status": "COMPLETE_COMMITTED_COMPRESSED_READBACK_PUBLICATION_PENDING",
            "bounded_decode_and_raw_identity_check_required_before_installation": True,
            "expected_raw_object": {
                "bytes": 605736,
                "git_blob": "de966bd63210846b98591fffbb167b232592bb81",
                "sha256": "061183139ff0d6aaa95b342ba13b10eab879c8b23dbb14ff3ebe9ff6bea9b390"
            }
        },
        "custody_handoff": {
            "git_blob": "f382e3989d4a6dd8a69a35a9034bdc5dc7e100fb",
            "bytes": 7136,
            "sha256": "1156ce8f08489a3e0e93660569dc20917b8633c927f1b65b0612f5e1fdb56c11"
        },
        "committed_readback": {
            "git_blob": "c914a74022f9564799feb9da7a93e3fa0783181d",
            "bytes": 40333,
            "sha256": "23665bee9ea486688225a7c30949ddd98a8184d1bc992f785476e2b2bc1c1dcb"
        },
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL",
        "raw_identity_verified": False,
        "installed": False,
        "canonical_acceptance": False,
        "ledger_adoption": False
    },
    {
        "module": "P196.W20ScalarT240.ActualPrefixForward",
        "source": {
            "bytes": 3329,
            "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
            "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
        },
        "object": {
            "bytes": 106968,
            "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
            "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "71f47a835ed6d1d56b0e7b5afe0e34208776e577",
                "bytes": 35169,
                "sha256": "edb372d2e55701eac14cd98dbbc4ab46f776bf6a81069d71e5dfe326d3e31e70"
            },
            "retained_commit": "019b571c08ced74ccfb68226c1c7609d0ec007f7",
            "retained_path": "research/checkpoints/494839-actual-prefix-forward-official-evidence-52121440808/objects/P196/W20ScalarT240/ActualPrefixForward.olean.gz"
        },
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-actual-prefix-forward-official-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-actual-prefix-forward-official-source-work/new-lib/P196/W20ScalarT240/ActualPrefixForward.olean",
                "P196/W20ScalarT240/ActualPrefixForward.lean"
            ],
            "elapsed_seconds": 0.4555065830000018,
            "peak_rss_kib": 440376,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 313,
                "git_blob": "5d9bb3538fab7a9000771b26163ddbfc9ffea8cc",
                "sha256": "7753def24111dc65341af5f0c12a5296290076a845d951dbf30d84c37ec913e1"
            },
            "system_seconds": 0.061128999999999996,
            "termination": None,
            "user_seconds": 0.354749,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [
            {
                "declaration": "W20ScalarT240.ActualPrefixForward.partial_edge_forward",
                "axioms": [
                    "propext"
                ]
            },
            {
                "declaration": "W20ScalarT240.ActualPrefixForward.caps_forward_prefix",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "declaration": "W20ScalarT240.ActualPrefixForward.caps_forward_mem",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "original_run": {
            "run_id": 52121440808,
            "job_id": 161167014237,
            "run_attempt": 1,
            "head_sha": "7ed97f6b38a2575b8ae167c0fed316e3dc08b4e4",
            "head_branch": "ci/494839-actual-prefix-forward-official-verification",
            "workflow_id": 470397949,
            "created_at": "2026-12-27T14:16:59Z",
            "run_started_at": "2026-12-27T14:16:59Z"
        },
        "source_result": {
            "git_blob": "cfcf6e065e6f2343e1675a8587bd307708be71ff",
            "bytes": 64383,
            "sha256": "c93d748521485dca4243254d1d152beb10802bc3ccadc42b7541be47e1296516"
        },
        "source_authentication": {
            "git_blob": "ce5183424a9841feb2218ee2abfb7fcd411dfc4e",
            "bytes": 63802,
            "sha256": "9ba66d3cc376eab40b0c0638cec710972bc0a7039ba55a315f545442bc6b2753"
        },
        "original_custody": {
            "git_blob": "5e2255b5bf87dee72b1bfa58bf6a177f6fc916f6",
            "bytes": 4699,
            "sha256": "a8dcc10b579eb53562c71a0bcd06cab5dcfe6cad8b03845d53132035d535b34b"
        },
        "historical_object_match": {
            "automatic_downstream_adoption": False,
            "canonical_acceptance": False,
            "downstream_recompiles": 0,
            "downstream_reuse_decision": "PENDING_ORIGINAL_CUSTODY_AND_ROOT_BINDING",
            "historical_execution": {
                "bytes": 1120,
                "git_blob": "b40943ea3e4cceabbc599ed846231589e710cc37",
                "sha256": "329cd3def2867fd7ad8b8de4c353c854cd28669499c0ebf78b437d70a845cfe6"
            },
            "historical_raw_object": {
                "bytes": 106968,
                "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
                "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
            },
            "ledger_changed": False,
            "module": "P196.W20ScalarT240.ActualPrefixForward",
            "new_official_process": {
                "address_space_limit_bytes": 6442450944,
                "command": [
                    "/home/runner/work/_temp/p196-actual-prefix-forward-official-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                    "-j1",
                    "-o",
                    "/home/runner/work/_temp/p196-actual-prefix-forward-official-source-work/new-lib/P196/W20ScalarT240/ActualPrefixForward.olean",
                    "P196/W20ScalarT240/ActualPrefixForward.lean"
                ],
                "elapsed_seconds": 0.4555065830000018,
                "peak_rss_kib": 440376,
                "returncode": 0,
                "stderr": {
                    "bytes": 0,
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                },
                "stdout": {
                    "bytes": 313,
                    "git_blob": "5d9bb3538fab7a9000771b26163ddbfc9ffea8cc",
                    "sha256": "7753def24111dc65341af5f0c12a5296290076a845d951dbf30d84c37ec913e1"
                },
                "system_seconds": 0.061128999999999996,
                "termination": None,
                "user_seconds": 0.354749,
                "wall_limit_seconds": 1200
            },
            "new_official_raw_object": {
                "bytes": 106968,
                "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
                "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
            },
            "official_producer_authenticated": True,
            "printed_axioms": [
                {
                    "axioms": [
                        "propext"
                    ],
                    "declaration": "W20ScalarT240.ActualPrefixForward.partial_edge_forward"
                },
                {
                    "axioms": [
                        "propext",
                        "Classical.choice",
                        "Quot.sound"
                    ],
                    "declaration": "W20ScalarT240.ActualPrefixForward.caps_forward_prefix"
                },
                {
                    "axioms": [
                        "propext",
                        "Classical.choice",
                        "Quot.sound"
                    ],
                    "declaration": "W20ScalarT240.ActualPrefixForward.caps_forward_mem"
                }
            ],
            "producer_gap_resolved_for_identical_bytes": True,
            "schema": "p196-forward-official-original-object-comparison-v1",
            "source": {
                "bytes": 3329,
                "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
                "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
            },
            "status": "MATCH"
        },
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL",
        "automatic_downstream_adoption": False,
        "canonical_acceptance": False,
        "ledger_adoption": False
    },
    {
        "module": "P196.W20ScalarT240.LatePrefixTransport",
        "source": {
            "bytes": 4374,
            "git_blob": "38c226ac2c25589206660c9cc8fd6ff851f64afc",
            "sha256": "dd36e4b6b28f98efd501ec3bb6993d5f5a6b60b52f08a2feb2c32b2198229513"
        },
        "object": {
            "bytes": 550992,
            "git_blob": "4a59f8f2ed50ffe5df82e585dc85e70cd0a3623b",
            "sha256": "50546e2566de4440001149ded6f0906e278d1c9acd745c9e37882f8482e4462a"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "f1ff961ea8270ed85121475fb41e6a15dea9fda0",
                "bytes": 183456,
                "sha256": "da4e6b73ad274ffb926d1292bc9c7a8c5572d3f15830a5008d46aa442a09fbfb"
            },
            "retained_commit": "6787e27de0832c0ba3cc57e582d625508d43e40c",
            "retained_path": "research/checkpoints/494839-late-prefix-transport-evidence-52103274600/objects/P196/W20ScalarT240/LatePrefixTransport.olean.gz"
        },
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-late-prefix-transport-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-late-prefix-transport-source-work/new-lib/P196/W20ScalarT240/LatePrefixTransport.olean",
                "P196/W20ScalarT240/LatePrefixTransport.lean"
            ],
            "elapsed_seconds": 1.207038377999993,
            "peak_rss_kib": 460876,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 361,
                "git_blob": "423940f280ec69f0ba46ebbb9e6c6376ae3692a6",
                "sha256": "6a9697f59b0e6d90833689901de0eb867995dc55bca3626c55c601e1638a7c0e"
            },
            "system_seconds": 0.060030999999999994,
            "termination": None,
            "user_seconds": 1.145605,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_partial_edge"
            },
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_guarded_forward_mem"
            },
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.LatePrefixTransport.caps_late_head_guard"
            }
        ],
        "original_run": {
            "run_id": 52103274600,
            "job_id": 161108968629,
            "run_attempt": 1,
            "head_sha": "947407d754862e11c1691747373ed4d419424300",
            "branch": "ci/494839-late-prefix-transport-source-verification",
            "workflow_id": 470250094
        },
        "source_result": {
            "git_blob": "299a79299e199c68e1a755a58258d339787b0f19",
            "bytes": 54983,
            "sha256": "ce9b1585b225764abebc62414ebeb56fbabf979042966758d5b2eb95fce148e7"
        },
        "source_authentication": {
            "git_blob": "573e9ac56be6e05fa8a466da1348c73b15155e7f",
            "bytes": 14442,
            "sha256": "8596e05c589e7eb2dfccf52a0d729b1b8011a5c90b2ecb892100e29360635611"
        }
    },
    {
        "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
        "source": {
            "git_blob": "7d2e535afe77d2cd69b030b6b8372c4aacd11356",
            "bytes": 2328,
            "sha256": "e0854269c4a0f82f20c98d917e699b6f8da18091f25feda1ad8079d12efeb3ed"
        },
        "object": {
            "git_blob": "499c53b50ce0a67c6e167e6e979806d573812ab8",
            "bytes": 54256,
            "sha256": "216a8dfde0f280e49801fef5f6adca5ad48ce1372266bb3c330373032a222f6f"
        },
        "qualification": "QUALIFIED_LOCAL_PASS",
        "transport": {
            "kind": "envelope",
            "pin": {
                "git_blob": "cd86fa166a7b1ac155bec214c8c4a9f4a337e1fb",
                "bytes": 73184,
                "sha256": "32706c4a811193625d2bfec7a3f45b865453ed669bb5f34deeaf75347d6b2796"
            },
            "envelope": {
                "schema": "p196-qualified-original-object-base64-v1",
                "encoding": "base64",
                "content_field": "content",
                "original_field": "object"
            }
        }
    },
    {
        "module": "P196.W20ScalarT240.PrefixTreeMembership",
        "source": {
            "git_blob": "2f83223eb780074ee8cacee6047fb16f8db62dd2",
            "bytes": 3018,
            "sha256": "af5e27cabcff278c3630f12b656b60f00c7777c8270466438ad2f7d6f6669dc3"
        },
        "object": {
            "git_blob": "8b38e4942c684d12d0857e03c3ffd6bcb82177ac",
            "bytes": 155312,
            "sha256": "2affacd24eed00ea9127883829283c49a10f23bc5e589bd42f6834f79530ad40"
        },
        "qualification": "QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING",
        "transport": {
            "kind": "envelope",
            "pin": {
                "git_blob": "b74be57348cbfac8e620a3d41a82e67ee4170076",
                "bytes": 207847,
                "sha256": "cda84dccdfe79930200e6d46cf41f981e14333d7e91e130b156b721d72aabf4e"
            },
            "envelope": {
                "schema": "p196-original-lean-object-base64-v1",
                "encoding": "base64",
                "content_field": "content",
                "original_field": "object"
            }
        }
    },
    {
        "module": "P196.W20ScalarT240.PrefixTreeUnion",
        "source": {
            "bytes": 2863,
            "git_blob": "0f25b865367e8b2d4ddc31a7e3e6f70ccfcad3fe",
            "sha256": "6b57f8b6d9ca0fc995cb159b1fbbbe442954c8ac3d72f6ec9e972729e8330c35"
        },
        "object": {
            "bytes": 70120,
            "git_blob": "d6d3a8b1b0326a2e25aedf633956d08333afa81b",
            "sha256": "2b8549add9a5ac0e6984f7c4e1c8544bf3ddf92d56cb2e4499274f83437699e2"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-generic-forest-seven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-generic-forest-seven-source-work/new-lib/P196/W20ScalarT240/PrefixTreeUnion.olean",
                "P196/W20ScalarT240/PrefixTreeUnion.lean"
            ],
            "elapsed_seconds": 0.25446621700000094,
            "peak_rss_kib": 438416,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 118,
                "git_blob": "c13c375472e0d6cbc31093c5ed1393f60a3d8306",
                "sha256": "55c07e8cf35c9a87721053ea65db942b93c6327d2c3b0d6a12d28becbd363282"
            },
            "system_seconds": 0.038138,
            "termination": None,
            "user_seconds": 0.206751,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.PrefixTreeUnion.caps_pair_tree_forward_mem"
            }
        ],
        "original_toolchain": {
            "asset_id": 250981932,
            "authentication": "official GitHub immutable asset ID and HTTPS release transport",
            "bytes": 343842845,
            "decompression": {
                "address_space_limit_bytes": 2147483648,
                "command": [
                    "zstd",
                    "-d",
                    "--no-progress",
                    "-o",
                    "/home/runner/work/_temp/p196-generic-forest-seven-source-work/official-lean.tar",
                    "/home/runner/work/_temp/p196-generic-forest-seven-source-work/official-lean-4.19.0.tar.zst"
                ],
                "elapsed_seconds": 2.1600594669999964,
                "peak_rss_kib": 39012,
                "returncode": 0,
                "stderr": {
                    "bytes": 110,
                    "git_blob": "913aebc1fb516a8327ee7b786aab299699e1cb19",
                    "sha256": "fcbc7f66e344a5ee62e61ceebd6a27751d8105bc21579430f2cb8d4cc4824dee"
                },
                "stdout": {
                    "bytes": 0,
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                },
                "system_seconds": 0.722945,
                "termination": None,
                "user_seconds": 2.132386,
                "wall_limit_seconds": 300
            },
            "executable": {
                "bytes": 8880,
                "git_blob": "1d71eb1937c09bbb698499dfa83dc5cdd5900c7d",
                "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
            },
            "historical_research_dependencies_reauthenticated_as_compiled": False,
            "observed_archive_sha256": "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
            "unpacked_bytes": 1672908404,
            "unpacked_members": 5066,
            "upstream_asset_digest": None,
            "url": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
            "version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n",
            "version_process": {
                "address_space_limit_bytes": 2147483648,
                "command": [
                    "/home/runner/work/_temp/p196-generic-forest-seven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                    "--version"
                ],
                "elapsed_seconds": 0.05338748199999088,
                "peak_rss_kib": 66272,
                "returncode": 0,
                "stderr": {
                    "bytes": 0,
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                },
                "stdout": {
                    "bytes": 78,
                    "git_blob": "507e58dc270fb40a999f3a0a9f2245cc58f7fa19",
                    "sha256": "5362a246ce2545424db10a77de8fd4694f4cf8b0170dfd43fa727acf7f7f259b"
                },
                "system_seconds": 0.006944,
                "termination": None,
                "user_seconds": 0.022816,
                "wall_limit_seconds": 30
            }
        },
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "45ace289bae03ef852d178908766a0326531bb0d",
                "bytes": 23168,
                "sha256": "78cecb33041040cf4d8026d9a4fe5860ee07eddd91027cfc9da6ef0a971c9f53"
            },
            "retained_path": "research/checkpoints/494839-generic-forest-seven-evidence-52047547982/objects/P196.W20ScalarT240.PrefixTreeUnion/ORIGINAL_OBJECT.gzip",
            "bounded_decode_and_raw_identity_check_required_before_installation": True,
            "expected_raw_object": {
                "bytes": 70120,
                "git_blob": "d6d3a8b1b0326a2e25aedf633956d08333afa81b",
                "sha256": "2b8549add9a5ac0e6984f7c4e1c8544bf3ddf92d56cb2e4499274f83437699e2"
            },
            "retained_commit": "f1c8aba1528a3858741e8bf87dfe6b3e7a3e6944"
        },
        "custody_reference": "research/494839-generic-forest-seven-evidence-52047547982",
        "result": {
            "git_blob": "befc0a8b9536494fdbdb33f8e8788c26db084801",
            "bytes": 89857,
            "sha256": "580f3067e616822b2dc81b0eeb27139dea18712bac9155351872579e846a421a"
        },
        "authentication": {
            "git_blob": "8165caa57d383d562bbc95e48826460b963d56ca",
            "bytes": 72019,
            "sha256": "c7c3fdb6ba3888147cb5599e73558a586e904509ea97b4fe8773b1b5d4569131"
        },
        "object_locators": {
            "git_blob": "fbf794280247991bcba24a9cb227aa0508f56c52",
            "bytes": 37435,
            "sha256": "ad703c00b5c1f930c148b3a7f2ae2b8546f8c5ab70bb4f4c25ca855d0810475f"
        },
        "publication": {
            "git_blob": "8b776c17a48331c49172912694baa7164c373205",
            "bytes": 4684,
            "sha256": "df236e07f8cdda879197d513214f6b34164726b496b122aac2f37dd81ff60a29"
        },
        "raw_verification": "PENDING_BEFORE_INSTALL",
        "historical_qualified_forward_preserved": {
            "basis_record": {
                "module": "P196.W20ScalarT240.ActualPrefixForward",
                "object": {
                    "bytes": 106968,
                    "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
                    "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
                },
                "qualification": "ORIGINAL_QUALIFIED_PASS",
                "source": {
                    "bytes": 3329,
                    "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
                    "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
                },
                "transport": {
                    "envelope": {
                        "content_field": "content",
                        "encoding": "base64",
                        "original_field": "object",
                        "schema": "p196-qualified-new-forward-object-original-bytes-v1"
                    },
                    "kind": "envelope",
                    "pin": {
                        "bytes": 143790,
                        "git_blob": "0e3fbb37172c0a950adf2278b422a8241304160a",
                        "sha256": "2a562cfb116751c34d071424cfdf14e5d23dfa4f749c952607a89d2efa7d816d"
                    }
                }
            },
            "canonical_acceptance": False,
            "envelope": {
                "bytes": 143790,
                "git_blob": "0e3fbb37172c0a950adf2278b422a8241304160a",
                "sha256": "2a562cfb116751c34d071424cfdf14e5d23dfa4f749c952607a89d2efa7d816d"
            },
            "execution": {
                "bytes": 1120,
                "git_blob": "b40943ea3e4cceabbc599ed846231589e710cc37",
                "sha256": "329cd3def2867fd7ad8b8de4c353c854cd28669499c0ebf78b437d70a845cfe6"
            },
            "ledger_adoption": False,
            "module": "P196.W20ScalarT240.ActualPrefixForward",
            "object": {
                "bytes": 106968,
                "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
                "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
            },
            "official_acceptance": False,
            "old_proof_replays": 0,
            "old_source_compiles": 0,
            "original_process": {
                "attempt": "attempt03",
                "bounds": {
                    "address_space_bytes": 6442450944,
                    "seconds": 1200,
                    "threads": 1
                },
                "elapsed_seconds": 0.7277872729973751,
                "exit_code": 0,
                "log": {
                    "bytes": 313,
                    "git_blob": "5d9bb3538fab7a9000771b26163ddbfc9ffea8cc",
                    "sha256": "7753def24111dc65341af5f0c12a5296290076a845d951dbf30d84c37ec913e1"
                },
                "object": {
                    "bytes": 106968,
                    "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
                    "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
                },
                "object_adoption": False,
                "official_native_acceptance": False,
                "old_proof_compiles": 0,
                "old_proof_replays": 0,
                "peak_rss_kib": 434828,
                "runtime_provenance": "qualified reported Lean4.19; full distribution not authenticated",
                "schema": "p196-new-actual-forward-proof-qualified-local-diagnostic-v1",
                "source": {
                    "bytes": 3329,
                    "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
                    "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
                },
                "source_unchanged": True,
                "subject": "P196/W20ScalarT240/ActualPrefixForward.lean"
            },
            "original_status": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
            "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL",
            "source": {
                "bytes": 3329,
                "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
                "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
            }
        },
        "canonical_acceptance": False,
        "ledger_adoption": False
    },
    {
        "module": "P196.W20ScalarT240.PrefixTreeForest",
        "source": {
            "bytes": 4494,
            "git_blob": "2ec31051e51a7ab287a3d417fe5e7216b0aa1b38",
            "sha256": "c848a154671a94ec8667cb2f1e5f727e62c4863cff2357435baeeac48fd2f011"
        },
        "object": {
            "bytes": 140648,
            "git_blob": "3d59fb36c37fa954759ecec577f0f6cd48b0f7eb",
            "sha256": "ec7013579d93fe15c815534e0f76204bdc82f76e2286009e90b40c9ff0340354"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-generic-forest-seven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-generic-forest-seven-source-work/new-lib/P196/W20ScalarT240/PrefixTreeForest.olean",
                "P196/W20ScalarT240/PrefixTreeForest.lean"
            ],
            "elapsed_seconds": 0.35502543600000536,
            "peak_rss_kib": 441472,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 518,
                "git_blob": "119e3e2e8ca5e33c8ba3c4567ed939d43c59563f",
                "sha256": "a4de480f67f3d5442eb750048984cc497634e687b31aebc81519472cea6b4ca1"
            },
            "system_seconds": 0.049947,
            "termination": None,
            "user_seconds": 0.271712,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [
            {
                "axioms": [
                    "propext"
                ],
                "declaration": "W20ScalarT240.PrefixTreeForest.forest_contains_mem"
            },
            {
                "axioms": [],
                "declaration": "W20ScalarT240.PrefixTreeForest.from_tree_step"
            },
            {
                "axioms": [],
                "declaration": "W20ScalarT240.PrefixTreeForest.from_pair_step"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.PrefixTreeForest.extend_right"
            },
            {
                "axioms": [
                    "propext"
                ],
                "declaration": "W20ScalarT240.PrefixTreeForest.append_sources"
            },
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.PrefixTreeForest.caps_forest_forward_mem"
            }
        ],
        "original_toolchain": {
            "asset_id": 250981932,
            "authentication": "official GitHub immutable asset ID and HTTPS release transport",
            "bytes": 343842845,
            "decompression": {
                "address_space_limit_bytes": 2147483648,
                "command": [
                    "zstd",
                    "-d",
                    "--no-progress",
                    "-o",
                    "/home/runner/work/_temp/p196-generic-forest-seven-source-work/official-lean.tar",
                    "/home/runner/work/_temp/p196-generic-forest-seven-source-work/official-lean-4.19.0.tar.zst"
                ],
                "elapsed_seconds": 2.1600594669999964,
                "peak_rss_kib": 39012,
                "returncode": 0,
                "stderr": {
                    "bytes": 110,
                    "git_blob": "913aebc1fb516a8327ee7b786aab299699e1cb19",
                    "sha256": "fcbc7f66e344a5ee62e61ceebd6a27751d8105bc21579430f2cb8d4cc4824dee"
                },
                "stdout": {
                    "bytes": 0,
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                },
                "system_seconds": 0.722945,
                "termination": None,
                "user_seconds": 2.132386,
                "wall_limit_seconds": 300
            },
            "executable": {
                "bytes": 8880,
                "git_blob": "1d71eb1937c09bbb698499dfa83dc5cdd5900c7d",
                "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
            },
            "historical_research_dependencies_reauthenticated_as_compiled": False,
            "observed_archive_sha256": "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
            "unpacked_bytes": 1672908404,
            "unpacked_members": 5066,
            "upstream_asset_digest": None,
            "url": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
            "version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n",
            "version_process": {
                "address_space_limit_bytes": 2147483648,
                "command": [
                    "/home/runner/work/_temp/p196-generic-forest-seven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                    "--version"
                ],
                "elapsed_seconds": 0.05338748199999088,
                "peak_rss_kib": 66272,
                "returncode": 0,
                "stderr": {
                    "bytes": 0,
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                },
                "stdout": {
                    "bytes": 78,
                    "git_blob": "507e58dc270fb40a999f3a0a9f2245cc58f7fa19",
                    "sha256": "5362a246ce2545424db10a77de8fd4694f4cf8b0170dfd43fa727acf7f7f259b"
                },
                "system_seconds": 0.006944,
                "termination": None,
                "user_seconds": 0.022816,
                "wall_limit_seconds": 30
            }
        },
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "5db78354bbb2242354f84ae381ebd4d4421107cf",
                "bytes": 45172,
                "sha256": "213f7ae70aa5aecea9ef14a0f04c1db9da1a574a131bb794fc6bae3c5f5e9b7d"
            },
            "retained_path": "research/checkpoints/494839-generic-forest-seven-evidence-52047547982/objects/P196.W20ScalarT240.PrefixTreeForest/ORIGINAL_OBJECT.gzip",
            "bounded_decode_and_raw_identity_check_required_before_installation": True,
            "expected_raw_object": {
                "bytes": 140648,
                "git_blob": "3d59fb36c37fa954759ecec577f0f6cd48b0f7eb",
                "sha256": "ec7013579d93fe15c815534e0f76204bdc82f76e2286009e90b40c9ff0340354"
            },
            "retained_commit": "f1c8aba1528a3858741e8bf87dfe6b3e7a3e6944"
        },
        "custody_reference": "research/494839-generic-forest-seven-evidence-52047547982",
        "result": {
            "git_blob": "befc0a8b9536494fdbdb33f8e8788c26db084801",
            "bytes": 89857,
            "sha256": "580f3067e616822b2dc81b0eeb27139dea18712bac9155351872579e846a421a"
        },
        "authentication": {
            "git_blob": "8165caa57d383d562bbc95e48826460b963d56ca",
            "bytes": 72019,
            "sha256": "c7c3fdb6ba3888147cb5599e73558a586e904509ea97b4fe8773b1b5d4569131"
        },
        "object_locators": {
            "git_blob": "fbf794280247991bcba24a9cb227aa0508f56c52",
            "bytes": 37435,
            "sha256": "ad703c00b5c1f930c148b3a7f2ae2b8546f8c5ab70bb4f4c25ca855d0810475f"
        },
        "publication": {
            "git_blob": "8b776c17a48331c49172912694baa7164c373205",
            "bytes": 4684,
            "sha256": "df236e07f8cdda879197d513214f6b34164726b496b122aac2f37dd81ff60a29"
        },
        "raw_verification": "PENDING_BEFORE_INSTALL",
        "historical_qualified_forward_preserved": {
            "basis_record": {
                "module": "P196.W20ScalarT240.ActualPrefixForward",
                "object": {
                    "bytes": 106968,
                    "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
                    "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
                },
                "qualification": "ORIGINAL_QUALIFIED_PASS",
                "source": {
                    "bytes": 3329,
                    "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
                    "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
                },
                "transport": {
                    "envelope": {
                        "content_field": "content",
                        "encoding": "base64",
                        "original_field": "object",
                        "schema": "p196-qualified-new-forward-object-original-bytes-v1"
                    },
                    "kind": "envelope",
                    "pin": {
                        "bytes": 143790,
                        "git_blob": "0e3fbb37172c0a950adf2278b422a8241304160a",
                        "sha256": "2a562cfb116751c34d071424cfdf14e5d23dfa4f749c952607a89d2efa7d816d"
                    }
                }
            },
            "canonical_acceptance": False,
            "envelope": {
                "bytes": 143790,
                "git_blob": "0e3fbb37172c0a950adf2278b422a8241304160a",
                "sha256": "2a562cfb116751c34d071424cfdf14e5d23dfa4f749c952607a89d2efa7d816d"
            },
            "execution": {
                "bytes": 1120,
                "git_blob": "b40943ea3e4cceabbc599ed846231589e710cc37",
                "sha256": "329cd3def2867fd7ad8b8de4c353c854cd28669499c0ebf78b437d70a845cfe6"
            },
            "ledger_adoption": False,
            "module": "P196.W20ScalarT240.ActualPrefixForward",
            "object": {
                "bytes": 106968,
                "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
                "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
            },
            "official_acceptance": False,
            "old_proof_replays": 0,
            "old_source_compiles": 0,
            "original_process": {
                "attempt": "attempt03",
                "bounds": {
                    "address_space_bytes": 6442450944,
                    "seconds": 1200,
                    "threads": 1
                },
                "elapsed_seconds": 0.7277872729973751,
                "exit_code": 0,
                "log": {
                    "bytes": 313,
                    "git_blob": "5d9bb3538fab7a9000771b26163ddbfc9ffea8cc",
                    "sha256": "7753def24111dc65341af5f0c12a5296290076a845d951dbf30d84c37ec913e1"
                },
                "object": {
                    "bytes": 106968,
                    "git_blob": "a09de67042c0247097ca5cadc8100e98d8a7aec9",
                    "sha256": "19df889133b62d005bbd8751efa95ec9a83d2c35dfa4c06faaa03e7db67811e7"
                },
                "object_adoption": False,
                "official_native_acceptance": False,
                "old_proof_compiles": 0,
                "old_proof_replays": 0,
                "peak_rss_kib": 434828,
                "runtime_provenance": "qualified reported Lean4.19; full distribution not authenticated",
                "schema": "p196-new-actual-forward-proof-qualified-local-diagnostic-v1",
                "source": {
                    "bytes": 3329,
                    "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
                    "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
                },
                "source_unchanged": True,
                "subject": "P196/W20ScalarT240/ActualPrefixForward.lean"
            },
            "original_status": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
            "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL",
            "source": {
                "bytes": 3329,
                "git_blob": "833866648ac7576893da7d2960736e2f97e4bd41",
                "sha256": "1e5ae9cb640aafec06c432ef47e989a3483c7271fb0f829d3a065c6cc1aa4020"
            }
        },
        "canonical_acceptance": False,
        "ledger_adoption": False
    },
    {
        "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
        "source": {
            "bytes": 1353,
            "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
            "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
        },
        "object": {
            "bytes": 40920,
            "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
            "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "native_metadata_binding": {
            "git_blob": "27822c103c1be0f5bc7c35bc7fc9d32f2ca1f19c",
            "bytes": 40482,
            "sha256": "85601c482a69df9352c8ec7ad7254a7d423de4a098ca0292de0a6a1ae707e493"
        },
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_NEW_INSTALL",
        "full_retained_original_binding": {
            "result_row": {
                "axioms": [
                    {
                        "axioms": [
                            "propext",
                            "Quot.sound"
                        ],
                        "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard"
                    },
                    {
                        "axioms": [
                            "propext",
                            "Quot.sound"
                        ],
                        "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members"
                    }
                ],
                "execution": {
                    "address_space_limit_bytes": 6442450944,
                    "command": [
                        "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                        "-j1",
                        "-o",
                        "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
                        "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
                    ],
                    "elapsed_seconds": 0.20549591099999986,
                    "peak_rss_kib": 435416,
                    "returncode": 0,
                    "stderr": {
                        "bytes": 0,
                        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                    },
                    "stdout": {
                        "bytes": 247,
                        "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
                        "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
                    },
                    "system_seconds": 0.051970999999999996,
                    "termination": None,
                    "user_seconds": 0.147917,
                    "wall_limit_seconds": 1200
                },
                "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
                "object": {
                    "bytes": 40920,
                    "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
                    "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
                },
                "prior_status": "NOT_INVOKED",
                "retained_log_copies": [
                    {
                        "kind": "stdout",
                        "log_emitted": True,
                        "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
                        "part_byte_limit": 262144,
                        "part_pins": [
                            {
                                "bytes": 247,
                                "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
                                "index": 0,
                                "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
                            }
                        ],
                        "parts": 1,
                        "schema": "p196-fresh18-eleven-retained-text-parts-v1",
                        "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                        "whole": {
                            "bytes": 247,
                            "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
                            "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
                        }
                    },
                    {
                        "kind": "stderr",
                        "log_emitted": True,
                        "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
                        "part_byte_limit": 262144,
                        "part_pins": [
                            {
                                "bytes": 0,
                                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                                "index": 0,
                                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                            }
                        ],
                        "parts": 1,
                        "schema": "p196-fresh18-eleven-retained-text-parts-v1",
                        "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                        "whole": {
                            "bytes": 0,
                            "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                            "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                        }
                    },
                    {
                        "kind": "original_object_envelope",
                        "log_emitted": True,
                        "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
                        "part_byte_limit": 262144,
                        "part_pins": [
                            {
                                "bytes": 19209,
                                "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
                                "index": 0,
                                "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
                            }
                        ],
                        "parts": 1,
                        "schema": "p196-fresh18-eleven-retained-text-parts-v1",
                        "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                        "whole": {
                            "bytes": 19209,
                            "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
                            "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
                        }
                    }
                ],
                "retained_original_object": {
                    "bytes": 40920,
                    "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
                    "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
                },
                "source": {
                    "bytes": 1353,
                    "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
                    "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
                },
                "source_changed": False,
                "source_git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
                "status": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"
            },
            "authentication": {
                "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
                "source": {
                    "bytes": 1353,
                    "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
                    "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
                },
                "object": {
                    "bytes": 40920,
                    "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
                    "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
                },
                "execution": {
                    "address_space_limit_bytes": 6442450944,
                    "command": [
                        "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                        "-j1",
                        "-o",
                        "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
                        "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
                    ],
                    "elapsed_seconds": 0.20549591099999986,
                    "peak_rss_kib": 435416,
                    "returncode": 0,
                    "stderr": {
                        "bytes": 0,
                        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                    },
                    "stdout": {
                        "bytes": 247,
                        "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
                        "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
                    },
                    "system_seconds": 0.051970999999999996,
                    "termination": None,
                    "user_seconds": 0.147917,
                    "wall_limit_seconds": 1200
                },
                "printed_axioms": [
                    {
                        "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard",
                        "axioms": [
                            "propext",
                            "Quot.sound"
                        ]
                    },
                    {
                        "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members",
                        "axioms": [
                            "propext",
                            "Quot.sound"
                        ]
                    }
                ],
                "original_envelope": {
                    "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
                    "bytes": 19209,
                    "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
                },
                "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
                "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_NEW_INSTALL",
                "canonical_acceptance": False,
                "ledger_adoption": False
            },
            "cohort_counts": {
                "pass": 3,
                "failed": 1,
                "blocked": 7
            },
            "qualification": {
                "official_lean_producer_authenticated": True,
                "current_forward_official_same_object_binding_preserved": True,
                "remaining_legacy_qualifications": [
                    {
                        "basis_record": {
                            "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
                            "object": {
                                "bytes": 54256,
                                "git_blob": "499c53b50ce0a67c6e167e6e979806d573812ab8",
                                "sha256": "216a8dfde0f280e49801fef5f6adca5ad48ce1372266bb3c330373032a222f6f"
                            },
                            "qualification": "QUALIFIED_LOCAL_PASS",
                            "source": {
                                "bytes": 2328,
                                "git_blob": "7d2e535afe77d2cd69b030b6b8372c4aacd11356",
                                "sha256": "e0854269c4a0f82f20c98d917e699b6f8da18091f25feda1ad8079d12efeb3ed"
                            },
                            "transport": {
                                "envelope": {
                                    "content_field": "content",
                                    "encoding": "base64",
                                    "original_field": "object",
                                    "schema": "p196-qualified-original-object-base64-v1"
                                },
                                "kind": "envelope",
                                "pin": {
                                    "bytes": 73184,
                                    "git_blob": "cd86fa166a7b1ac155bec214c8c4a9f4a337e1fb",
                                    "sha256": "32706c4a811193625d2bfec7a3f45b865453ed669bb5f34deeaf75347d6b2796"
                                }
                            }
                        },
                        "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
                        "official_producer_inferred": False,
                        "qualification_changed": False,
                        "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL"
                    },
                    {
                        "basis_record": {
                            "module": "P196.W20ScalarT240.PrefixTreeMembership",
                            "object": {
                                "bytes": 155312,
                                "git_blob": "8b38e4942c684d12d0857e03c3ffd6bcb82177ac",
                                "sha256": "2affacd24eed00ea9127883829283c49a10f23bc5e589bd42f6834f79530ad40"
                            },
                            "qualification": "QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING",
                            "source": {
                                "bytes": 3018,
                                "git_blob": "2f83223eb780074ee8cacee6047fb16f8db62dd2",
                                "sha256": "af5e27cabcff278c3630f12b656b60f00c7777c8270466438ad2f7d6f6669dc3"
                            },
                            "transport": {
                                "envelope": {
                                    "content_field": "content",
                                    "encoding": "base64",
                                    "original_field": "object",
                                    "schema": "p196-original-lean-object-base64-v1"
                                },
                                "kind": "envelope",
                                "pin": {
                                    "bytes": 207847,
                                    "git_blob": "b74be57348cbfac8e620a3d41a82e67ee4170076",
                                    "sha256": "cda84dccdfe79930200e6d46cf41f981e14333d7e91e130b156b721d72aabf4e"
                                }
                            }
                        },
                        "module": "P196.W20ScalarT240.PrefixTreeMembership",
                        "official_producer_inferred": False,
                        "qualification_changed": False,
                        "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL"
                    }
                ],
                "new_raw_object_decode_pending": True,
                "canonical_acceptance": False,
                "ledger_adoption": False
            },
            "locator": {
                "module": "P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",
                "source": {
                    "bytes": 1353,
                    "git_blob": "51aeb4c8e586d5ff120e3af997d362fd8c1f5a54",
                    "sha256": "5a7d940ee7454ce696be8b30a6dbcf8b4483f77b3edc8b7549313e38f2131fbf"
                },
                "object": {
                    "bytes": 40920,
                    "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
                    "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
                },
                "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
                "original_execution": {
                    "address_space_limit_bytes": 6442450944,
                    "command": [
                        "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                        "-j1",
                        "-o",
                        "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
                        "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
                    ],
                    "elapsed_seconds": 0.20549591099999986,
                    "peak_rss_kib": 435416,
                    "returncode": 0,
                    "stderr": {
                        "bytes": 0,
                        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                    },
                    "stdout": {
                        "bytes": 247,
                        "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
                        "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
                    },
                    "system_seconds": 0.051970999999999996,
                    "termination": None,
                    "user_seconds": 0.147917,
                    "wall_limit_seconds": 1200
                },
                "printed_axioms": [
                    {
                        "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard",
                        "axioms": [
                            "propext",
                            "Quot.sound"
                        ]
                    },
                    {
                        "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members",
                        "axioms": [
                            "propext",
                            "Quot.sound"
                        ]
                    }
                ],
                "original_envelope": {
                    "git_blob": "5d907c1455fa35b0ebd5f430f58b82a876c0e42b",
                    "bytes": 19209,
                    "sha256": "f2488002e525a8e8eb430a1ea159280cc18e71f9ef7654603f775b0fbbe701cc"
                },
                "original_result": {
                    "git_blob": "053812132a1c8e8d575f05c53a775a261fc81a98",
                    "bytes": 109335,
                    "sha256": "087a1c08b1572d59b4e486c808608c7557f5f2df15f58b96ef4ff3aed25438b5"
                },
                "original_authentication": {
                    "git_blob": "f8ca4e12bec1b7c862c23f0263bc50e0c9cc0e4e",
                    "bytes": 53778,
                    "sha256": "a54f0b654555f9c10679dc86ee47344cdd0b68afcd2ac00573cd9ae30427815c"
                },
                "original_run": {
                    "run_id": 52132614268,
                    "job_id": 161202774733,
                    "run_attempt": 1,
                    "head_sha": "bb40d53f2cdfb2bd7a350d42ca49bc969c49dbea"
                },
                "transport": {
                    "kind": "gzip",
                    "pin": {
                        "git_blob": "b376b93e541c1735d32fd1579e83bc43b7528bfc",
                        "bytes": 13013,
                        "sha256": "d24b1c9c368c18131ad7aed365a07495ebbea6aa3f72a43f4305b2675f20e638"
                    },
                    "retained_commit": "68eec7f0f75f69dc0e2d85c21e5921abac289349",
                    "retained_path": "research/checkpoints/494839-fresh18-eleven-evidence-52132614268/objects/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean.gz",
                    "bounded_decode_and_raw_identity_check_required_before_installation": True,
                    "expected_raw_object": {
                        "bytes": 40920,
                        "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
                        "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
                    }
                },
                "compressed_git_readback": "FULL_CANONICAL_BASE64_EQUAL",
                "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_NEW_INSTALL",
                "inherited_legacy_qualifications": [
                    {
                        "module": "P196.W20ScalarT240.ActualPrefixGuardedForward",
                        "object": {
                            "bytes": 54256,
                            "git_blob": "499c53b50ce0a67c6e167e6e979806d573812ab8",
                            "sha256": "216a8dfde0f280e49801fef5f6adca5ad48ce1372266bb3c330373032a222f6f"
                        },
                        "qualification": "QUALIFIED_LOCAL_PASS",
                        "source": {
                            "bytes": 2328,
                            "git_blob": "7d2e535afe77d2cd69b030b6b8372c4aacd11356",
                            "sha256": "e0854269c4a0f82f20c98d917e699b6f8da18091f25feda1ad8079d12efeb3ed"
                        },
                        "transport": {
                            "envelope": {
                                "content_field": "content",
                                "encoding": "base64",
                                "original_field": "object",
                                "schema": "p196-qualified-original-object-base64-v1"
                            },
                            "kind": "envelope",
                            "pin": {
                                "bytes": 73184,
                                "git_blob": "cd86fa166a7b1ac155bec214c8c4a9f4a337e1fb",
                                "sha256": "32706c4a811193625d2bfec7a3f45b865453ed669bb5f34deeaf75347d6b2796"
                            }
                        }
                    },
                    {
                        "module": "P196.W20ScalarT240.PrefixTreeMembership",
                        "object": {
                            "bytes": 155312,
                            "git_blob": "8b38e4942c684d12d0857e03c3ffd6bcb82177ac",
                            "sha256": "2affacd24eed00ea9127883829283c49a10f23bc5e589bd42f6834f79530ad40"
                        },
                        "qualification": "QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING",
                        "source": {
                            "bytes": 3018,
                            "git_blob": "2f83223eb780074ee8cacee6047fb16f8db62dd2",
                            "sha256": "af5e27cabcff278c3630f12b656b60f00c7777c8270466438ad2f7d6f6669dc3"
                        },
                        "transport": {
                            "envelope": {
                                "content_field": "content",
                                "encoding": "base64",
                                "original_field": "object",
                                "schema": "p196-original-lean-object-base64-v1"
                            },
                            "kind": "envelope",
                            "pin": {
                                "bytes": 207847,
                                "git_blob": "b74be57348cbfac8e620a3d41a82e67ee4170076",
                                "sha256": "cda84dccdfe79930200e6d46cf41f981e14333d7e91e130b156b721d72aabf4e"
                            }
                        }
                    }
                ],
                "current_official_forward_binding": {
                    "bytes": 13385,
                    "git_blob": "1a87baaac283364646a629deaed459fb4295e204",
                    "sha256": "b80d31f39c75a162e52da8c6a019868d0733d3c3c69c4eee61c849841494439f"
                },
                "historical_forward_qualification_preserved": True,
                "canonical_acceptance": False,
                "ledger_adoption": False
            },
            "custody_commit": "68eec7f0f75f69dc0e2d85c21e5921abac289349"
        },
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "b376b93e541c1735d32fd1579e83bc43b7528bfc",
                "bytes": 13013,
                "sha256": "d24b1c9c368c18131ad7aed365a07495ebbea6aa3f72a43f4305b2675f20e638"
            },
            "retained_commit": "68eec7f0f75f69dc0e2d85c21e5921abac289349",
            "retained_path": "research/checkpoints/494839-fresh18-eleven-evidence-52132614268/objects/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean.gz",
            "bounded_decode_and_raw_identity_check_required_before_installation": True,
            "expected_raw_object": {
                "bytes": 40920,
                "git_blob": "31d350cbf422d48fc2c64357fab076fe6d5dcd6e",
                "sha256": "9adc9058f0b192b5a965e1ddf8fdf84488013645c2416a89730d16a2c7dd91ce"
            }
        },
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-fresh18-eleven-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-fresh18-eleven-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.olean",
                "P196/W20ScalarT240/Terminal22Selected16CodeOneThirdLateThrough69Guards.lean"
            ],
            "elapsed_seconds": 0.20549591099999986,
            "peak_rss_kib": 435416,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 247,
                "git_blob": "db87036d288753022bd0c508c6fc39a3bc5106e9",
                "sha256": "06bf3875df97d9bc20fac1a888b8a40c1d960ec99ac1d481023e3a8656ec5d90"
            },
            "system_seconds": 0.051970999999999996,
            "termination": None,
            "user_seconds": 0.147917,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.guard_eq_headGuard"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members"
            }
        ],
        "original_run": {
            "run_id": 52132614268,
            "job_id": 161202774733,
            "run_attempt": 1,
            "head_sha": "bb40d53f2cdfb2bd7a350d42ca49bc969c49dbea"
        }
    },
    {
        "module": "P196.W20ScalarT240.Terminal22Selected16Phase53FourGuardData",
        "source": {
            "git_blob": "b9cec3d32cbc90df810739f1ba371b8db809aa49",
            "bytes": 2211,
            "sha256": "10c390ea871300bf7c6c27a97841802c003eb523932dbc021169b37879996dc1"
        },
        "object": {
            "bytes": 469736,
            "git_blob": "1228fb1419cd050fd01c916568af9aece55680e6",
            "sha256": "a76f1286bc2858df6dce5fcd65b7d29900624b7fc0005713cb2f7483c91dee39"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-phase53-actual-guards-four-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-phase53-actual-guards-four-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Phase53FourGuardData.olean",
                "P196/W20ScalarT240/Terminal22Selected16Phase53FourGuardData.lean"
            ],
            "elapsed_seconds": 0.3538627140000017,
            "peak_rss_kib": 432408,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "system_seconds": 0.035033999999999996,
            "termination": None,
            "user_seconds": 0.314313,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [],
        "original_run": {
            "run_id": 52154390542,
            "job_id": 161272573664,
            "attempt": 1,
            "head": "f65e0d94057e94b089855a640183e38745634f94"
        },
        "source_result": {
            "git_blob": "6ed2d09046a5b705150069a7cd6df2d1ae568864",
            "bytes": 70367,
            "sha256": "dcca9b5a64f77820bca72b053672e7c5a7c917a356ae9427b4e80d8939f70495"
        },
        "source_authentication": {
            "git_blob": "5ae0fcfd4c1b06d7ee4efd3c8837b73b51415ba3",
            "bytes": 85265,
            "sha256": "0541598644218f574800d219eedb66d6373a794557ec470a11c7910b4f109615"
        },
        "object_locators": {
            "git_blob": "96c4422d53c09e04e89572792cd9f6eaf6232f90",
            "bytes": 16271,
            "sha256": "f040a2f8937ffa20b511053a7df3fb0d72b29695722411f1a20330edc9900afb"
        },
        "original_envelope": {
            "git_blob": "3c9c66683092353a6fb95d537533fd6f6454bb4e",
            "bytes": 151123,
            "sha256": "737d3ac4d99eed7e0408aaf093ede8e75ce5eb96b0f705cb1b6d20b4f6887d68"
        },
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "218707f2fc6fbfa1550ee62ba731c6cd660f7401",
                "bytes": 111955,
                "sha256": "2bab429ddcd6164bc16a47cf4e3e26c692eb64b77fe747441064d3502b1ff78c"
            },
            "retained_path": "research/checkpoints/494839-phase53-actual-guards-four-source-verification/originals/52154390542/subjects/P196.W20ScalarT240.Terminal22Selected16Phase53FourGuardData/ORIGINAL.olean.gz",
            "retained_commit": "4291bf33fc4ea0a08b1c3cb86ca434f690105555",
            "custody_status": "COMPLETE_COMMITTED_COMPRESSED_READBACK_PUBLICATION_PENDING",
            "bounded_decode_and_raw_identity_check_required_before_installation": True,
            "expected_raw_object": {
                "bytes": 469736,
                "git_blob": "1228fb1419cd050fd01c916568af9aece55680e6",
                "sha256": "a76f1286bc2858df6dce5fcd65b7d29900624b7fc0005713cb2f7483c91dee39"
            }
        },
        "custody_handoff": {
            "git_blob": "f382e3989d4a6dd8a69a35a9034bdc5dc7e100fb",
            "bytes": 7136,
            "sha256": "1156ce8f08489a3e0e93660569dc20917b8633c927f1b65b0612f5e1fdb56c11"
        },
        "committed_readback": {
            "git_blob": "c914a74022f9564799feb9da7a93e3fa0783181d",
            "bytes": 40333,
            "sha256": "23665bee9ea486688225a7c30949ddd98a8184d1bc992f785476e2b2bc1c1dcb"
        },
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL",
        "raw_identity_verified": False,
        "installed": False,
        "canonical_acceptance": False,
        "ledger_adoption": False
    },
    {
        "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateDefs",
        "source": {
            "bytes": 6472,
            "git_blob": "67b4ae587241d203c9bd5ff897a6823b9d85a32e",
            "sha256": "3e75a2068e62f0142d6db3c4f502970a975f560205388d43ea2513459832aa60"
        },
        "object": {
            "bytes": 169200,
            "git_blob": "abe709c92761a87740633792d0bbafb8e6a02c3d",
            "sha256": "68d1e4d838288e381d12f7382c885b2e2b79acc1aeb68d8d6c34d957540564a7"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Remaining97LateDefs.olean",
                "P196/W20ScalarT240/Terminal22Selected16Remaining97LateDefs.lean"
            ],
            "elapsed_seconds": 0.5554336269999567,
            "peak_rss_kib": 449476,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 239,
                "git_blob": "48ad765651117bef5ce4895e9043be45ef818df0",
                "sha256": "6fac4fe86e513c3091c5399878411507bcfbd697f68386f099da58152c328ded"
            },
            "system_seconds": 0.059032999999999995,
            "termination": None,
            "user_seconds": 0.45725899999999997,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.window_members"
            },
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.caps_window57_mem"
            }
        ],
        "original_run": {
            "run_id": 52175790812,
            "job_id": 161341372034,
            "attempt": 1,
            "head": "3f722fcda3a13b813cd1a8eb865f34ec3d74d04d"
        },
        "source_result": {
            "git_blob": "17097c487a54f091cef4032324a4a22c701554d8",
            "bytes": 137184,
            "sha256": "964d132c0f4e5ceebba9fdb6da0a31c94e221ad5c7ff73cd7eb0cb9c27fcc7c5"
        },
        "source_authentication": {
            "git_blob": "9186d89628c07ac2568bef70b31bb12f3c4106f4",
            "bytes": 30579,
            "sha256": "fc72fe9634db84407780fc0239526f6d7f78476628c89b257fcf0460a391908a"
        },
        "object_locators": {
            "git_blob": "5962506c7c9f99912ef1d1de62b897cc2c884b17",
            "bytes": 15256,
            "sha256": "4c8c85f426809e3bd58e6974d652e2d5a2e92ae15339ae98e88ccac2cac1093f"
        },
        "original_envelope": {
            "git_blob": "6f7d8d4a00230f2a050f0659853f0d16b0e32bb3",
            "bytes": 73672,
            "sha256": "3858f74e2ddebedc82f8a945dd472d124e6ad300f116a1250f7ccbb6633f4004"
        },
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "07bd224e830664424be6ab4d71a7864139dedeaf",
                "bytes": 53869,
                "sha256": "712cf70a222d26d6b98daa02e50e245a05b1482cb1453aa12a7065c61b1b707f"
            },
            "retained_path": "research/checkpoints/494839-remaining97-core-two-evidence-52175790812/objects/P196/W20ScalarT240/Terminal22Selected16Remaining97LateDefs.olean.gz",
            "retained_commit": "ffcd49afb44b38c4d24c727359d45408a5824361",
            "custody_status": "PUBLISHED_COMPLETE_COMMITTED_COMPRESSED_READBACK_RAW_PENDING",
            "bounded_decode_and_raw_identity_check_required_before_installation": True,
            "expected_raw_object": {
                "bytes": 169200,
                "git_blob": "abe709c92761a87740633792d0bbafb8e6a02c3d",
                "sha256": "68d1e4d838288e381d12f7382c885b2e2b79acc1aeb68d8d6c34d957540564a7"
            }
        },
        "custody_handoff": {
            "git_blob": "704f12cdd15f9340aef39008a113866ea6f07896",
            "bytes": 3577,
            "sha256": "6c3a683db70435ae3ce2e105b1957186ed82c60902efa9230dbcd314a8ac204e"
        },
        "committed_readback": {
            "git_blob": "deadea18bc37ea67c399cdf8301b2f6937421487",
            "bytes": 15532,
            "sha256": "177e037a67662141e3906a0b5bb93283190a33274689f63a55f5d082b8b857d0"
        },
        "custody_publication": {
            "git_blob": "15d4d4f63be514c9f74730d07a1979aacef388d3",
            "bytes": 3166,
            "sha256": "560f60913008dc87475d70b50f5b3f2b7eca2c1e245d0bb2e94400ab95a82fc7"
        },
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL",
        "raw_identity_verified": False,
        "installed": False,
        "canonical_acceptance": False,
        "ledger_adoption": False
    },
    {
        "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateConsumer",
        "source": {
            "bytes": 9616,
            "git_blob": "8621505b6493bf6cb368a0afb31cfeaf03518a75",
            "sha256": "c4771e9372fafb4d05a8de3fffd4d51a633a5d41b312005aa9c722bc010cedc2"
        },
        "object": {
            "bytes": 145128,
            "git_blob": "a2b9f10d3940b8ea5145e7bf32c5e6c3405dbd10",
            "sha256": "374cd63de2f96f2202cf123ad867044f41f228dfd60dd52dd87a72dd102095f7"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Remaining97LateConsumer.olean",
                "P196/W20ScalarT240/Terminal22Selected16Remaining97LateConsumer.lean"
            ],
            "elapsed_seconds": 0.7064671499999804,
            "peak_rss_kib": 453024,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 264,
                "git_blob": "4652cb3cccd2325ec42dbb493ff5203379a1c932",
                "sha256": "e8403e936195624929f541a3069f3543919c6f2cb4016e28e0efdb0b037c55aa"
            },
            "system_seconds": 0.059126,
            "termination": None,
            "user_seconds": 0.610301,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.caps_endpoint69"
            },
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.caps_empty69_excluded"
            }
        ],
        "original_run": {
            "run_id": 52175790812,
            "job_id": 161341372034,
            "attempt": 1,
            "head": "3f722fcda3a13b813cd1a8eb865f34ec3d74d04d"
        },
        "source_result": {
            "git_blob": "17097c487a54f091cef4032324a4a22c701554d8",
            "bytes": 137184,
            "sha256": "964d132c0f4e5ceebba9fdb6da0a31c94e221ad5c7ff73cd7eb0cb9c27fcc7c5"
        },
        "source_authentication": {
            "git_blob": "9186d89628c07ac2568bef70b31bb12f3c4106f4",
            "bytes": 30579,
            "sha256": "fc72fe9634db84407780fc0239526f6d7f78476628c89b257fcf0460a391908a"
        },
        "object_locators": {
            "git_blob": "5962506c7c9f99912ef1d1de62b897cc2c884b17",
            "bytes": 15256,
            "sha256": "4c8c85f426809e3bd58e6974d652e2d5a2e92ae15339ae98e88ccac2cac1093f"
        },
        "original_envelope": {
            "git_blob": "a5ed33905b17abe07a04835684f9fd125fd344ff",
            "bytes": 65305,
            "sha256": "5d7edcf8aaf147c27bfc262f58098bce156de50fc82f08a044cc084301832caf"
        },
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "fa30fcf9c5b90f107bdec45a31cb24bc31509210",
                "bytes": 47602,
                "sha256": "d8d9a79aea252e3596b3f4e84c5db1962dc96d5f64fea9d021959d4e2a61b661"
            },
            "retained_path": "research/checkpoints/494839-remaining97-core-two-evidence-52175790812/objects/P196/W20ScalarT240/Terminal22Selected16Remaining97LateConsumer.olean.gz",
            "retained_commit": "ffcd49afb44b38c4d24c727359d45408a5824361",
            "custody_status": "PUBLISHED_COMPLETE_COMMITTED_COMPRESSED_READBACK_RAW_PENDING",
            "bounded_decode_and_raw_identity_check_required_before_installation": True,
            "expected_raw_object": {
                "bytes": 145128,
                "git_blob": "a2b9f10d3940b8ea5145e7bf32c5e6c3405dbd10",
                "sha256": "374cd63de2f96f2202cf123ad867044f41f228dfd60dd52dd87a72dd102095f7"
            }
        },
        "custody_handoff": {
            "git_blob": "704f12cdd15f9340aef39008a113866ea6f07896",
            "bytes": 3577,
            "sha256": "6c3a683db70435ae3ce2e105b1957186ed82c60902efa9230dbcd314a8ac204e"
        },
        "committed_readback": {
            "git_blob": "deadea18bc37ea67c399cdf8301b2f6937421487",
            "bytes": 15532,
            "sha256": "177e037a67662141e3906a0b5bb93283190a33274689f63a55f5d082b8b857d0"
        },
        "custody_publication": {
            "git_blob": "15d4d4f63be514c9f74730d07a1979aacef388d3",
            "bytes": 3166,
            "sha256": "560f60913008dc87475d70b50f5b3f2b7eca2c1e245d0bb2e94400ab95a82fc7"
        },
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL",
        "raw_identity_verified": False,
        "installed": False,
        "canonical_acceptance": False,
        "ledger_adoption": False
    }
]

FINITE97_CURRENT_ORIGINALS_API = {"git_blob":"012d043027586a426f25458b7f46f69b473a4cfe","bytes":90327,"sha256":"143a6570e6d0f089555bca41b117887fe13e70d5246b3097f187c87e537187d8"}

FINITE97_CURRENT_METADATA_BINDINGS = {
    "FINITE97_CORE97_RESULT.json": {
        "git_blob": "17097c487a54f091cef4032324a4a22c701554d8",
        "bytes": 137184,
        "sha256": "964d132c0f4e5ceebba9fdb6da0a31c94e221ad5c7ff73cd7eb0cb9c27fcc7c5"
    },
    "FINITE97_CORE97_AUTHENTICATION.json": {
        "git_blob": "9186d89628c07ac2568bef70b31bb12f3c4106f4",
        "bytes": 30579,
        "sha256": "fc72fe9634db84407780fc0239526f6d7f78476628c89b257fcf0460a391908a"
    },
    "FINITE97_CORE97_AUTHENTICATION_COMPARISON.json": {
        "git_blob": "df29320b03009bc43420a24670d714caac3ada4d",
        "bytes": 30256,
        "sha256": "a4c782a827a0566268abb4cac2fc1171e199b119b3437b29987f648ea02b52ee"
    },
    "FINITE97_CORE97_OBJECT_LOCATORS.json": {
        "git_blob": "5962506c7c9f99912ef1d1de62b897cc2c884b17",
        "bytes": 15256,
        "sha256": "4c8c85f426809e3bd58e6974d652e2d5a2e92ae15339ae98e88ccac2cac1093f"
    },
    "FINITE97_CORE97_CUSTODY_HANDOFF.json": {
        "git_blob": "704f12cdd15f9340aef39008a113866ea6f07896",
        "bytes": 3577,
        "sha256": "6c3a683db70435ae3ce2e105b1957186ed82c60902efa9230dbcd314a8ac204e"
    },
    "FINITE97_CORE97_COMMITTED_READBACKS.json": {
        "git_blob": "deadea18bc37ea67c399cdf8301b2f6937421487",
        "bytes": 15532,
        "sha256": "177e037a67662141e3906a0b5bb93283190a33274689f63a55f5d082b8b857d0"
    },
    "FINITE97_CORE97_ROOT_RELEASE.json": {
        "git_blob": "e62747468ad52389d9e4a954104d92571adc8937",
        "bytes": 2782,
        "sha256": "57404e7ff691d1ffc94eb0df6b8fc0194ca119b96ecaa74a2bcbed2df0aab62b"
    },
    "FINITE97_CORE97_PUBLICATION.json": {
        "git_blob": "15d4d4f63be514c9f74730d07a1979aacef388d3",
        "bytes": 3166,
        "sha256": "560f60913008dc87475d70b50f5b3f2b7eca2c1e245d0bb2e94400ab95a82fc7"
    },
    "FINITE97_CORE97_SOURCE_RESTORATION.json": {
        "git_blob": "840190f3a5d1ac2bb84a5d87a1e5f42df3764338",
        "bytes": 730338,
        "sha256": "d3b07a74ca301ec0712dd2feb8081a1271b7577a24f0d55dcbb679f66109b3fa"
    }
}

FINITE97_CURRENT_MODULES = [
    "P196.W20ScalarT240.Terminal22Selected16Phase53FourGuardData",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateDefs",
    "P196.W20ScalarT240.Terminal22Selected16Remaining97LateConsumer"
]

FINITE97_CURRENT_ROWS = [
    {
        "module": "P196.W20ScalarT240.Terminal22Selected16Phase53FourGuardData",
        "source": {
            "git_blob": "b9cec3d32cbc90df810739f1ba371b8db809aa49",
            "bytes": 2211,
            "sha256": "10c390ea871300bf7c6c27a97841802c003eb523932dbc021169b37879996dc1"
        },
        "object": {
            "bytes": 469736,
            "git_blob": "1228fb1419cd050fd01c916568af9aece55680e6",
            "sha256": "a76f1286bc2858df6dce5fcd65b7d29900624b7fc0005713cb2f7483c91dee39"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-phase53-actual-guards-four-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-phase53-actual-guards-four-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Phase53FourGuardData.olean",
                "P196/W20ScalarT240/Terminal22Selected16Phase53FourGuardData.lean"
            ],
            "elapsed_seconds": 0.3538627140000017,
            "peak_rss_kib": 432408,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "system_seconds": 0.035033999999999996,
            "termination": None,
            "user_seconds": 0.314313,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [],
        "original_run": {
            "run_id": 52154390542,
            "job_id": 161272573664,
            "attempt": 1,
            "head": "f65e0d94057e94b089855a640183e38745634f94"
        },
        "source_result": {
            "git_blob": "6ed2d09046a5b705150069a7cd6df2d1ae568864",
            "bytes": 70367,
            "sha256": "dcca9b5a64f77820bca72b053672e7c5a7c917a356ae9427b4e80d8939f70495"
        },
        "source_authentication": {
            "git_blob": "5ae0fcfd4c1b06d7ee4efd3c8837b73b51415ba3",
            "bytes": 85265,
            "sha256": "0541598644218f574800d219eedb66d6373a794557ec470a11c7910b4f109615"
        },
        "object_locators": {
            "git_blob": "96c4422d53c09e04e89572792cd9f6eaf6232f90",
            "bytes": 16271,
            "sha256": "f040a2f8937ffa20b511053a7df3fb0d72b29695722411f1a20330edc9900afb"
        },
        "original_envelope": {
            "git_blob": "3c9c66683092353a6fb95d537533fd6f6454bb4e",
            "bytes": 151123,
            "sha256": "737d3ac4d99eed7e0408aaf093ede8e75ce5eb96b0f705cb1b6d20b4f6887d68"
        },
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "218707f2fc6fbfa1550ee62ba731c6cd660f7401",
                "bytes": 111955,
                "sha256": "2bab429ddcd6164bc16a47cf4e3e26c692eb64b77fe747441064d3502b1ff78c"
            },
            "retained_path": "research/checkpoints/494839-phase53-actual-guards-four-source-verification/originals/52154390542/subjects/P196.W20ScalarT240.Terminal22Selected16Phase53FourGuardData/ORIGINAL.olean.gz",
            "retained_commit": "4291bf33fc4ea0a08b1c3cb86ca434f690105555",
            "custody_status": "COMPLETE_COMMITTED_COMPRESSED_READBACK_PUBLICATION_PENDING",
            "bounded_decode_and_raw_identity_check_required_before_installation": True,
            "expected_raw_object": {
                "bytes": 469736,
                "git_blob": "1228fb1419cd050fd01c916568af9aece55680e6",
                "sha256": "a76f1286bc2858df6dce5fcd65b7d29900624b7fc0005713cb2f7483c91dee39"
            }
        },
        "custody_handoff": {
            "git_blob": "f382e3989d4a6dd8a69a35a9034bdc5dc7e100fb",
            "bytes": 7136,
            "sha256": "1156ce8f08489a3e0e93660569dc20917b8633c927f1b65b0612f5e1fdb56c11"
        },
        "committed_readback": {
            "git_blob": "c914a74022f9564799feb9da7a93e3fa0783181d",
            "bytes": 40333,
            "sha256": "23665bee9ea486688225a7c30949ddd98a8184d1bc992f785476e2b2bc1c1dcb"
        },
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL",
        "raw_identity_verified": False,
        "installed": False,
        "canonical_acceptance": False,
        "ledger_adoption": False
    },
    {
        "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateDefs",
        "source": {
            "bytes": 6472,
            "git_blob": "67b4ae587241d203c9bd5ff897a6823b9d85a32e",
            "sha256": "3e75a2068e62f0142d6db3c4f502970a975f560205388d43ea2513459832aa60"
        },
        "object": {
            "bytes": 169200,
            "git_blob": "abe709c92761a87740633792d0bbafb8e6a02c3d",
            "sha256": "68d1e4d838288e381d12f7382c885b2e2b79acc1aeb68d8d6c34d957540564a7"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Remaining97LateDefs.olean",
                "P196/W20ScalarT240/Terminal22Selected16Remaining97LateDefs.lean"
            ],
            "elapsed_seconds": 0.5554336269999567,
            "peak_rss_kib": 449476,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 239,
                "git_blob": "48ad765651117bef5ce4895e9043be45ef818df0",
                "sha256": "6fac4fe86e513c3091c5399878411507bcfbd697f68386f099da58152c328ded"
            },
            "system_seconds": 0.059032999999999995,
            "termination": None,
            "user_seconds": 0.45725899999999997,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.window_members"
            },
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.caps_window57_mem"
            }
        ],
        "original_run": {
            "run_id": 52175790812,
            "job_id": 161341372034,
            "attempt": 1,
            "head": "3f722fcda3a13b813cd1a8eb865f34ec3d74d04d"
        },
        "source_result": {
            "git_blob": "17097c487a54f091cef4032324a4a22c701554d8",
            "bytes": 137184,
            "sha256": "964d132c0f4e5ceebba9fdb6da0a31c94e221ad5c7ff73cd7eb0cb9c27fcc7c5"
        },
        "source_authentication": {
            "git_blob": "9186d89628c07ac2568bef70b31bb12f3c4106f4",
            "bytes": 30579,
            "sha256": "fc72fe9634db84407780fc0239526f6d7f78476628c89b257fcf0460a391908a"
        },
        "object_locators": {
            "git_blob": "5962506c7c9f99912ef1d1de62b897cc2c884b17",
            "bytes": 15256,
            "sha256": "4c8c85f426809e3bd58e6974d652e2d5a2e92ae15339ae98e88ccac2cac1093f"
        },
        "original_envelope": {
            "git_blob": "6f7d8d4a00230f2a050f0659853f0d16b0e32bb3",
            "bytes": 73672,
            "sha256": "3858f74e2ddebedc82f8a945dd472d124e6ad300f116a1250f7ccbb6633f4004"
        },
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "07bd224e830664424be6ab4d71a7864139dedeaf",
                "bytes": 53869,
                "sha256": "712cf70a222d26d6b98daa02e50e245a05b1482cb1453aa12a7065c61b1b707f"
            },
            "retained_path": "research/checkpoints/494839-remaining97-core-two-evidence-52175790812/objects/P196/W20ScalarT240/Terminal22Selected16Remaining97LateDefs.olean.gz",
            "retained_commit": "ffcd49afb44b38c4d24c727359d45408a5824361",
            "custody_status": "PUBLISHED_COMPLETE_COMMITTED_COMPRESSED_READBACK_RAW_PENDING",
            "bounded_decode_and_raw_identity_check_required_before_installation": True,
            "expected_raw_object": {
                "bytes": 169200,
                "git_blob": "abe709c92761a87740633792d0bbafb8e6a02c3d",
                "sha256": "68d1e4d838288e381d12f7382c885b2e2b79acc1aeb68d8d6c34d957540564a7"
            }
        },
        "custody_handoff": {
            "git_blob": "704f12cdd15f9340aef39008a113866ea6f07896",
            "bytes": 3577,
            "sha256": "6c3a683db70435ae3ce2e105b1957186ed82c60902efa9230dbcd314a8ac204e"
        },
        "committed_readback": {
            "git_blob": "deadea18bc37ea67c399cdf8301b2f6937421487",
            "bytes": 15532,
            "sha256": "177e037a67662141e3906a0b5bb93283190a33274689f63a55f5d082b8b857d0"
        },
        "custody_publication": {
            "git_blob": "15d4d4f63be514c9f74730d07a1979aacef388d3",
            "bytes": 3166,
            "sha256": "560f60913008dc87475d70b50f5b3f2b7eca2c1e245d0bb2e94400ab95a82fc7"
        },
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL",
        "raw_identity_verified": False,
        "installed": False,
        "canonical_acceptance": False,
        "ledger_adoption": False
    },
    {
        "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateConsumer",
        "source": {
            "bytes": 9616,
            "git_blob": "8621505b6493bf6cb368a0afb31cfeaf03518a75",
            "sha256": "c4771e9372fafb4d05a8de3fffd4d51a633a5d41b312005aa9c722bc010cedc2"
        },
        "object": {
            "bytes": 145128,
            "git_blob": "a2b9f10d3940b8ea5145e7bf32c5e6c3405dbd10",
            "sha256": "374cd63de2f96f2202cf123ad867044f41f228dfd60dd52dd87a72dd102095f7"
        },
        "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
        "original_execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Remaining97LateConsumer.olean",
                "P196/W20ScalarT240/Terminal22Selected16Remaining97LateConsumer.lean"
            ],
            "elapsed_seconds": 0.7064671499999804,
            "peak_rss_kib": 453024,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 264,
                "git_blob": "4652cb3cccd2325ec42dbb493ff5203379a1c932",
                "sha256": "e8403e936195624929f541a3069f3543919c6f2cb4016e28e0efdb0b037c55aa"
            },
            "system_seconds": 0.059126,
            "termination": None,
            "user_seconds": 0.610301,
            "wall_limit_seconds": 1200
        },
        "printed_axioms": [
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.caps_endpoint69"
            },
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.caps_empty69_excluded"
            }
        ],
        "original_run": {
            "run_id": 52175790812,
            "job_id": 161341372034,
            "attempt": 1,
            "head": "3f722fcda3a13b813cd1a8eb865f34ec3d74d04d"
        },
        "source_result": {
            "git_blob": "17097c487a54f091cef4032324a4a22c701554d8",
            "bytes": 137184,
            "sha256": "964d132c0f4e5ceebba9fdb6da0a31c94e221ad5c7ff73cd7eb0cb9c27fcc7c5"
        },
        "source_authentication": {
            "git_blob": "9186d89628c07ac2568bef70b31bb12f3c4106f4",
            "bytes": 30579,
            "sha256": "fc72fe9634db84407780fc0239526f6d7f78476628c89b257fcf0460a391908a"
        },
        "object_locators": {
            "git_blob": "5962506c7c9f99912ef1d1de62b897cc2c884b17",
            "bytes": 15256,
            "sha256": "4c8c85f426809e3bd58e6974d652e2d5a2e92ae15339ae98e88ccac2cac1093f"
        },
        "original_envelope": {
            "git_blob": "a5ed33905b17abe07a04835684f9fd125fd344ff",
            "bytes": 65305,
            "sha256": "5d7edcf8aaf147c27bfc262f58098bce156de50fc82f08a044cc084301832caf"
        },
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "fa30fcf9c5b90f107bdec45a31cb24bc31509210",
                "bytes": 47602,
                "sha256": "d8d9a79aea252e3596b3f4e84c5db1962dc96d5f64fea9d021959d4e2a61b661"
            },
            "retained_path": "research/checkpoints/494839-remaining97-core-two-evidence-52175790812/objects/P196/W20ScalarT240/Terminal22Selected16Remaining97LateConsumer.olean.gz",
            "retained_commit": "ffcd49afb44b38c4d24c727359d45408a5824361",
            "custody_status": "PUBLISHED_COMPLETE_COMMITTED_COMPRESSED_READBACK_RAW_PENDING",
            "bounded_decode_and_raw_identity_check_required_before_installation": True,
            "expected_raw_object": {
                "bytes": 145128,
                "git_blob": "a2b9f10d3940b8ea5145e7bf32c5e6c3405dbd10",
                "sha256": "374cd63de2f96f2202cf123ad867044f41f228dfd60dd52dd87a72dd102095f7"
            }
        },
        "custody_handoff": {
            "git_blob": "704f12cdd15f9340aef39008a113866ea6f07896",
            "bytes": 3577,
            "sha256": "6c3a683db70435ae3ce2e105b1957186ed82c60902efa9230dbcd314a8ac204e"
        },
        "committed_readback": {
            "git_blob": "deadea18bc37ea67c399cdf8301b2f6937421487",
            "bytes": 15532,
            "sha256": "177e037a67662141e3906a0b5bb93283190a33274689f63a55f5d082b8b857d0"
        },
        "custody_publication": {
            "git_blob": "15d4d4f63be514c9f74730d07a1979aacef388d3",
            "bytes": 3166,
            "sha256": "560f60913008dc87475d70b50f5b3f2b7eca2c1e245d0bb2e94400ab95a82fc7"
        },
        "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_INSTALL",
        "raw_identity_verified": False,
        "installed": False,
        "canonical_acceptance": False,
        "ledger_adoption": False
    }
]

FINITE97_CURRENT_COUNTS = {
    "selected_originals": 3,
    "selected_printed_axioms": 4,
    "new_metadata_files": 9,
    "inherited_guard4_metadata_files": 7,
    "full_guard4_subjects": 4,
    "full_core97_subjects": 2,
    "complete_historical_subjects": 6,
    "historical_pass": 5,
    "historical_failed": 1,
    "historical_blocked": 0,
    "current_installed_recent_originals": 8
}

FINITE97_CORE97_SUBJECTS = [
    {
        "axioms": [
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.window_members"
            },
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.caps_window57_mem"
            }
        ],
        "execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Remaining97LateDefs.olean",
                "P196/W20ScalarT240/Terminal22Selected16Remaining97LateDefs.lean"
            ],
            "elapsed_seconds": 0.5554336269999567,
            "peak_rss_kib": 449476,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 239,
                "git_blob": "48ad765651117bef5ce4895e9043be45ef818df0",
                "sha256": "6fac4fe86e513c3091c5399878411507bcfbd697f68386f099da58152c328ded"
            },
            "system_seconds": 0.059032999999999995,
            "termination": None,
            "user_seconds": 0.45725899999999997,
            "wall_limit_seconds": 1200
        },
        "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateDefs",
        "object": {
            "bytes": 169200,
            "git_blob": "abe709c92761a87740633792d0bbafb8e6a02c3d",
            "sha256": "68d1e4d838288e381d12f7382c885b2e2b79acc1aeb68d8d6c34d957540564a7"
        },
        "prior_status": "OFFICIAL_COMPILE_FAILED",
        "retained_log_copies": [
            {
                "kind": "stdout",
                "log_emitted": True,
                "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateDefs",
                "part_byte_limit": 262144,
                "part_pins": [
                    {
                        "bytes": 239,
                        "git_blob": "48ad765651117bef5ce4895e9043be45ef818df0",
                        "index": 0,
                        "sha256": "6fac4fe86e513c3091c5399878411507bcfbd697f68386f099da58152c328ded"
                    }
                ],
                "parts": 1,
                "schema": "p196-remaining97-core-two-retained-text-parts-v1",
                "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "whole": {
                    "bytes": 239,
                    "git_blob": "48ad765651117bef5ce4895e9043be45ef818df0",
                    "sha256": "6fac4fe86e513c3091c5399878411507bcfbd697f68386f099da58152c328ded"
                }
            },
            {
                "kind": "stderr",
                "log_emitted": True,
                "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateDefs",
                "part_byte_limit": 262144,
                "part_pins": [
                    {
                        "bytes": 0,
                        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                        "index": 0,
                        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                    }
                ],
                "parts": 1,
                "schema": "p196-remaining97-core-two-retained-text-parts-v1",
                "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "whole": {
                    "bytes": 0,
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                }
            },
            {
                "kind": "original_object_envelope",
                "log_emitted": True,
                "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateDefs",
                "part_byte_limit": 262144,
                "part_pins": [
                    {
                        "bytes": 73672,
                        "git_blob": "6f7d8d4a00230f2a050f0659853f0d16b0e32bb3",
                        "index": 0,
                        "sha256": "3858f74e2ddebedc82f8a945dd472d124e6ad300f116a1250f7ccbb6633f4004"
                    }
                ],
                "parts": 1,
                "schema": "p196-remaining97-core-two-retained-text-parts-v1",
                "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "whole": {
                    "bytes": 73672,
                    "git_blob": "6f7d8d4a00230f2a050f0659853f0d16b0e32bb3",
                    "sha256": "3858f74e2ddebedc82f8a945dd472d124e6ad300f116a1250f7ccbb6633f4004"
                }
            }
        ],
        "retained_original_object": {
            "bytes": 169200,
            "git_blob": "abe709c92761a87740633792d0bbafb8e6a02c3d",
            "sha256": "68d1e4d838288e381d12f7382c885b2e2b79acc1aeb68d8d6c34d957540564a7"
        },
        "source": {
            "bytes": 6472,
            "git_blob": "67b4ae587241d203c9bd5ff897a6823b9d85a32e",
            "sha256": "3e75a2068e62f0142d6db3c4f502970a975f560205388d43ea2513459832aa60"
        },
        "source_changed": True,
        "source_git_blob": "67b4ae587241d203c9bd5ff897a6823b9d85a32e",
        "status": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"
    },
    {
        "axioms": [
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.caps_endpoint69"
            },
            {
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal22Selected16Remaining97Late.caps_empty69_excluded"
            }
        ],
        "execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-remaining97-core-two-source-work/new-lib/P196/W20ScalarT240/Terminal22Selected16Remaining97LateConsumer.olean",
                "P196/W20ScalarT240/Terminal22Selected16Remaining97LateConsumer.lean"
            ],
            "elapsed_seconds": 0.7064671499999804,
            "peak_rss_kib": 453024,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 264,
                "git_blob": "4652cb3cccd2325ec42dbb493ff5203379a1c932",
                "sha256": "e8403e936195624929f541a3069f3543919c6f2cb4016e28e0efdb0b037c55aa"
            },
            "system_seconds": 0.059126,
            "termination": None,
            "user_seconds": 0.610301,
            "wall_limit_seconds": 1200
        },
        "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateConsumer",
        "object": {
            "bytes": 145128,
            "git_blob": "a2b9f10d3940b8ea5145e7bf32c5e6c3405dbd10",
            "sha256": "374cd63de2f96f2202cf123ad867044f41f228dfd60dd52dd87a72dd102095f7"
        },
        "prior_status": "BLOCKED_BY_FAILED_SUBJECT",
        "retained_log_copies": [
            {
                "kind": "stdout",
                "log_emitted": True,
                "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateConsumer",
                "part_byte_limit": 262144,
                "part_pins": [
                    {
                        "bytes": 264,
                        "git_blob": "4652cb3cccd2325ec42dbb493ff5203379a1c932",
                        "index": 0,
                        "sha256": "e8403e936195624929f541a3069f3543919c6f2cb4016e28e0efdb0b037c55aa"
                    }
                ],
                "parts": 1,
                "schema": "p196-remaining97-core-two-retained-text-parts-v1",
                "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "whole": {
                    "bytes": 264,
                    "git_blob": "4652cb3cccd2325ec42dbb493ff5203379a1c932",
                    "sha256": "e8403e936195624929f541a3069f3543919c6f2cb4016e28e0efdb0b037c55aa"
                }
            },
            {
                "kind": "stderr",
                "log_emitted": True,
                "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateConsumer",
                "part_byte_limit": 262144,
                "part_pins": [
                    {
                        "bytes": 0,
                        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                        "index": 0,
                        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                    }
                ],
                "parts": 1,
                "schema": "p196-remaining97-core-two-retained-text-parts-v1",
                "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "whole": {
                    "bytes": 0,
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                }
            },
            {
                "kind": "original_object_envelope",
                "log_emitted": True,
                "module": "P196.W20ScalarT240.Terminal22Selected16Remaining97LateConsumer",
                "part_byte_limit": 262144,
                "part_pins": [
                    {
                        "bytes": 65305,
                        "git_blob": "a5ed33905b17abe07a04835684f9fd125fd344ff",
                        "index": 0,
                        "sha256": "5d7edcf8aaf147c27bfc262f58098bce156de50fc82f08a044cc084301832caf"
                    }
                ],
                "parts": 1,
                "schema": "p196-remaining97-core-two-retained-text-parts-v1",
                "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "whole": {
                    "bytes": 65305,
                    "git_blob": "a5ed33905b17abe07a04835684f9fd125fd344ff",
                    "sha256": "5d7edcf8aaf147c27bfc262f58098bce156de50fc82f08a044cc084301832caf"
                }
            }
        ],
        "retained_original_object": {
            "bytes": 145128,
            "git_blob": "a2b9f10d3940b8ea5145e7bf32c5e6c3405dbd10",
            "sha256": "374cd63de2f96f2202cf123ad867044f41f228dfd60dd52dd87a72dd102095f7"
        },
        "source": {
            "bytes": 9616,
            "git_blob": "8621505b6493bf6cb368a0afb31cfeaf03518a75",
            "sha256": "c4771e9372fafb4d05a8de3fffd4d51a633a5d41b312005aa9c722bc010cedc2"
        },
        "source_changed": False,
        "source_git_blob": "8621505b6493bf6cb368a0afb31cfeaf03518a75",
        "status": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"
    }
]

FINITE97_CORE97_ACTIVATION = {
    "commit": "3f722fcda3a13b813cd1a8eb865f34ec3d74d04d",
    "parent": "5509afbd7642fc12637ca1e6a9e8137059df5199",
    "ready_only_inverse": True,
    "run_attempt": 1,
    "run_id": "52175790812",
    "stage": "fa780ca50458d050a7fdebf8b5dde177bab063d9",
    "stage_tree": "23295d216084425a2aca3a909f696c664d08d617",
    "workflow_hash_only_inverse": True
}

FINITE97_CORE97_TOOLCHAIN = {
    "asset_id": 250981932,
    "authentication": "official GitHub immutable asset ID and HTTPS release transport",
    "bytes": 343842845,
    "decompression": {
        "address_space_limit_bytes": 2147483648,
        "command": [
            "zstd",
            "-d",
            "--no-progress",
            "-o",
            "/home/runner/work/_temp/p196-remaining97-core-two-source-work/official-lean.tar",
            "/home/runner/work/_temp/p196-remaining97-core-two-source-work/official-lean-4.19.0.tar.zst"
        ],
        "elapsed_seconds": 2.5165806380000504,
        "peak_rss_kib": 44400,
        "returncode": 0,
        "stderr": {
            "bytes": 110,
            "git_blob": "c75a41b3280422de32bba1ae0f843e2d1b45fbdb",
            "sha256": "4caac34f395f97c7fe997744bc59dce33858e2ec61cf9268da87be970e462500"
        },
        "stdout": {
            "bytes": 0,
            "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
            "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        },
        "system_seconds": 1.014485,
        "termination": None,
        "user_seconds": 2.507578,
        "wall_limit_seconds": 300
    },
    "executable": {
        "bytes": 8880,
        "git_blob": "1d71eb1937c09bbb698499dfa83dc5cdd5900c7d",
        "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
    },
    "historical_research_dependencies_reauthenticated_as_compiled": False,
    "observed_archive_sha256": "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
    "unpacked_bytes": 1672908404,
    "unpacked_members": 5066,
    "upstream_asset_digest": None,
    "url": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
    "version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n",
    "version_process": {
        "address_space_limit_bytes": 2147483648,
        "command": [
            "/home/runner/work/_temp/p196-remaining97-core-two-source-work/toolchain/lean-4.19.0-linux/bin/lean",
            "--version"
        ],
        "elapsed_seconds": 0.054479090999961954,
        "peak_rss_kib": 66380,
        "returncode": 0,
        "stderr": {
            "bytes": 0,
            "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
            "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        },
        "stdout": {
            "bytes": 78,
            "git_blob": "507e58dc270fb40a999f3a0a9f2245cc58f7fa19",
            "sha256": "5362a246ce2545424db10a77de8fd4694f4cf8b0170dfd43fa727acf7f7f259b"
        },
        "system_seconds": 0.007965999999999999,
        "termination": None,
        "user_seconds": 0.027881,
        "wall_limit_seconds": 30
    }
}

FINITE97_CORE97_IDENTITY = {
    "run_id": 52175790812,
    "attempt": 1,
    "head": "3f722fcda3a13b813cd1a8eb865f34ec3d74d04d",
    "workflow": ".github/workflows/p196_remaining97_core_two_source_verification.yml",
    "branch": "ci/494839-remaining97-core-two-source-verification",
    "original_log_requests": 1,
    "parser_invocations": 1,
    "job_id": 161341372034
}

FINITE97_CORE97_CUSTODY = {
    "candidate": "ffcd49afb44b38c4d24c727359d45408a5824361",
    "tree": "ce2ed597414aa32e11acc975d404194cfe12b8fc",
    "reference": "research/494839-remaining97-core-two-evidence-52175790812"
}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)

def pin_bytes(data):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
    }

def verify_bytes(data, expected, label):
    actual = pin_bytes(data)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            require(actual[key] == expected[key], label + ": " + key + " mismatch")
    return actual

def pin_file(path):
    size = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    with path.open("rb") as stream:
        while block := stream.read(1024 * 1024):
            sha.update(block)
            git.update(block)
    return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def atomic_json(path, value):
    data = (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp-" + str(os.getpid()) + "-" + str(time.monotonic_ns()))
    with temporary.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)
    return pin_bytes(data)

def safe_name(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "invalid archive name")
    while name.startswith("./"):
        name = name[2:]
    require(name not in ("", "."), "empty or root archive file name")
    path = PurePosixPath(name)
    require(not path.is_absolute() and all(p not in ("", ".", "..") for p in path.parts),
            "unsafe archive path")
    require(str(path) == name.rstrip("/"), "noncanonical archive name")
    return str(path)

def module_file(module, suffix):
    require(MODULE_RE.fullmatch(module) is not None, "invalid module name")
    return Path(*module.split(".")).with_suffix(suffix)

def prepare_shared_import_root(original_library, new_library, shared_library, original_modules, subject_modules):
    original_library = original_library.resolve()
    new_library = new_library.resolve()
    shared_library = shared_library.resolve()
    require(original_library != new_library and shared_library not in (original_library, new_library),
            "distinct import and output directories")
    require(original_library.is_dir() and new_library.is_dir(), "import directory prerequisites")
    require(not shared_library.exists() and not shared_library.is_symlink(), "existing shared import root")
    original_modules = set(original_modules)
    subject_modules = set(subject_modules)
    require(not original_modules.intersection(subject_modules), "original and subject module overlap")
    originals = []
    subjects = []
    for module in sorted(original_modules):
        source = original_library / module_file(module, ".olean")
        require(source.is_file() and not source.is_symlink(), "original import file missing")
        require(source.stat().st_mode & 0o222 == 0, "original import must be read-only")
        originals.append((module, source.resolve(strict=True)))
    for module in sorted(subject_modules):
        source = new_library / module_file(module, ".olean")
        require(not source.exists() and not source.is_symlink(), "subject output already exists")
        subjects.append((module, source.resolve()))
    shared_library.mkdir()
    rows = []
    for kind, entries in (("retained-original", originals), ("new-subject-output", subjects)):
        for module, source in entries:
            destination = shared_library / module_file(module, ".olean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.symlink_to(source)
            require(destination.is_symlink() and destination.resolve() == source,
                    "shared import resolution")
            require(destination.is_file() == (kind == "retained-original"),
                    "original present and new output absent")
            rows.append({"module": module, "kind": kind, "import_path": str(destination),
                         "resolved_path": str(source)})
    actual = {p.relative_to(shared_library).as_posix() for p in shared_library.rglob("*")
              if p.is_symlink()}
    require(actual == {module_file(m, ".olean").as_posix()
                       for m in original_modules | subject_modules},
            "exact shared import links")
    return {"schema": "p196-cp114-shared-import-root-v1",
            "shared_root": str(shared_library), "original_imports": len(originals),
            "new_subject_destinations": len(subjects), "links": rows,
            "original_payloads_read": 0, "original_payloads_modified": 0,
            "old_source_compiles": 0, "old_proof_replays": 0}

def bounded_gzip(data, expected):
    with gzip.GzipFile(fileobj=io.BytesIO(data), mode="rb") as stream:
        raw = stream.read(expected["bytes"] + 1)
        require(len(raw) == expected["bytes"], "gzip output size mismatch")
        require(stream.read(1) == b"", "gzip output overflow")
    verify_bytes(raw, expected, "decompressed original")
    return raw

def decode_object(transport, data, module, expected, expected_source):
    verify_bytes(data, transport["pin"], "original object transport")
    kind = transport["kind"]
    if kind == "raw":
        raw = data
    elif kind == "gzip":
        raw = bounded_gzip(data, expected)
    else:
        require(kind == "envelope", "unknown object encoding")
        spec = transport["envelope"]
        envelope = strict_json(data)
        require(envelope["schema"] == spec["schema"], "object envelope schema")
        require(envelope["module"] == module, "object envelope module")
        require(envelope["encoding"] == spec["encoding"], "object envelope encoding")
        original = envelope if spec["original_field"] is None else envelope[spec["original_field"]]
        require(all(original[k] == expected[k] for k in ("bytes", "sha256", "git_blob")),
                "object envelope original pin")
        if "source" in envelope:
            require(all(envelope["source"].get(k) == expected_source[k]
                        for k in ("bytes", "sha256", "git_blob")), "object envelope source pin")
        encoded = envelope[spec["content_field"]]
        require(isinstance(encoded, str), "object payload type")
        binary = base64.b64decode(encoded, validate=True)
        if spec["encoding"] == "base64":
            raw = binary
        else:
            require(spec["encoding"] in ("base64-gzip", "gzip+base64"), "compressed encoding")
            verify_bytes(binary, spec["compressed"], "original compressed object")
            raw = bounded_gzip(binary, expected)
    verify_bytes(raw, expected, "original object")
    return raw

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("authenticated API redirect refused")

class ReleaseRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        parsed = urllib.parse.urlsplit(newurl)
        require(parsed.scheme == "https" and parsed.hostname in {
            "github.com", "release-assets.githubusercontent.com", "objects.githubusercontent.com"
        }, "unexpected official-release redirect")
        return super().redirect_request(req, fp, code, msg, headers, newurl)

def api_json(url, maximum, token):
    require(url.startswith("https://api.github.com/repos/"), "API origin")
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "p196-cp114-six-source",
               "X-GitHub-Api-Version": "2022-11-28"}
    if token:
        headers["Authorization"] = "Bearer " + token
    started = time.monotonic()
    record = {"url": url, "status": "STARTED"}
    HTTP_CALLS.append(record)
    request = urllib.request.Request(url, headers=headers)
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=60) as response:
            raw = response.read(maximum + 1)
            require(len(raw) <= maximum, "API response size limit")
            require(response.status == 200, "API response status")
            record.update(status="COMPLETE", bytes=len(raw), elapsed_seconds=time.monotonic()-started)
            return strict_json(raw)
    except urllib.error.HTTPError as error:
        record.update(status="HTTP_ERROR", http_status=error.code,
                      response_body=error.read(8192).decode(errors="replace"),
                      elapsed_seconds=time.monotonic()-started)
        raise RuntimeError("GitHub API HTTP " + str(error.code)) from error
    except BaseException:
        record.update(status="FAILED", elapsed_seconds=time.monotonic()-started)
        raise

def git_blob(expected, token):
    require(re.fullmatch("[0-9a-f]{40}", expected["git_blob"]) is not None, "Git object ID")
    require(type(expected["bytes"]) is int and 0 <= expected["bytes"] <= 64 * 1024 * 1024,
            "Git object size limit")
    url = "https://api.github.com/repos/" + REPOSITORY + "/git/blobs/" + expected["git_blob"]
    value = api_json(url, 2 * expected["bytes"] + 131072, token)
    require(value["sha"] == expected["git_blob"] and value["size"] == expected["bytes"],
            "Git blob response identity")
    require(value["encoding"] == "base64", "Git blob response encoding")
    raw = base64.b64decode("".join(value["content"].split()), validate=True)
    verify_bytes(raw, expected, "Git blob")
    return raw

def kill_group(pid):
    try:
        os.killpg(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass

def run_process(command, cwd, env, stdout_path, stderr_path, seconds, memory, file_limit,
                log_limit=32 * 1024 * 1024):
    stdout_path.parent.mkdir(parents=True, exist_ok=True)
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (memory, memory))
        resource.setrlimit(resource.RLIMIT_FSIZE, (file_limit, file_limit))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    start = time.monotonic()
    reason = None
    status = usage = None
    process = None
    with stdout_path.open("xb") as out, stderr_path.open("xb") as err:
        try:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err,
                                       start_new_session=True, preexec_fn=limits)
            ACTIVE.add(process.pid)
            while True:
                child, candidate, candidate_usage = os.wait4(process.pid, os.WNOHANG)
                if child:
                    status, usage = candidate, candidate_usage
                    break
                if reason is None and time.monotonic() - start > seconds:
                    reason = "WALL_TIMEOUT"
                    kill_group(process.pid)
                if reason is None and (stdout_path.stat().st_size > log_limit or
                                       stderr_path.stat().st_size > log_limit):
                    reason = "LOG_LIMIT"
                    kill_group(process.pid)
                time.sleep(0.05)
            process.returncode = os.waitstatus_to_exitcode(status)
        finally:
            if process is not None:
                if status is None:
                    kill_group(process.pid)
                    try:
                        _, status, usage = os.wait4(process.pid, 0)
                        process.returncode = os.waitstatus_to_exitcode(status)
                    except ChildProcessError:
                        pass
                ACTIVE.discard(process.pid)
    require(process is not None and status is not None and usage is not None, "missing process result")
    if reason is None and (stdout_path.stat().st_size > log_limit or stderr_path.stat().st_size > log_limit):
        reason = "LOG_LIMIT"
    return {
        "command": command, "returncode": process.returncode, "termination": reason,
        "elapsed_seconds": time.monotonic()-start, "user_seconds": usage.ru_utime,
        "system_seconds": usage.ru_stime, "peak_rss_kib": usage.ru_maxrss,
        "stdout": pin_file(stdout_path), "stderr": pin_file(stderr_path),
        "wall_limit_seconds": seconds, "address_space_limit_bytes": memory,
    }

def git_read(arguments):
    env = dict(os.environ)
    command = ["git", "-c", "core.packedGitWindowSize=1m",
               "-c", "core.packedGitLimit=32m", "-c", "pack.deltaCacheSize=8m"] + arguments
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=60, env=env)
    require(result.returncode == 0, "read-only Git command failed: " +
            " ".join(arguments[:2]) + " rc=" + str(result.returncode) +
            " stderr=" + result.stderr[:4096].decode(errors="replace"))
    require(len(result.stdout) <= 2 * 1024 * 1024, "Git metadata response limit")
    return result.stdout

def validate_activation(config_raw, cfg, root):
    require(cfg["ready"] is True, "inert configuration")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "repository identity")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "push-only workflow")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "dedicated branch")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "repeat run refused")
    require(os.environ.get("GITHUB_WORKFLOW_REF") ==
            REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH, "workflow identity")
    require(hashlib.sha256(config_raw).hexdigest() == os.environ.get("P196_INPUTS_SHA256"),
            "workflow configuration digest")
    sha = os.environ["GITHUB_SHA"]
    require(re.fullmatch("[0-9a-f]{40}", sha) is not None, "run commit")
    require(git_read(["rev-parse", "HEAD"]).decode().strip() == sha, "checkout identity")
    rows = git_read(["rev-list", "--parents", "-n", "1", "HEAD"]).decode().strip().split()
    require(len(rows) == 2, "activation sole parent")
    parent = rows[1]
    parent_rows = git_read(["rev-list", "--parents", "-n", "1", parent]).decode().strip().split()
    require(len(parent_rows) == 2 and parent_rows[1] == cfg["source_stage_commit"],
            "inert source-stage parent")
    require(git_read(["rev-parse", cfg["source_stage_commit"] + "^{tree}"]).decode().strip()
            == cfg["source_stage_tree"], "source-stage tree")
    config_path = GATE + "/gate/INPUTS.json"
    previous = git_read(["show", parent + ":" + config_path])
    require(previous.count(b'"ready": false') == 1, "inert ready literal")
    require(previous.replace(b'"ready": false', b'"ready": true', 1) == config_raw,
            "activation configuration inverse")
    previous_workflow = git_read(["show", parent + ":" + WORKFLOW])
    current_workflow = (root / WORKFLOW).read_bytes()
    old_digest = hashlib.sha256(previous).hexdigest().encode()
    new_digest = hashlib.sha256(config_raw).hexdigest().encode()
    require(previous_workflow.count(old_digest) == 1, "inert workflow digest")
    require(previous_workflow.replace(old_digest, new_digest, 1) == current_workflow,
            "activation workflow inverse")
    changed = git_read(["diff", "--name-status", parent, sha]).decode().splitlines()
    require(sorted(changed) == sorted(["M\t" + config_path, "M\t" + WORKFLOW]),
            "activation exact two paths")
    return {"commit": sha, "parent": parent, "stage": cfg["source_stage_commit"],
            "stage_tree": cfg["source_stage_tree"], "ready_only_inverse": True,
            "workflow_hash_only_inverse": True, "run_id": os.environ["GITHUB_RUN_ID"],
            "run_attempt": 1}

def graph_order(graph, subjects):
    visiting, visited = set(), set()
    def visit(module):
        if module in ("Std", "Lean", "Init") or module.startswith(("Std.", "Lean.", "Init.")):
            return
        require(MODULE_RE.fullmatch(module) is not None and module in graph, "missing import row")
        require(module not in visiting, "cyclic import graph")
        if module in visited:
            return
        visiting.add(module)
        for dependency in graph[module]:
            visit(dependency)
        visiting.remove(module)
        visited.add(module)
    for module in subjects:
        visit(module)
    positions = {m: n for n, m in enumerate(subjects)}
    for module in subjects:
        for dependency in graph[module]:
            if dependency in positions:
                require(positions[dependency] < positions[module], "subject dependency order")
    return visited

def validate_scope(manifest):
    require(manifest["schema"] == "p196-remaining97-finite36-original-import-restoration-v1" and
            manifest["status"] == "FROZEN_THIRTY_SIX_REMAINING97_FINITE_SOURCES_WITH_EXACT_ORIGINALS",
            "restoration schema and status")
    subjects = manifest["subjects"]
    require([(x["module"], x["source"]["git_blob"]) for x in subjects] == list(SUBJECTS),
            "exact thirty-six source identities")
    require(sum(len(x["axiom_commands"]) for x in subjects) == 176,
            "176 source-bound axiom commands")
    require(all(x["prior_status"] == SUBJECT_PRIOR_STATUS[x["module"]]
                for x in subjects), "all current sources retain NOT_INVOKED prior status")
    require("prior_native103_unknown" not in manifest, "no unrelated current subject history")
    require(manifest["official_success_authentication_basis"] == OFFICIAL_AUTHENTICATION_BASIS and
            manifest["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES),
            "exact authentication basis and empty historical official selection")
    require(manifest["required_synthetic_cases"] == 39 and
            manifest["prior_late_verification"] == LATE_ORIGINAL_VERIFICATION and
            manifest["late_metadata_bindings"] == LATE_METADATA_BINDINGS and
            manifest["selected_late_modules"] == [LATE_MODULE],
            "fixed synthetic gate and exact reused Late metadata")
    require(manifest["recent_originals_api"] == RECENT_ORIGINALS_API and
            manifest["recent_metadata_bindings"] == RECENT_METADATA_BINDINGS and
            manifest["selected_recent_modules"] == list(SELECTED_RECENT_MODULES) and
            manifest["forward_official_provenance_binding"] == FORWARD_PROVENANCE_BINDING and
            manifest["forward_official_provenance_review"] == FORWARD_PROVENANCE_REVIEW and
            manifest["historical_forward_original_row"] == HISTORICAL_FORWARD_ROW,
            "unchanged historical five-original API and approved Forward provenance overlay")
    require(manifest["additional_originals_api"] == CORE97_ADDITIONAL_ORIGINALS_API and
            manifest["additional_metadata_bindings"] == CORE97_ADDITIONAL_METADATA_BINDINGS and
            manifest["selected_additional_modules"] == list(CORE97_ADDITIONAL_MODULES) and
            manifest["additional_originals"] == CORE97_ADDITIONAL_ROWS and
            manifest["current_recent_selection"] == CORE97_CURRENT_RECENT_SELECTION,
            "exact published Carry and LateGuards; historical-only Local2 is not installed")
    require(manifest["finite97_current_originals_api"] == FINITE97_CURRENT_ORIGINALS_API and
            manifest["finite97_current_metadata_bindings"] == FINITE97_CURRENT_METADATA_BINDINGS and
            manifest["selected_finite97_current_modules"] == list(FINITE97_CURRENT_MODULES) and
            manifest["finite97_current_originals"] == FINITE97_CURRENT_ROWS,
            "exact three additional published current originals")
    originals = manifest["original_objects"]
    foundation = manifest["foundation_bundle"]["selected"]
    require(originals == FINITE97_EXPECTED_ORIGINAL_ROWS and len(originals) == 11 and len(foundation) == 37,
            "all eleven exact original rows and thirty-seven foundations")
    require([r for r in originals if r["module"] == LATE_MODULE] == [LATE_ORIGINAL_ROW] and
            [r for r in originals if r["module"] in {x["module"] for x in LEGACY_QUALIFIED_ROWS}] ==
            LEGACY_QUALIFIED_ROWS, "Late and two legacy qualified records unchanged")
    require(not {r["module"] for r in originals}.intersection(ALL_REUSED_OFFICIAL_OBJECTS),
            "no historical four-original object selected")
    restored = [x["module"] for x in originals + foundation]
    require(len(set(restored)) == 48 and not set(restored).intersection(dict(SUBJECTS)),
            "exact original union without any subject object")
    reached = graph_order(manifest["imports"], list(dict(SUBJECTS)))
    require(reached == set(restored) | set(dict(SUBJECTS)) and len(reached) == 84,
            "exact transitive import closure")
    expected_scope = {"subjects": 36, "original_dependencies": 48, "accepted191_dependencies": 37,
        "other_original_dependencies": 11, "total_modules": 84, "new_source_axiom_commands": 176,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_object_keys_recomputed": 0,
        "diagnostic_object_adoption": 0, "ledger_adoption": False, "canonical_acceptance": False}
    require(manifest["scope"] == expected_scope, "fixed verification scope")
    limits = manifest["limits"]
    require(limits["per_subject_wall_seconds"] == 1200 and
            limits["per_subject_address_space_bytes"] == 6442450944 and
            limits["per_subject_log_bytes"] == 33554432 and
            limits["per_subject_file_bytes"] == 67108864, "unchanged subject limits")
    return restored

def authenticate_reused_official(manifest, original, authentication):
    require(manifest["prior_official"]["result"] == PRIOR_OFFICIAL_RESULT and
            manifest["prior_official"]["authentication"] == PRIOR_OFFICIAL_AUTHENTICATION and
            manifest["prior_official"]["custody"]["retained_commit"] ==
            "a72ef951376adce3ac8b90fc1cb84d4c59e8b224", "retained official metadata provenance")
    require(original["schema"] == "p196-cp114-six-source-verification-result-v1" and
            original["status"] == "SUBJECT_FAILURES_PRESERVED", "prior official result status")
    require(original["activation"]["commit"] == "3e4d9e13fb06b5d84cefc01440023bce7bf368a8" and
            original["activation"]["run_id"] == "51898050315" and
            original["activation"]["run_attempt"] == 1, "prior official run identity")
    require(original["official_subjects"] == 6 and original["native_invocations"] == 5 and
            original["restored_original_count"] == 219, "prior official counts")
    require(original["original_labeled_local_outcome"] == "UNKNOWN" and
            original["canonical_acceptance"] is False and original["ledger_changed"] is False,
            "prior official acceptance boundary")
    require(all(type(original[k]) is int and original[k] == 0 for k in
                ("old_source_compiles", "old_proof_replays", "old_kernel_object_keys_recomputed",
                 "original_actions_artifact_downloads")), "prior official no-repeat boundary")
    require(authentication["schema"] == "p196-cp114-two-official-original-objects-intake-v1" and
            authentication["status"] == "TWO_ORIGINAL_SUCCESSFUL_OBJECTS_PRESERVED_NOT_REPLAYED",
            "original authentication schema")
    require(authentication["run_id"] == 51898050315 and authentication["job_id"] == 160454741634 and
            authentication["source_result"] == PRIOR_OFFICIAL_RESULT, "original authentication binding")
    require(authentication["original_labeled_local_outcome"] == "UNKNOWN" and
            authentication["native_invocations_by_custodian"] == 0 and
            authentication["old_foundation_payload_reads_by_custodian"] == 0 and
            authentication["canonical_acceptance"] is False and authentication["ledger_changed"] is False,
            "original authentication custody boundary")
    subjects = {r["module"]: r for r in original["subjects"]}
    authenticated = {r["module"]: r for r in authentication["objects"]}
    originals = {r["module"]: r for r in manifest["original_objects"]}
    require(len(original["subjects"]) == len(subjects) == 6 and
            len(authentication["objects"]) == len(authenticated) == 2,
            "unique prior official records")
    require(set(authenticated) == set(REUSED_OFFICIAL_OBJECTS) and
            original["successful_subjects"] == sorted(REUSED_OFFICIAL_OBJECTS),
            "exact two prior official successes")
    require(sum(r["status"] == "OFFICIAL_COMPILE_FAILED" for r in subjects.values()) == 3 and
            sum(r["status"] == "BLOCKED_BY_FAILED_SUBJECT" for r in subjects.values()) == 1,
            "three failures and one uninvoked subject preserved")
    records = []
    for module, expected in REUSED_OFFICIAL_OBJECTS.items():
        row, bound, restored = subjects[module], authenticated[module], originals[module]
        require(row["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                row["source_git_blob"] == expected["source"]["git_blob"] and
                row["source"] == bound["source"] == restored["source"] == expected["source"],
                "exact successful source")
        require(row["object"] == row["retained_original_object"] == bound["object"] ==
                restored["object"] == expected["object"], "exact successful original object")
        require(restored["transport"] == REUSED_OFFICIAL_TRANSPORTS[module],
                "successful object uses only its retained raw bytes")
        require(row["execution"] == bound["original_execution"] == restored["original_execution"],
                "complete original cost record")
        require(restored["printed_axioms"] == row["axioms"] and
                restored["original_run_id"] == 51898050315 and
                restored["original_job_id"] == 160454741634 and
                restored["source_result"] == PRIOR_OFFICIAL_RESULT and
                restored["new_compile_requested"] is False and
                restored["proof_replay_requested"] is False, "original-only appended import record")
        process = row["execution"]
        require(process["returncode"] == 0 and process["termination"] is None and
                process["elapsed_seconds"] == expected["elapsed_seconds"] and
                process["wall_limit_seconds"] == 1200 and
                process["address_space_limit_bytes"] == 6442450944, "original successful execution")
        require(row["axioms"] == bound["printed_axioms"] and
                len(row["axioms"]) == len(expected["axiom_commands"]), "retained original axiom records")
        for printed, command in zip(row["axioms"], expected["axiom_commands"]):
            name = module.removeprefix("P196.") + "." + command
            require(printed["declaration"] == name or printed["declaration"].endswith("." + name),
                    "retained axiom declaration")
            require(set(printed["axioms"]) <= ALLOWED_AXIOMS, "retained permitted axioms")
        require(bound["lossless_envelope_checked"] is True and
                bound["duplicate_output_copy_exact"] is True and
                bound["new_compile_in_intake"] is False and bound["replayed"] is False,
                "successful original custody evidence")
        records.append({"module": module, "source": expected["source"], "object": expected["object"],
                        "original_execution": process, "printed_axioms": row["axioms"],
                        "original_envelope": bound["envelope_pin"], "recompiled": False,
                        "proof_replayed": False})
    require(not set(REUSED_OFFICIAL_OBJECTS).intersection(dict(SUBJECTS)),
            "successful subjects excluded from invocation schedule")
    return {"schema": "p196-cp114-two-official-originals-reuse-v1",
            "status": "EXACT_TWO_OFFICIAL_ORIGINALS_AUTHENTICATED",
            "original_run_id": 51898050315, "original_job_id": 160454741634,
            "result": PRIOR_OFFICIAL_RESULT, "authentication": PRIOR_OFFICIAL_AUTHENTICATION,
            "objects": records, "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}

def authenticate_current_official(manifest, original, authentication, earlier):
    prior = manifest["prior_official"]
    require(prior["result"] == CURRENT_OFFICIAL_RESULT and
            prior["authentication"] == CURRENT_OFFICIAL_AUTHENTICATION and
            prior["custody"]["retained_commit"] ==
            "b3d327e42af68c6d64936a71d58790780e730047",
            "current retained official metadata provenance")
    require(prior["previous_prior_official"]["result"] == PRIOR_OFFICIAL_RESULT and
            prior["previous_prior_official"]["authentication"] == PRIOR_OFFICIAL_AUTHENTICATION,
            "earlier official provenance retained")
    require(original["schema"] == "p196-cp114-remaining-four-verification-result-v1" and
            original["status"] == "SUBJECT_FAILURES_PRESERVED", "current official result status")
    require(original["activation"]["commit"] == "fd27ffcf4c567c74603a43d1b8cd121e6bfd7ed4" and
            original["activation"]["run_id"] == "51901969723" and
            original["activation"]["run_attempt"] == 1, "current official run identity")
    require(original["official_subjects"] == 4 and original["native_invocations"] == 3 and
            original["restored_original_count"] == 221 and
            original["restored_prior_official_success_count"] == 2, "current original counts")
    require(original["reused_official_originals"] == earlier, "complete earlier same-object lineage")
    require(original["subjects"] == prior["third_run"]["subject_rows"],
            "complete current failure and success costs")
    require(original["original_labeled_local_outcome"] == "UNKNOWN" and
            original["canonical_acceptance"] is False and original["ledger_changed"] is False,
            "current official acceptance boundary")
    require(all(type(original[k]) is int and original[k] == 0 for k in
                ("old_source_compiles", "old_proof_replays", "old_kernel_object_keys_recomputed",
                 "original_actions_artifact_downloads")), "current official no-repeat boundary")
    require(authentication["schema"] == "p196-cp114-native4-single-reader-custody-authentication-v1" and
            authentication["status"] == "PASS_EXACT_SELECTED_ORIGINAL_BYTES_AND_COMPLETE_OPAQUE_ARCHIVE",
            "current single-reader authentication schema")
    auth_original = authentication["original"]
    require(auth_original["head"] == original["activation"]["commit"] and
            auth_original["run_id"] == 51901969723 and auth_original["run_attempt"] == 1 and
            auth_original["job_id"] == 160467294160 and
            auth_original["result"] == CURRENT_OFFICIAL_RESULT and
            auth_original["artifact"]["artifact_id"] == 17893832408,
            "current authentication source binding")
    require(authentication["reader"]["head"] == "2f528dcb8f06ef3f4bc2c70fa3d6f9a6a01e3128" and
            authentication["reader"]["run_id"] == 51903910033 and
            authentication["reader"]["job_id"] == 160473499966 and
            authentication["reader"]["run_attempt"] == 1 and
            authentication["reader"]["conclusion"] == "success", "sole successful reader")
    require(authentication["original_four_subjects"] == original["subjects"] and
            authentication["original_labeled_local_outcome"] == "UNKNOWN",
            "current original rows preserved")
    require(authentication["original_artifact_acquisition_attempts"] == 1 and
            authentication["original_archive_passes"] == 1 and
            authentication["full_original_archive_retained"] is True and
            authentication["all_original_members_stored_as_separate_git_blobs"] is False and
            authentication["selected_original_members_stored_as_separate_git_blobs"] == 3,
            "single original acquisition and selected-copy boundary")
    require(all(type(authentication[k]) is int and authentication[k] == 0 for k in
                ("additional_archive_passes", "inner_archive_opens", "source_compiles_during_custody",
                 "proof_replays_during_custody", "old_kernel_object_keys_recomputed")) and
            authentication["canonical_acceptance"] is False and
            authentication["ledger_changed"] is False, "current custody no-repeat boundary")
    subjects = {r["module"]: r for r in original["subjects"]}
    originals = {r["module"]: r for r in manifest["original_objects"]}
    selected = {r["path"]: r for r in authentication["selected_original_members"]}
    require(len(subjects) == len(original["subjects"]) == 4 and
            len(selected) == len(authentication["selected_original_members"]) == 3,
            "unique current original records")
    require(original["successful_subjects"] == sorted(CURRENT_REUSED_OFFICIAL_OBJECTS) and
            sum(r["status"] == "OFFICIAL_COMPILE_FAILED" for r in subjects.values()) == 1 and
            sum(r["status"] == "BLOCKED_BY_FAILED_SUBJECT" for r in subjects.values()) == 1,
            "two current successes, one failure and one uninvoked subject")
    records = []
    for module, expected in CURRENT_REUSED_OFFICIAL_OBJECTS.items():
        row, restored = subjects[module], originals[module]
        path = "raw/p196-cp114-six-source-evidence/subjects/" + module + "/ORIGINAL.olean.bin"
        require(row["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                row["source_git_blob"] == expected["source"]["git_blob"] and
                row["source"] == restored["source"] == expected["source"],
                "current successful source")
        require(row["object"] == row["retained_original_object"] ==
                restored["object"] == expected["object"] and
                selected.get(path) == {"path": path, **expected["object"]},
                "current successful original raw object")
        require(restored["transport"] == CURRENT_REUSED_OFFICIAL_TRANSPORTS[module] and
                restored["source_result"] == CURRENT_OFFICIAL_RESULT and
                restored["original_run_id"] == 51901969723 and
                restored["original_job_id"] == 160467294160 and
                restored["new_compile_requested"] is False and
                restored["proof_replay_requested"] is False, "current original-only import")
        require(row["execution"] == restored["original_execution"] and
                row["axioms"] == restored["printed_axioms"], "current original full cost and axiom rows")
        process = row["execution"]
        require(process["returncode"] == 0 and process["termination"] is None and
                process["elapsed_seconds"] == expected["elapsed_seconds"] and
                process["wall_limit_seconds"] == 1200 and
                process["address_space_limit_bytes"] == 6442450944, "current successful execution")
        require(len(row["axioms"]) == len(expected["axiom_commands"]), "current original axiom count")
        for printed, command in zip(row["axioms"], expected["axiom_commands"]):
            name = module.removeprefix("P196.") + "." + command
            require(printed["declaration"] == name or printed["declaration"].endswith("." + name),
                    "current original axiom declaration")
            require(set(printed["axioms"]) <= ALLOWED_AXIOMS, "current retained permitted axioms")
        records.append({"module": module, "source": expected["source"], "object": expected["object"],
                        "original_execution": process, "printed_axioms": row["axioms"],
                        "original_raw_member": selected[path], "recompiled": False,
                        "proof_replayed": False})
    failed = next(r for r in subjects.values() if r["status"] == "OFFICIAL_COMPILE_FAILED")
    failed_path = "raw/p196-cp114-six-source-evidence/subjects/" + failed["module"] + "/STDOUT.txt"
    require(selected.get(failed_path) == {"path": failed_path, **failed["execution"]["stdout"]},
            "exact failed-source diagnostic retained")
    combined = earlier["objects"] + records
    require(len(combined) == 4 and {r["module"] for r in combined} == set(ALL_REUSED_OFFICIAL_OBJECTS) and
            not set(ALL_REUSED_OFFICIAL_OBJECTS).intersection(dict(SUBJECTS)),
            "all four successes excluded from invocation")
    return {"schema": "p196-cp114-four-official-originals-reuse-v1",
            "status": "EXACT_FOUR_OFFICIAL_ORIGINALS_AUTHENTICATED",
            "earlier_reuse": earlier,
            "current_original_run_id": 51901969723, "current_original_job_id": 160467294160,
            "current_result": CURRENT_OFFICIAL_RESULT,
            "current_authentication": CURRENT_OFFICIAL_AUTHENTICATION,
            "objects": combined, "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}

def select_official_originals(manifest, basis, authenticated):
    require(manifest["official_success_authentication_basis"] == OFFICIAL_AUTHENTICATION_BASIS and
            manifest["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES),
            "selected official-original contract")
    require(manifest["prior_official"] == basis["prior_official"],
            "complete original verification and failure histories")
    require(authenticated["schema"] == "p196-cp114-four-official-originals-reuse-v1" and
            authenticated["status"] == "EXACT_FOUR_OFFICIAL_ORIGINALS_AUTHENTICATED" and
            authenticated["new_compile_count"] == 0 and authenticated["proof_replay_count"] == 0 and
            authenticated["canonical_acceptance"] is False and authenticated["ledger_changed"] is False,
            "verified historical four-original receipt")
    records = {r["module"]: r for r in authenticated["objects"]}
    require(len(authenticated["objects"]) == 4 and set(records) == set(ALL_REUSED_OFFICIAL_OBJECTS),
            "historical receipt exact four originals")
    originals = {r["module"]: r for r in manifest["original_objects"]}
    previous = {r["module"]: r for r in basis["original_objects"]}
    require(len(originals) == len(manifest["original_objects"]) and
            set(originals).intersection(ALL_REUSED_OFFICIAL_OBJECTS) == set(SELECTED_OFFICIAL_MODULES),
            "no historical official object is selected for installation")
    selected = []
    for module in SELECTED_OFFICIAL_MODULES:
        row, expected = originals[module], ALL_REUSED_OFFICIAL_OBJECTS[module]
        require(row == previous[module], "complete selected original metadata unchanged")
        record = records[module]
        require(record["source"] == expected["source"] and record["object"] == expected["object"] and
                record["original_execution"] == row["original_execution"] and
                record["printed_axioms"] == row["printed_axioms"] and
                record["original_execution"]["elapsed_seconds"] == expected["elapsed_seconds"] and
                record["recompiled"] is False and record["proof_replayed"] is False,
                "selected original source, object, audit and measured cost")
        require(row["transport"] == ALL_REUSED_OFFICIAL_TRANSPORTS[module] and
                row["new_compile_requested"] is False and row["proof_replay_requested"] is False,
                "selected original transport without recompile")
        selected.append(record)
    require(not set(SELECTED_OFFICIAL_MODULES).intersection(dict(SUBJECTS)),
            "selected original must not be a subject")
    return {"schema": "p196-fresh18-eleven-empty-selected-official-originals-v1",
            "status": "EMPTY_SELECTED_OFFICIAL_ORIGINAL_SET_AUTHENTICATED",
            "authentication_basis": OFFICIAL_AUTHENTICATION_BASIS,
            "selected_modules": list(SELECTED_OFFICIAL_MODULES),
            "objects": selected, "historical_originals_authenticated": 4,
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}

def download_toolchain(spec, work, output, token):
    require(spec["tag"] == "v4.19.0" and spec["asset_id"] == 250981932 and
            spec["asset_bytes"] == 343842845, "official toolchain identity")
    metadata = api_json("https://api.github.com/repos/leanprover/lean4/releases/assets/250981932",
                        1024 * 1024, token)
    require(metadata["id"] == spec["asset_id"] and metadata["size"] == spec["asset_bytes"] and
            metadata["name"] == "lean-4.19.0-linux.tar.zst", "official release asset metadata")
    url = "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst"
    require(metadata["browser_download_url"] == url, "official release URL")
    archive = work / "official-lean-4.19.0.tar.zst"
    total, sha = 0, hashlib.sha256()
    request = urllib.request.Request(url, headers={"User-Agent": "p196-cp114-six-source"})
    begin = time.monotonic()
    with urllib.request.build_opener(ReleaseRedirect()).open(request, timeout=60) as response:
        require(response.status == 200, "release download status")
        with archive.open("xb") as stream:
            while block := response.read(1024 * 1024):
                total += len(block)
                require(total <= spec["asset_bytes"] and time.monotonic()-begin <= 900,
                        "release download bound")
                sha.update(block)
                stream.write(block)
    require(total == spec["asset_bytes"], "release archive size")
    record = {"asset_id": metadata["id"], "url": url, "bytes": total,
              "observed_archive_sha256": sha.hexdigest(),
              "upstream_asset_digest": metadata.get("digest"),
              "authentication": "official GitHub immutable asset ID and HTTPS release transport",
              "historical_research_dependencies_reauthenticated_as_compiled": False}
    tar_path = work / "official-lean.tar"
    decompression = run_process(["zstd", "-d", "--no-progress", "-o", str(tar_path), str(archive)],
        work, dict(os.environ), output / "toolchain-zstd.stdout.txt",
        output / "toolchain-zstd.stderr.txt", 300, 2147483648, 4294967296)
    require(decompression["returncode"] == 0 and decompression["termination"] is None,
            "toolchain decompression")
    require(tar_path.stat().st_size <= 4294967296, "toolchain tar bound")
    destination = work / "toolchain"
    destination.mkdir()
    count = unpacked = 0
    with tarfile.open(tar_path, "r|") as archive_stream:
        for member in archive_stream:
            name = safe_name(member.name)
            require(name == "lean-4.19.0-linux" or name.startswith("lean-4.19.0-linux/"),
                    "toolchain root")
            count += 1
            unpacked += member.size
            require(count <= 100000 and unpacked <= 4294967296, "toolchain unpack bounds")
            archive_stream.extract(member, path=destination, filter="data")
    lean = destination / "lean-4.19.0-linux/bin/lean"
    require(lean.is_file() and (destination / "lean-4.19.0-linux/lib/lean/Std.olean").is_file(),
            "official compiler and Std")
    version = run_process([str(lean), "--version"], work, dict(os.environ),
        output / "lean-version.stdout.txt", output / "lean-version.stderr.txt",
        30, 2147483648, 67108864)
    require(version["returncode"] == 0 and version["termination"] is None, "Lean version command")
    version_text = (output / "lean-version.stdout.txt").read_text()
    require(re.search(r"\bversion 4\.19\.0\b", version_text) is not None, "Lean 4.19.0 version")
    record.update(executable=pin_file(lean), version=version_text, version_process=version,
                  decompression=decompression, unpacked_members=count, unpacked_bytes=unpacked)
    atomic_json(output / "TOOLCHAIN.json", record)
    archive.unlink()
    tar_path.unlink()
    return lean, record

def copy_original(data, destination, expected):
    require(not destination.exists() and not destination.is_symlink(), "original output already exists")
    verify_bytes(data, expected, "restored import")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("xb") as stream:
        stream.write(data)
    destination.chmod(0o444)

def read_foundation_tar(path, cache_files, selected, library, maximum_members, maximum_bytes, deadline=None):
    selected_map = {x["inner_path"]: x for x in selected}
    require(len(selected_map) == len(selected), "duplicate selected archive paths")
    seen_files, selected_seen, seen_names = set(), set(), set()
    declared_bytes = 0
    count = 0
    with tarfile.open(path, "r|") as stream:
        for member in stream:
            count += 1
            require(count <= maximum_members, "inner member count")
            require(deadline is None or time.monotonic() <= deadline, "original restoration wall limit")
            if member.isdir() and member.name in (".", "./"):
                require("." not in seen_names, "duplicate inner root directory")
                seen_names.add(".")
                continue
            name = safe_name(member.name)
            require(name not in seen_names, "duplicate inner member")
            seen_names.add(name)
            if member.isdir():
                continue
            require(member.isfile() and name in cache_files, "unexpected inner file or link")
            meta = cache_files[name]
            require(meta["archive_type"] == "regular" and member.size == meta["bytes"],
                    "inner file metadata")
            declared_bytes += member.size
            require(declared_bytes <= maximum_bytes, "inner declared byte limit")
            seen_files.add(name)
            if name in selected_map:
                row = selected_map[name]
                require(member.size == row["object"]["bytes"] and
                        meta["sha256"] == row["object"]["sha256"], "selected archive pin")
                handle = stream.extractfile(member)
                require(handle is not None, "selected member reader")
                data = handle.read(row["object"]["bytes"] + 1)
                require(handle.read(1) == b"", "selected member trailing bytes")
                copy_original(data, library / module_file(row["module"], ".olean"), row["object"])
                selected_seen.add(name)
    require(seen_files == set(cache_files), "complete inner file-name inventory")
    require(selected_seen == set(selected_map), "complete selected original restoration")
    return {"all_regular_members": len(seen_files), "selected_object_files": len(selected_seen),
            "declared_regular_bytes": declared_bytes, "inner_members_seen": count,
            "unselected_payload_hashes_computed": 0}

def restore_foundation(bundle, work, output, library, token, deadline):
    archives = strict_json(git_blob(bundle["archives_manifest"], token))
    cache = strict_json(git_blob(bundle["cache_files_manifest"], token))
    locator = strict_json(git_blob(bundle["root_locator"], token))
    archive = bundle["archive"]
    progress = {"status": "READING_COMMITTED_PARTS", "verified_parts": 0, "inner_stream_started": False,
                "original_actions_artifact_downloads": 0}
    atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    require([x for x in archives["archives"] if x["name"] == "closure"] == [archive],
            "retained archive descriptor")
    require(locator["retention_commit"] == bundle["retained_commit"] and
            locator["inner"] == bundle["inner"], "root retained-bundle locator")
    require(len(cache["files"]) == bundle["cache_regular_members"] == 1338 and
            sum(x["bytes"] for x in cache["files"].values()) == bundle["cache_regular_bytes"],
            "original cache-file inventory")
    require(len(archive["parts"]) == 167 and archive["zip_members"] == 281,
            "fixed retained archive counts")
    outer = work / "retained-native34-closure.zip"
    digest = hashlib.sha256()
    size = 0
    with outer.open("xb") as combined:
        for index, part in enumerate(archive["parts"]):
            require(time.monotonic() <= deadline, "original restoration wall limit")
            require(part["index"] == index, "retained part order")
            data = git_blob(part, token)
            combined.write(data)
            digest.update(data)
            size += len(data)
            progress.update(verified_parts=index+1, verified_part_bytes=size)
            atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    require(size == archive["zip_bytes"] and digest.hexdigest() == archive["zip_sha256"],
            "retained whole ZIP identity")
    inner = work / "foundation-lake.tar.zst"
    with zipfile.ZipFile(outer) as zipped:
        infos = zipped.infolist()
        require(len(infos) == 281, "outer member count")
        names = [safe_name(x.filename) for x in infos]
        require(len(set(names)) == len(names), "duplicate outer member")
        require(sum(x.file_size for x in infos) <= 536870912, "outer expanded size limit")
        for info in infos:
            require(not (info.flag_bits & 1), "encrypted member refused")
            require(stat.S_IFMT(info.external_attr >> 16) != stat.S_IFLNK, "outer symlink")
        info = zipped.getinfo(bundle["inner"]["path"])
        require(info.file_size == bundle["inner"]["bytes"], "inner container size")
        with zipped.open(info) as stream, inner.open("xb") as target:
            remaining = bundle["inner"]["bytes"]
            while remaining:
                block = stream.read(min(1024 * 1024, remaining))
                require(block, "truncated inner container")
                target.write(block)
                remaining -= len(block)
            require(stream.read(1) == b"", "inner trailing bytes")
    inner_pin = pin_file(inner)
    require(all(inner_pin[k] == bundle["inner"][k] for k in ("bytes", "sha256")),
            "inner container hash")
    tar_path = work / "foundation-lake.tar"
    process = run_process(["zstd", "-d", "--no-progress", "-o", str(tar_path), str(inner)],
        work, dict(os.environ), output / "foundation-zstd.stdout.txt",
        output / "foundation-zstd.stderr.txt", 300, 2147483648, 536870912)
    require(process["returncode"] == 0 and process["termination"] is None, "foundation decompression")
    require(tar_path.stat().st_size <= 536870912, "inner tar size limit")
    progress.update(status="READING_EXACT_INNER_ONCE", inner_stream_started=True)
    atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    inventory = read_foundation_tar(tar_path, cache["files"], bundle["selected"], library, 4096, 536870912, deadline)
    require(inventory["selected_object_files"] == 37 and
            inventory["declared_regular_bytes"] == bundle["cache_regular_bytes"],
            "foundation restoration totals")
    receipt = {"retained_commit": bundle["retained_commit"], "original_run_id": bundle["original_run_id"],
        "archive_sha256": archive["zip_sha256"], "archive_bytes": size, "inner": inner_pin,
        "inspection": inventory, "decompression": process, "selected": bundle["selected"],
        "original_actions_artifact_downloads": 0, "new_scoped_inner_streams": 1,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "ledger_read_or_installed": False, "old_acceptance_reclassified": False}
    atomic_json(output / "FOUNDATION_RESTORATION.json", receipt)
    progress.update(status="EXACT_37_ORIGINALS_RESTORED", selected_objects=37)
    atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    outer.unlink()
    inner.unlink()
    tar_path.unlink()
    return receipt

def audit_axioms(text, module, commands):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         re.MULTILINE)
    records = []
    for match in pattern.finditer(text):
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        require(set(axioms) <= ALLOWED_AXIOMS, "unapproved axiom")
        records.append({"declaration": match.group(1), "axioms": axioms})
    require(len(records) == len(commands), "axiom-print count")
    namespace = module.removeprefix("P196.")
    for record, command in zip(records, commands):
        expected = command if command.startswith((namespace + ".", "W20ScalarT240.")) else namespace + "." + command
        name = record["declaration"]
        require(name == expected or name.endswith("." + expected), "axiom declaration identity")
    return records

def original_envelope(data, module, source, process):
    compressed = gzip.compress(data, mtime=0)
    return {"schema": "p196-cp114-original-official-object-v1", "module": module,
        "source": source, "original_object": pin_bytes(data), "encoding": "gzip+base64",
        "compressed_bytes": len(compressed), "compressed_sha256": hashlib.sha256(compressed).hexdigest(),
        "data": base64.b64encode(compressed).decode(), "execution": process,
        "old_object_recompiled": False, "canonical_acceptance": False,
        "inherited_research_distribution_qualification_preserved": True}

def terminate(signum, frame):
    for pid in tuple(ACTIVE):
        kill_group(pid)
    raise RuntimeError("controller interrupted by signal " + str(signum))

def emit_retained_text(kind, module, path, byte_limit):
    require(kind in ("stdout", "stderr", "original_object_envelope"), "retained text kind")
    require(MODULE_RE.fullmatch(module) is not None, "retained text module")
    require(byte_limit in (2 * 1024 * 1024, 8 * 1024 * 1024), "retained text fixed limit")
    require(path.is_file() and not path.is_symlink(), "retained text regular file")
    size = path.stat().st_size
    if size > byte_limit:
        return {"kind": kind, "module": module, "status": "COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY",
                "bytes": size, "log_byte_limit": byte_limit, "log_emitted": False}
    data = path.read_bytes()
    require(len(data) == size and len(data) <= byte_limit, "retained text stable bounded bytes")
    whole = pin_bytes(data)
    count = max(1, (len(data) + 262143) // 262144)
    header = {"schema": "p196-remaining97-finite36-retained-text-parts-v1", "kind": kind, "module": module,
              "whole": whole, "parts": count, "part_byte_limit": 262144}
    def emit(marker, value):
        raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        print(marker + base64.b64encode(raw).decode(), flush=True)
    emit("P196_REMAINING97_FINITE36_RETAINED_BEGIN_BASE64=", header)
    parts = []
    for index in range(count):
        chunk = data[index * 262144:(index + 1) * 262144]
        part = {"index": index, **pin_bytes(chunk)}
        emit("P196_REMAINING97_FINITE36_RETAINED_PART_BASE64=",
             {**header, "part": part, "content_base64": base64.b64encode(chunk).decode()})
        parts.append(part)
    complete = {**header, "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "part_pins": parts, "log_emitted": True}
    emit("P196_REMAINING97_FINITE36_RETAINED_END_BASE64=", complete)
    return complete

def authenticate_qualified_forward(manifest, row, envelope_raw, output, token):
    binding = manifest["qualified_forward_original"]
    require(row["module"] == binding["module"] == "P196.W20ScalarT240.ActualPrefixForward" and
            binding["envelope"] == row["transport"]["pin"], "exact qualified forward original")
    verify_bytes(envelope_raw, binding["envelope"], "original forward envelope")
    envelope = strict_json(envelope_raw)
    require(envelope["schema"] == "p196-qualified-new-forward-object-original-bytes-v1" and
            envelope["module"] == row["module"] and envelope["encoding"] == "base64",
            "original forward envelope API")
    require(envelope["source"] == row["source"] and envelope["object"] == row["object"] and
            envelope["execution"] == binding["execution"], "original forward source/object/process pins")
    require(envelope["status"] == binding["original_status"] == "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY" and
            envelope["official_acceptance"] is False and envelope["ledger_adoption"] is False and
            envelope["original_object_recompiled_for_publication"] is False,
            "original diagnostic qualification retained")
    require(isinstance(envelope["content"], str) and row["object"]["bytes"] == 106968 and
            len(envelope["content"]) == 4 * ((row["object"]["bytes"] + 2) // 3),
            "bounded exact forward payload length")
    execution_raw = git_blob(binding["execution"], token)
    execution = strict_json(execution_raw)
    require(execution["schema"] == "p196-new-actual-forward-proof-qualified-local-diagnostic-v1" and
            execution["subject"] == module_file(row["module"], ".lean").as_posix() and
            execution["exit_code"] == 0 and execution["source_unchanged"] is True and
            execution["source"] == row["source"] and execution["object"] == row["object"],
            "exact original successful forward process")
    require(execution["official_native_acceptance"] is False and execution["object_adoption"] is False and
            execution["old_proof_compiles"] == 0 and execution["old_proof_replays"] == 0 and
            execution["runtime_provenance"] == binding["runtime_provenance"] and
            execution["bounds"] == {"seconds": 1200, "address_space_bytes": 6442450944, "threads": 1},
            "original process qualification and limits")
    directory = output / "reused-originals" / row["module"]
    directory.mkdir(parents=True)
    (directory / "ORIGINAL_ENVELOPE.json").write_bytes(envelope_raw)
    (directory / "ORIGINAL_EXECUTION.json").write_bytes(execution_raw)
    receipt = {"module": row["module"], "source": row["source"], "object": row["object"],
        "basis_record": row, "envelope": binding["envelope"], "execution": binding["execution"],
        "original_process": execution, "original_status": envelope["status"],
        "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
        "official_acceptance": False, "ledger_adoption": False, "canonical_acceptance": False,
        "old_source_compiles": 0, "old_proof_replays": 0}
    atomic_json(output / "FORWARD_ORIGINAL_AUTHENTICATION.json", receipt)
    return receipt


def authenticate_late_original(manifest, gate, output):
    require(manifest["prior_late_verification"] == LATE_ORIGINAL_VERIFICATION and
            manifest["late_metadata_bindings"] == LATE_METADATA_BINDINGS and
            manifest["selected_late_modules"] == [LATE_MODULE],
            "exact selected Late original metadata contract")
    selected = [r for r in manifest["original_objects"] if r["module"] == LATE_MODULE]
    require(selected == [LATE_ORIGINAL_ROW] and LATE_MODULE not in dict(SUBJECTS),
            "exact original Late import and no successful-source replay")
    directory = output / "late-original-metadata"
    directory.mkdir(parents=True)
    docs = {}
    for name, pin in LATE_METADATA_BINDINGS.items():
        raw = (gate / name).read_bytes()
        verify_bytes(raw, pin, "exact Late metadata " + name)
        docs[name] = strict_json(raw)
        (directory / name).write_bytes(raw)
    prior, row = LATE_ORIGINAL_VERIFICATION, selected[0]
    result, auth = docs["LATE_RESULT.json"], docs["LATE_AUTHENTICATION.json"]
    locators, old = docs["LATE_OBJECT_LOCATORS.json"], docs["LATE_SOURCE_RESTORATION.json"]
    retention, custody = docs["LATE_RETENTION.json"], docs["LATE_CUSTODY_HANDOFF.json"]
    review, publication = docs["LATE_ROOT_REVIEW.json"], docs["LATE_PUBLICATION.json"]
    require(result["schema"] == "p196-late-prefix-transport-source-verification-result-v1" and
            result["status"] == "LATE_PREFIX_TRANSPORT_OFFICIAL_VERIFICATION_PASS" and
            result["subjects"] == [prior["original_subject"]] and
            result["successful_subjects"] == result["verified_original_cohort"] == [LATE_MODULE] and
            result["native_invocations"] == result["official_subjects"] == 1 and
            result["restored_original_count"] == 24,
            "complete original one-subject Late success")
    original = result["subjects"][0]
    process = original["execution"]
    require(original["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
            original["module"] == LATE_MODULE and original["prior_status"] == "NOT_INVOKED" and
            original["source_changed"] is False and original["source"] == row["source"] and
            original["source_git_blob"] == row["source"]["git_blob"] and
            original["object"] == original["retained_original_object"] == row["object"] and
            original["axioms"] == row["printed_axioms"] and process == row["original_execution"],
            "original source object process costs and printed axioms")
    require(process["returncode"] == 0 and process["termination"] is None and
            process["wall_limit_seconds"] == 1200 and process["address_space_limit_bytes"] == 6442450944 and
            process["elapsed_seconds"] >= 0 and process["peak_rss_kib"] > 0 and
            process["command"][1] == "-j1" and
            process["command"][-1] == module_file(LATE_MODULE, ".lean").as_posix(),
            "original bounded successful process")
    require(len(original["axioms"]) == 3 and
            all(set(x["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for x in original["axioms"]),
            "three permitted original axiom reports")
    require(auth["schema"] == "p196-late-prefix-original-authentication-v1" and
            auth["status"] == "OFFICIAL_PROCESS_AND_THREE_AXIOM_PRINTS_AUTHENTICATED_RAW_OBJECT_PENDING" and
            auth["identity"] == prior["original_run"] and auth["subject"] == LATE_MODULE and
            auth["original_status"] == original["status"] and auth["source"] == row["source"] and
            auth["raw_object_declared"] == row["object"] and auth["original_execution"] == process and
            auth["printed_axioms"] == original["axioms"] and auth["stdout"] == process["stdout"] and
            auth["stderr"] == process["stderr"] and auth["compressed"] == row["transport"]["pin"] and
            auth["result"] == LATE_METADATA_BINDINGS["LATE_RESULT.json"] and
            auth["restoration"] == LATE_METADATA_BINDINGS["LATE_SOURCE_RESTORATION.json"] and
            auth["failures"] == 0 and auth["checks"] == 495 and
            auth["original_native_invocations"] == 1 and auth["authentication_subject_invocations"] == 0,
            "complete Late authentication provenance")
    require(auth["source_changed"] is False and auth["prior_status"] == "NOT_INVOKED" and
            auth["installed"] is False and
            auth["raw_decode_and_identity_verification"] == "PENDING_BOUNDED_GZIP_DECODE_BEFORE_REUSE" and
            auth["acquisitions"] == {"original_job_log_requests": 1, "artifact_requests": 0,
                                    "retries": 0, "new_raw_decodes": 0},
            "original acquisition history and pending raw verification")
    require(old["schema"] == "p196-late-prefix-transport-original-import-restoration-v1" and
            {key: value for key, value in old["foundation_bundle"].items() if key != "selected"} ==
            {key: value for key, value in manifest["foundation_bundle"].items() if key != "selected"} and
            len(old["foundation_bundle"]["selected"]) == 23 and
            len({row["module"] for row in old["foundation_bundle"]["selected"]}) == 23 and
            len(manifest["foundation_bundle"]["selected"]) == 37 and
            len({row["module"] for row in manifest["foundation_bundle"]["selected"]}) == 37 and
            all(row in manifest["foundation_bundle"]["selected"]
                for row in old["foundation_bundle"]["selected"]) and
            old["original_objects"] == [HISTORICAL_FORWARD_ROW] and
            old["qualified_forward_original"] == manifest["qualified_forward_original"] and
            old["prior_official"] == manifest["prior_official"] and
            old["official_success_authentication_basis"] == manifest["official_success_authentication_basis"] and
            old["limits"] == manifest["limits"] and
            all(manifest["imports"][name] == imports for name, imports in old["imports"].items()),
            "all twenty-four inherited original records imports history and limits exact")
    require(old["subjects"][0]["source"] == row["source"] and old["subjects"][0]["module"] == LATE_MODULE and
            old["subjects"][0]["axiom_commands"] == [x["declaration"] for x in original["axioms"]],
            "old exact Late source and three command names")
    require(result["toolchain"] == auth["toolchain"] == prior["toolchain"] and
            result["toolchain"]["asset_id"] == 250981932 and
            result["toolchain"]["version_process"]["returncode"] == 0 and
            result["toolchain"]["decompression"]["returncode"] == 0,
            "complete original official toolchain observation")
    forward = result["qualified_forward_original"]
    require(forward == auth["dependency_qualification"]["original_forward"] and
            forward["basis_record"] == old["original_objects"][0] and
            forward["original_status"] == "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY" and
            forward["official_acceptance"] is False and forward["canonical_acceptance"] is False and
            forward["ledger_adoption"] is False and
            forward["raw_decode_and_identity_verification"] == "EXACT_BEFORE_INSTALL",
            "inherited Forward diagnostic qualification unchanged")
    require(result["old_source_compiles"] == result["old_proof_replays"] ==
            result["old_kernel_object_keys_recomputed"] == 0 and
            result["canonical_acceptance"] is False and result["ledger_changed"] is False and
            result["original_actions_artifact_downloads"] == 0,
            "original verification did not replay or promote dependencies")
    require(locators["original_run"] == prior["original_run"] and
            locators["source_result"] == prior["result"] and
            locators["source_authentication"] == prior["authentication"] and len(locators["objects"]) == 1,
            "one-original custody locator")
    locator = locators["objects"][0]
    require(locator["module"] == LATE_MODULE and locator["source"] == row["source"] and
            locator["raw_object"] == row["object"] and locator["compressed"] == row["transport"]["pin"] and
            locator["original_execution"] == process and locator["printed_axioms"] == original["axioms"] and
            locator["retained_path"] == row["transport"]["retained_path"] and
            locator["raw_decode_and_identity_verification"] == "PENDING_REQUIRED_BEFORE_INSTALL" and
            locator["canonical_acceptance"] is False and locator["ledger_adoption"] is False,
            "original compressed transport and raw pending boundary")
    bound = prior["custody"]
    require(row["transport"]["kind"] == "gzip" and row["transport"]["retained_commit"] == bound["commit"] and
            custody["commit"] == bound["commit"] and custody["tree"] == bound["tree"] and
            custody["sole_parent"] == bound["sole_parent"] and custody["owned_prefix"] == bound["prefix"] and
            custody["reserved_reference"] == bound["reference"] and
            custody["object_locators"] == prior["locators"] and custody["result"] == prior["result"] and
            custody["authentication"] == prior["authentication"] and
            custody["compressed_object"] == row["transport"]["pin"] and
            custody["compressed_original_full_byte_check"] == "PASS",
            "exact committed compressed original custody")
    require(retention["owned_prefix"] == bound["prefix"] and
            retention["reserved_reference"] == bound["reference"] and retention["sole_parent"] == bound["sole_parent"] and
            review["status"] == "RELEASED_EXACT_RESERVED_REFERENCE_PUBLICATION_ONLY" and
            review["candidate"] == bound["commit"] and review["tree"] == bound["tree"] and
            review["sole_parent"] == bound["sole_parent"] and
            review["reserved_reference"] == bound["reference"] and review["failures"] == 0 and
            publication["status"] == "PUBLISHED_EXACT_REFERENCE" and
            publication["commit"] == bound["commit"] and publication["reference"] == bound["reference"] and
            publication["post_reference"]["object"]["sha"] == bound["commit"] and
            publication["root_release"] == LATE_METADATA_BINDINGS["LATE_ROOT_REVIEW.json"],
            "independently released and published custody")
    receipt = {"module": LATE_MODULE, "source": row["source"], "object": row["object"],
        "transport": row["transport"], "original_execution": process, "printed_axioms": original["axioms"],
        "original_run": prior["original_run"], "custody": bound, "metadata_bindings": LATE_METADATA_BINDINGS,
        "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
        "inherited_forward_qualification": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
        "old_source_compiles": 0, "old_proof_replays": 0, "canonical_acceptance": False, "ledger_adoption": False}
    atomic_json(output / "LATE_ORIGINAL_AUTHENTICATION.json", receipt)
    return receipt


def authenticate_recent_originals(manifest, gate, output):
    require(manifest["recent_originals_api"] == RECENT_ORIGINALS_API and
            manifest["recent_metadata_bindings"] == RECENT_METADATA_BINDINGS and
            manifest["selected_recent_modules"] == list(SELECTED_RECENT_MODULES),
            "exact recent original metadata contract")
    raw = (gate / "RECENT_ORIGINALS_API.json").read_bytes()
    verify_bytes(raw, RECENT_ORIGINALS_API, "recent originals API")
    api = strict_json(raw)
    require(api["schema"] == "p196-fresh18-eleven-five-recent-originals-api-v1" and
            api["status"] == "EXACT_FIVE_PUBLISHED_ORIGINAL_METADATA_ROWS_RAW_VERIFICATION_PENDING" and
            api["counts"] == {"batches": 3, "complete_historical_subjects": 10,
                "selected_originals": 5, "complete_historical_axiom_reports": 32,
                "selected_axiom_reports": 16, "metadata_files": 15} and
            api["raw_verification_completed"] is False and api["new_source_compiles"] == 0 and
            api["old_proof_replays"] == 0 and api["original_payload_actions"] == 0 and
            api["canonical_acceptance"] is False and api["ledger_adoption"] is False,
            "exact recent API schema counts and pending raw boundary")
    require(api["selected_modules"] == list(SELECTED_RECENT_MODULES) and
            api["metadata_bindings"] == RECENT_METADATA_BINDINGS and
            set(api["batches"]) == set(RECENT_BATCH_CONTRACT),
            "exact recent batch selection and staged files")
    require(not set(SELECTED_RECENT_MODULES).intersection(dict(SUBJECTS)),
            "successful originals excluded from compilation subjects")
    rows = {r["module"]: r for r in api["original_objects"]}
    originals = {r["module"]: r for r in manifest["original_objects"]}
    require(len(rows) == len(api["original_objects"]) == len(SELECTED_RECENT_MODULES) and
            set(rows) == set(SELECTED_RECENT_MODULES) and
            all(originals.get(module) == row for module, row in rows.items()),
            "complete selected original rows")
    binding_raw = (gate / "FORWARD_PROVENANCE_BINDING.json").read_bytes()
    verify_bytes(binding_raw, FORWARD_PROVENANCE_BINDING, "official Forward provenance binding")
    binding = strict_json(binding_raw)
    forward = rows["P196.W20ScalarT240.ActualPrefixForward"]
    require(binding["historical_original_row"] == HISTORICAL_FORWARD_ROW and
            binding["current_official_original_row"] == forward and
            binding["evidence"]["source_and_raw_identity_equal"] is True and
            binding["binding_rules"]["historical_records_rewritten"] is False and
            binding["binding_rules"]["automatic_global_adoption"] is False,
            "same-object Forward overlay without historical or other-import changes")
    review_raw = (gate / "FORWARD_PROVENANCE_REVIEW.json").read_bytes()
    verify_bytes(review_raw, FORWARD_PROVENANCE_REVIEW, "Forward provenance independent release")
    review = strict_json(review_raw)
    require(review["schema"] == "p196-forward-official-root-custody-and-binding-release-v1" and
            review["status"] == "RELEASED_EXACT_CUSTODY_PUBLICATION_AND_IDENTICAL_OBJECT_PROVENANCE" and
            review["binding_proposal"] == FORWARD_PROVENANCE_BINDING and
            review["candidate"] == forward["transport"]["retained_commit"] and
            review["exact_source"] == forward["source"] and review["exact_raw"] == forward["object"] and
            review["exact_compressed"] == forward["transport"]["pin"] and review["failed"] == 0 and
            review["historical_records_rewritten"] is False and
            review["canonical_acceptance"] is False and review["ledger_adoption"] is False,
            "explicit independent same-object provenance authorization")
    directory = output / "recent-original-metadata"
    directory.mkdir(parents=True)
    docs = {}
    for name, pin in RECENT_METADATA_BINDINGS.items():
        require(Path(name).name == name and name.endswith(".json"), "bounded metadata filename")
        data = (gate / name).read_bytes()
        verify_bytes(data, pin, "recent original metadata " + name)
        docs[name] = strict_json(data)
        (directory / name).write_bytes(data)
    (directory / "RECENT_ORIGINALS_API.json").write_bytes(raw)
    (directory / "FORWARD_PROVENANCE_BINDING.json").write_bytes(binding_raw)
    (directory / "FORWARD_PROVENANCE_REVIEW.json").write_bytes(review_raw)
    selected = {}
    for key, contract in RECENT_BATCH_CONTRACT.items():
        batch = api["batches"][key]
        require(batch["modules"] == contract["modules"] and
                batch["original_run"] == contract["original_run"],
                "exact batch membership and original execution identity")
        result = docs[batch["result_file"]]
        auth = docs[batch["authentication_file"]]
        locators = docs[batch["object_inventory_file"]]
        require(result["schema"] == contract["result_schema"] and
                result["status"] == contract["result_status"] and
                result["subjects"] == batch["original_subjects"] and
                result["toolchain"] == batch["original_toolchain"] and
                result["official_subjects"] == result["native_invocations"] == contract["subject_count"] and
                result["restored_original_count"] == contract["restored_original_count"],
                "complete original result subjects toolchain and scope")
        require(result["activation"] == contract["original_activation"] and
                result["activation"]["run_attempt"] == 1 and
                result["activation"]["ready_only_inverse"] is True and
                result["activation"]["workflow_hash_only_inverse"] is True,
                "original activation and immutable ready-only boundary")
        identity = auth if key == "forest7" else auth["identity"]
        require(identity["run_id"] == contract["run_id"] and
                identity["job_id"] == contract["job_id"] and identity["run_attempt"] == 1 and
                identity["head_sha"] == result["activation"]["commit"],
                "original run job attempt and head cross-binding")
        locator_identity = locators["original_run"]
        require(locator_identity["run_id"] == contract["run_id"] and
                locator_identity["job_id"] == contract["job_id"] and
                locator_identity.get("run_attempt", locator_identity.get("attempt")) == 1 and
                locator_identity["head_sha"] == result["activation"]["commit"],
                "original object inventory run identity")
        result_key = "original_result" if key == "forest7" else "source_result"
        auth_key = "metadata_authentication" if key == "forest7" else "source_authentication"
        require(locators[result_key] == RECENT_METADATA_BINDINGS[batch["result_file"]] and
                locators[auth_key] == RECENT_METADATA_BINDINGS[batch["authentication_file"]],
                "original object inventory result and authentication pins")
        full = {s["module"]: s for s in result["subjects"]}
        require(len(full) == len(result["subjects"]) == contract["subject_count"] and
                set(result["successful_subjects"]) == set(full) and
                len(result["successful_subjects"]) == len(full) and
                set(result["verified_original_cohort"]) == set(full) and
                set(batch["modules"]) <= set(full),
                "all original results passed and selected modules are exact")
        require(result["old_source_compiles"] == result["old_proof_replays"] ==
                result["old_kernel_object_keys_recomputed"] == 0 and
                result["canonical_acceptance"] is False and result["ledger_changed"] is False and
                result["original_actions_artifact_downloads"] == 0,
                "original verification preserved prior proof and acquisition boundaries")
        toolchain = result["toolchain"]
        require(toolchain["asset_id"] == 250981932 and toolchain["bytes"] == 343842845 and
                toolchain["observed_archive_sha256"] ==
                "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" and
                toolchain["version"] ==
                "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n" and
                toolchain["version_process"]["returncode"] == 0 and
                toolchain["decompression"]["returncode"] == 0,
                "original official Lean distribution identity")
        require(auth["schema"] == contract["authentication_schema"] and
                auth["status"] == contract["authentication_status"],
                "original authentication schema and qualification")
        if key == "forest7":
            authentication_rows = auth["successful_originals"]
            require(auth["original_result"] == RECENT_METADATA_BINDINGS[batch["result_file"]] and
                    auth["original_toolchain"] == toolchain and
                    auth["counts"]["passed"] == auth["counts"]["invocations"] == 7 and
                    auth["counts"]["failed"] == auth["counts"]["blocked"] == 0 and
                    auth["counts"]["printed_axioms"] == 23 and
                    auth["new_native_invocations"] == auth["old_proof_replays"] == 0 and
                    auth["raw_installations"] == 0 and auth["canonical_acceptance"] is False and
                    auth["ledger_adoption"] is False and auth["checks_total"] == 113 and
                    len(auth["checks"]) == 113 and all(x["pass"] is True for x in auth["checks"]),
                    "complete seven-original authentication history")
        elif key == "local2":
            authentication_rows = auth["subjects"]
            require(auth["result"] == RECENT_METADATA_BINDINGS[batch["result_file"]] and
                    auth["toolchain"] == toolchain and auth["checks"] == 915 and auth["failures"] == 0 and
                    auth["original_native_invocations"] == 2 and
                    auth["authentication_subject_invocations"] ==
                    auth["authentication_fixture_invocations"] ==
                    auth["authentication_parser_reinvocations"] == 0 and
                    auth["qualification"]["new_raw_objects_installed"] is False and
                    auth["qualification"]["canonical_acceptance"] is False and
                    auth["qualification"]["ledger_adoption"] is False,
                    "complete two-original authentication history")
        else:
            require(key == "forward_official", "unknown original batch")
            authentication_rows = [auth["subject"]]
            require(auth["result"] == RECENT_METADATA_BINDINGS[batch["result_file"]] and
                    auth["toolchain"] == toolchain and
                    auth["checks"] == {"total": 576, "passed": 576, "failed": 0} and
                    auth["qualification"]["unchanged_source_official_producer"] == "AUTHENTICATED" and
                    auth["qualification"]["old_historical_object_installed_in_this_job"] is False and
                    auth["qualification"]["automatic_downstream_adoption"] is False and
                    auth["qualification"]["accepted_dependency_recompiles"] == 0 and
                    auth["qualification"]["canonical_acceptance"] is False and
                    auth["qualification"]["ledger_changed"] is False,
                    "official Forward original producer and preserved history")
            require(auth["historical_diagnostic"]["history"]["original_row"] == HISTORICAL_FORWARD_ROW and
                    auth["historical_diagnostic"]["history"]["qualified_forward_original"] ==
                    manifest["qualified_forward_original"],
                    "complete historical Forward row and local qualification unchanged")
            comparison = result["historical_object_comparison"]
            require(comparison == auth["historical_object_comparison"] and comparison["status"] == "MATCH" and
                    comparison["historical_raw_object"] == comparison["new_official_raw_object"] and
                    comparison["source"] == full[contract["modules"][0]]["source"] and
                    comparison["official_producer_authenticated"] is True and
                    comparison["producer_gap_resolved_for_identical_bytes"] is True and
                    comparison["automatic_downstream_adoption"] is False,
                    "exact historical and official Forward object identity")
        require(sum(len(s["axioms"]) for s in result["subjects"]) == contract["printed_axioms"],
                "complete original axiom-report count")
        authenticated = {r["module"]: r for r in authentication_rows}
        located = {r["module"]: r for r in locators["objects"]}
        require(len(authenticated) == len(authentication_rows) == len(full) and
                len(located) == len(locators["objects"]) == len(full) and
                set(authenticated) == set(located) == set(full),
                "complete unique original authentication and object inventories")
        for module, subject in full.items():
            process, audit = subject["execution"], subject["axioms"]
            record, locator = authenticated[module], located[module]
            require(subject["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                    subject["source_changed"] is False and
                    subject["source_git_blob"] == subject["source"]["git_blob"] and
                    subject["object"] == subject["retained_original_object"] and
                    process["returncode"] == 0 and process["termination"] is None and
                    process["wall_limit_seconds"] == 1200 and
                    process["address_space_limit_bytes"] == 6442450944 and
                    0 <= process["elapsed_seconds"] <= 1200 and process["peak_rss_kib"] > 0 and
                    process["command"][1] == "-j1" and
                    process["command"][-1] == module_file(module, ".lean").as_posix(),
                    "successful unchanged original source and complete bounded process")
            require(all(set(item["axioms"]) <= ALLOWED_AXIOMS for item in audit) and
                    len({item["declaration"] for item in audit}) == len(audit),
                    "unique permitted printed axiom declarations")
            original_process = record["original_execution"] if key == "forward_official" else record["execution"]
            original_audit = record["printed_axioms"] if key == "forward_official" else record["axioms"]
            original_raw = record["raw_object_declared"] if key == "forward_official" else record["raw_object"]
            status_key = "current_status" if key == "forward_official" else "original_status"
            require(record[status_key] == subject["status"] and record["prior_status"] == subject["prior_status"] and
                    locator["canonical_acceptance"] is False and locator["ledger_adoption"] is False,
                    "original outcome history and unadopted custody")
            require(record["source"] == subject["source"] and original_process == process and
                    original_audit == audit and original_raw == subject["object"] and
                    record["stdout"] == process["stdout"] and record["stderr"] == process["stderr"] and
                    locator["source"] == subject["source"] and
                    locator["raw_object"] == subject["object"] and
                    locator["original_execution"] == process and locator["printed_axioms"] == audit and
                    locator["compressed"] == record["compressed"],
                    "full source object process output and axiom joins")
            if module in batch["modules"]:
                require(module not in selected, "no overlapping selected batches")
                row = rows[module]
                retained_path = locator.get("retained_path", locator.get("compressed_path"))
                require(row["source"] == subject["source"] and row["object"] == subject["object"] and
                        row["original_execution"] == process and row["printed_axioms"] == audit and
                        row["qualification"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                        row["transport"]["kind"] == "gzip" and
                        row["transport"]["pin"] == locator["compressed"] and
                        row["transport"]["retained_path"] == retained_path and
                        row["transport"]["retained_commit"] == batch["custody"]["commit"],
                        "exact selected original gzip and process metadata")
                selected[module] = {"module": module, "source": row["source"], "object": row["object"],
                    "transport": row["transport"], "original_execution": process, "printed_axioms": audit,
                    "batch": key, "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL"}
        publication = docs[batch["publication_file"]]
        require(publication["commit"] == batch["custody"]["commit"] and
                publication["reference"] == batch["custody"]["reference"] and
                publication["post_reference"]["object"]["sha"] == batch["custody"]["commit"] and
                publication["tree"] == batch["custody"]["tree"] and
                publication["sole_parent"] == batch["custody"]["sole_parent"] and
                publication["status"] == contract["publication_status"],
                "published immutable original custody identity")
    require(set(selected) == set(SELECTED_RECENT_MODULES), "exact five selected recent originals")
    receipt = {"schema": "p196-fresh18-eleven-recent-originals-authentication-v1",
        "status": "EXACT_FIVE_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
        "api": RECENT_ORIGINALS_API, "metadata_bindings": RECENT_METADATA_BINDINGS,
        "objects": [selected[m] for m in SELECTED_RECENT_MODULES],
        "historical_batch_subjects": 10, "selected_originals": 5,
        "new_compile_count": 0, "old_proof_replays": 0,
        "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
        "canonical_acceptance": False, "ledger_adoption": False}
    atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json", receipt)
    return receipt


def authenticate_core97_additions(manifest, gate, output):
    require(manifest["additional_originals_api"] == CORE97_ADDITIONAL_ORIGINALS_API and
            manifest["additional_metadata_bindings"] == CORE97_ADDITIONAL_METADATA_BINDINGS and
            manifest["selected_additional_modules"] == list(CORE97_ADDITIONAL_MODULES),
            "exact additional original metadata interface")
    raw = (gate / "CORE97_ADDITIONAL_ORIGINALS_API.json").read_bytes()
    verify_bytes(raw, CORE97_ADDITIONAL_ORIGINALS_API, "additional original API")
    api = strict_json(raw)
    require(api["schema"] == "p196-remaining97-core-two-additional-originals-api-v1" and
            api["status"] == "EXACT_TWO_PUBLISHED_ORIGINAL_METADATA_ROWS_RAW_VERIFICATION_PENDING" and
            api["counts"] == {"batches": 2, "complete_historical_subjects": 15,
                "complete_historical_invocations": 8, "successful_originals": 6,
                "failed_originals": 2, "blocked_originals": 7, "selected_originals": 2,
                "selected_printed_axioms": 10, "metadata_files": 12} and
            api["raw_verification_completed"] is False and api["raw_before_install_mandatory"] is True and
            api["new_original_requests"] == api["payload_actions"] == api["old_source_compiles"] ==
            api["old_proof_replays"] == 0 and api["canonical_acceptance"] is False and
            api["ledger_adoption"] is False, "complete historical outcomes and pending raw boundary")
    require(api["selected_modules"] == list(CORE97_ADDITIONAL_MODULES) and
            api["original_objects"] == manifest["additional_originals"] == CORE97_ADDITIONAL_ROWS and
            api["metadata_bindings"] == CORE97_ADDITIONAL_METADATA_BINDINGS and
            api["batches"] == manifest["prior_additional_verifications"] and
            set(api["batches"]) == set(CORE97_ADDITIONAL_BATCHES) == {"guard4", "small11"},
            "exact two additional selected rows and complete prior histories")
    current = {r["module"]: r for r in manifest["original_objects"]}
    require(len(current) == len(manifest["original_objects"]) == 8 and
            all(current.get(r["module"]) == r for r in CORE97_ADDITIONAL_ROWS) and
            not set(CORE97_ADDITIONAL_MODULES).intersection(dict(SUBJECTS)),
            "all current imports accounted for without successful subject replay")
    directory = output / "core97-additional-original-metadata"
    directory.mkdir(parents=True)
    (directory / "CORE97_ADDITIONAL_ORIGINALS_API.json").write_bytes(raw)
    docs = {}
    for filename, pin in CORE97_ADDITIONAL_METADATA_BINDINGS.items():
        require(Path(filename).name == filename and filename.endswith(".json"),
                "fixed metadata basename")
        data = (gate / filename).read_bytes()
        verify_bytes(data, pin, "additional original metadata " + filename)
        docs[filename] = strict_json(data)
        (directory / filename).write_bytes(data)
    selected = {}
    for key, expected in CORE97_ADDITIONAL_BATCHES.items():
        batch = api["batches"][key]
        result = docs[batch["result_file"]]
        auth = docs[batch["authentication_file"]]
        locators = docs[batch["object_inventory_file"]]
        review = docs[batch["root_release_file"]]
        publication = docs[batch["custody"]["publication_file"]]
        require(batch["original_identity"] == expected["identity"] and
                batch["selected_modules"] == expected["selected_modules"] and
                batch["counts"] == expected["counts"], "exact historical cohort identity and counts")
        require(result["schema"] == batch["result_schema"] == expected["result_schema"] and
                result["status"] == batch["result_status"] == "SUBJECT_FAILURES_PRESERVED" and
                result["subjects"] == batch["original_subjects"] and
                result["toolchain"] == batch["original_toolchain"] and
                result["activation"] == batch["original_activation"],
                "complete historical subject, process, activation and toolchain records")
        identity, counts, custody = batch["original_identity"], batch["counts"], batch["custody"]
        activation, toolchain = result["activation"], result["toolchain"]
        require(activation["commit"] == identity["head_sha"] and
                activation["run_id"] == str(identity["run_id"]) and activation["run_attempt"] == 1 and
                activation["ready_only_inverse"] is True and activation["workflow_hash_only_inverse"] is True and
                result["official_subjects"] == counts["subjects"] and
                result["native_invocations"] == counts["invocations"] and
                result["restored_original_count"] == counts["restored_originals"],
                "exact historical invocation and restoration boundary")
        require(toolchain["asset_id"] == 250981932 and toolchain["bytes"] == 343842845 and
                toolchain["observed_archive_sha256"] ==
                "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" and
                toolchain["version"] ==
                "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n" and
                toolchain["version_process"]["returncode"] == 0 and
                toolchain["version_process"]["termination"] is None and
                toolchain["decompression"]["returncode"] == 0 and
                toolchain["decompression"]["termination"] is None,
                "authenticated original Lean 4.19 producer")
        full = {r["module"]: r for r in result["subjects"]}
        passed = {m: r for m, r in full.items() if r["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"}
        failed = {m: r for m, r in full.items() if r["status"] == "OFFICIAL_COMPILE_FAILED"}
        blocked = {m: r for m, r in full.items() if r["status"] == "BLOCKED_BY_FAILED_SUBJECT"}
        require(len(full) == len(result["subjects"]) == counts["subjects"] and
                len(passed) == counts["pass"] and len(failed) == counts["failed"] and
                len(blocked) == counts["blocked"] and set(full) == set(passed) | set(failed) | set(blocked) and
                sum("execution" in r for r in full.values()) == counts["invocations"] and
                sum(len(r["axioms"]) for r in passed.values()) == counts["accepted_prints"] and
                result["successful_subjects"] == sorted(passed), "all original outcomes retained")
        require(all("execution" in r and
                    (r["execution"]["returncode"] != 0 or r["execution"]["termination"] is not None) and
                    "object" not in r and "axioms" not in r for r in failed.values()) and
                all("execution" not in r and "object" not in r and "axioms" not in r
                    for r in blocked.values()), "failed and blocked records never become accepted originals")
        require(review["candidate"] == custody["commit"] and review["tree"] == custody["tree"] and
                review["sole_parent"] == custody["sole_parent"] and review["reference"] == custody["reference"] and
                review["authentication"] == CORE97_ADDITIONAL_METADATA_BINDINGS[batch["authentication_file"]] and
                review["canonical_acceptance"] is False and review["ledger_adoption"] is False,
                "independent immutable original custody release")
        if key == "guard4":
            require(auth["schema"] == "p196.guard4.original_authentication.v1" and
                    auth["status"] == "AUTHENTICATED_ORIGINAL_3_PASS_1_FAIL_COMPRESSED_CUSTODY_RAW_PENDING" and
                    auth["checks_total"] == auth["checks_passed"] == len(auth["checks"]) == 234 and
                    all(x["pass"] is True for x in auth["checks"]) and auth["failures"] == [] and
                    auth["complete_subject_records"] == result["subjects"] and
                    auth["result"] == CORE97_ADDITIONAL_METADATA_BINDINGS[batch["result_file"]] and
                    auth["raw_gzip_decodes"] == auth["object_installations"] == 0 and
                    auth["raw_identity_verified"] is False and auth["canonical_acceptance"] is False and
                    auth["ledger_adoption"] is False, "complete Guard4 original authentication")
            historical_identity = auth["original_identity"]
            require(historical_identity["run"] == identity["run_id"] and
                    historical_identity["job"] == identity["job_id"] and
                    historical_identity["attempt"] == identity["run_attempt"] == 1 and
                    historical_identity["head"] == identity["head_sha"] and
                    historical_identity["original_log_requests"] == historical_identity["parser_invocations"] == 0 and
                    auth["original_job_log_requests"] == auth["parser_factory_invocations"] == 1,
                    "unchanged pre-intake identity snapshot and completed sole intake")
            handoff = docs[custody["handoff_file"]]
            readback = docs[custody["committed_readback_file"]]
            require(handoff["candidate"] == custody["commit"] and handoff["tree"] == custody["tree"] and
                    handoff["sole_parent"] == custody["sole_parent"] and
                    handoff["proposed_ref"] == custody["reference"] and
                    handoff["authentication"] == CORE97_ADDITIONAL_METADATA_BINDINGS[batch["authentication_file"]] and
                    handoff["result"] == CORE97_ADDITIONAL_METADATA_BINDINGS[batch["result_file"]] and
                    handoff["object_locators"] == CORE97_ADDITIONAL_METADATA_BINDINGS[batch["object_inventory_file"]] and
                    handoff["readback"] == CORE97_ADDITIONAL_METADATA_BINDINGS[custody["committed_readback_file"]] and
                    handoff["source_outcomes"] == {"pass": 3, "failed": 1, "blocked": 0} and
                    handoff["successful_prints"] == 14 and handoff["raw_gzip_decodes"] == 0 and
                    handoff["raw_before_install_mandatory"] is True,
                    "complete Guard4 compressed custody and original failure retained")
            require(readback["status"] == "EXACT_43_ADDITIONS_ALL_40_TEXT_AND_3_COMPRESSED_BINARY_READBACKS_PASS" and
                    readback["commit"]["sha"] == custody["commit"] and
                    readback["commit"]["tree"]["sha"] == custody["tree"] and
                    [x["sha"] for x in readback["commit"]["parents"]] == [custody["sole_parent"]] and
                    len(readback["readbacks"]) == 43 and
                    len({x["path"] for x in readback["readbacks"]}) == 43 and
                    sum(x["encoding"] == "base64" for x in readback["readbacks"]) == 3 and
                    all(x["commit"] == custody["commit"] and x["status"] ==
                        ("REMOTE_COMMITTED_FULL_BINARY_READBACK" if x["encoding"] == "base64"
                         else "REMOTE_COMMITTED_FULL_TEXT_READBACK") for x in readback["readbacks"]) and
                    readback["raw_gzip_decodes"] == readback["object_installations"] == 0 and
                    readback["raw_identity_verified"] is False,
                    "all committed original metadata and compressed bytes read back; raw verification pending")
            require(review["status"] == "RELEASED_EXACT_EVIDENCE_REF_CREATION" and
                    len(review["checks"]) == 49 and all(x["pass"] is True for x in review["checks"]) and
                    review["handoff"] == CORE97_ADDITIONAL_METADATA_BINDINGS[custody["handoff_file"]] and
                    review["readback"] == CORE97_ADDITIONAL_METADATA_BINDINGS[custody["committed_readback_file"]],
                    "independent Guard4 exact custody boundary")
            require(publication["status"] == "PUBLISHED_EXACT_REVIEWED_EVIDENCE_REFERENCE" and
                    publication["candidate"] == custody["commit"] and publication["tree"] == custody["tree"] and
                    publication["sole_parent"] == custody["sole_parent"] and
                    publication["reference"] == custody["reference"] and
                    publication["postread"]["object"]["sha"] == custody["commit"] and
                    publication["root_release"] == CORE97_ADDITIONAL_METADATA_BINDINGS[batch["root_release_file"]] and
                    publication["raw_gzip_decodes"] == 0 and publication["installation"] is False and
                    publication["raw_identity_verified"] is False and publication["raw_before_install_mandatory"] is True and
                    publication["canonical_acceptance"] is False and publication["ledger_adoption"] is False,
                    "published exact Guard4 originals remain subject to raw-before-install")
            clarification = publication["identity_snapshot_clarification"]
            require(clarification == handoff["identity_snapshot_clarification"] ==
                    readback["identity_snapshot_clarification"] and
                    clarification["stage"] == "PRE_ORIGINAL_LOG_REQUEST_IDENTITY_SNAPSHOT" and
                    clarification["nested_counters"] == {"original_log_requests": 0, "parser_invocations": 0} and
                    clarification["actual_completed_counters"] ==
                    {"original_job_log_requests": 1, "parser_factory_invocations": 1, "scan_invocations": 1,
                     "final_result_invocations": 1, "groups_invocations": 1, "materialize_invocations": 11},
                    "historical snapshot is not misreported as a second or missing intake")
            authenticated_rows = auth["successful_subjects"]
        else:
            require(auth["schema"] == "p196-small11-original-authentication-checks-v1" and
                    auth["passed"] == len(auth["checks"]) == 280 and auth["failed"] == [] and
                    all(x["pass"] is True for x in auth["checks"]) and
                    auth["counts"] == {"subjects": 11, "original_imports": 31, "source_invocations": 4,
                        "successful": 3, "failed": 1, "blocked": 7, "accepted_print_reports": 8,
                        "retained_groups": 11} and
                    auth["inputs"]["result"] == CORE97_ADDITIONAL_METADATA_BINDINGS[batch["result_file"]] and
                    auth["qualification"]["official_lean_producer_authenticated"] is True and
                    auth["qualification"]["current_forward_official_same_object_binding_preserved"] is True and
                    auth["payload_decode_performed"] is False and auth["raw_object_decode_performed"] is False and
                    auth["old_proof_replays"] == 0 and auth["canonical_acceptance"] is False and
                    auth["ledger_adoption"] is False,
                    "complete Small11 source-process authentication and unchanged inherited qualifications")
            require({r["module"] for r in auth["failed_subjects"]} == set(failed) and
                    {r["module"] for r in auth["blocked_subjects"]} == set(blocked) and
                    all(r == full[r["module"]] for r in auth["failed_subjects"] + auth["blocked_subjects"]),
                    "all failed and blocked Small11 original records preserved exactly")
            require(review["status"] == "RELEASED_EXACT_CUSTODY_REFERENCE_AFTER_FRESH_GUARDS" and
                    review["object_locators"] == CORE97_ADDITIONAL_METADATA_BINDINGS[batch["object_inventory_file"]] and
                    review["native_invocations_authorized_here"] == 0,
                    "independent Small11 original custody publication release")
            require(publication["status"] == "EXISTING_PUBLISHED_REF_EXACT_METADATA_OBSERVATION" and
                    publication["commit"] == custody["commit"] and publication["tree"] == custody["tree"] and
                    publication["sole_parent"] == custody["sole_parent"] and
                    publication["reference"] == custody["reference"] and
                    publication["observed_ref"]["object"]["sha"] == custody["commit"] and
                    publication["root_release"] == CORE97_ADDITIONAL_METADATA_BINDINGS[batch["root_release_file"]] and
                    publication["raw_gzip_decodes"] == publication["object_installations"] ==
                    publication["source_or_native_invocations"] == publication["original_endpoint_requests"] == 0 and
                    publication["canonical_acceptance"] is False and publication["ledger_adoption"] is False and
                    locators["commit"] == custody["commit"] and locators["tree"] == custody["tree"] and
                    locators["sole_parent"] == custody["sole_parent"],
                    "published exact Small11 custody metadata without a new original request")
            authenticated_rows = auth["success"]
        authenticated = {r["module"]: r for r in authenticated_rows}
        located = {r["module"]: r for r in locators["objects"]}
        require(len(authenticated) == len(authenticated_rows) == len(passed) and
                len(located) == len(locators["objects"]) == len(passed) and
                set(authenticated) == set(located) == set(passed),
                "only the complete successful original inventories are eligible")
        for module, subject in passed.items():
            process, audit = subject["execution"], subject["axioms"]
            record, locator = authenticated[module], located[module]
            require(subject["source_changed"] is False and
                    subject["source_git_blob"] == subject["source"]["git_blob"] and
                    subject["object"] == subject["retained_original_object"] and
                    process["returncode"] == 0 and process["termination"] is None and
                    process["wall_limit_seconds"] == 1200 and process["address_space_limit_bytes"] == 6442450944 and
                    0 <= process["elapsed_seconds"] <= 1200 and process["peak_rss_kib"] > 0 and
                    len(process["command"]) == 5 and process["command"][1:3] == ["-j1", "-o"] and
                    process["command"][0] == toolchain["version_process"]["command"][0] and
                    process["command"][-1] == module_file(module, ".lean").as_posix(),
                    "exact unchanged source and authenticated bounded successful process")
            require(all(set(r["axioms"]) <= ALLOWED_AXIOMS for r in audit) and
                    len({r["declaration"] for r in audit}) == len(audit),
                    "complete unique permitted original printed axioms")
            original_raw = locator["raw_object"] if key == "guard4" else locator["object"]
            require(record["source"] == locator["source"] == subject["source"] and
                    record["object"] == original_raw == subject["object"] and
                    record["execution"] == locator["original_execution"] == process and
                    record["printed_axioms"] == locator["printed_axioms"] == audit and
                    locator["qualification"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                    locator["canonical_acceptance"] is False and record["canonical_acceptance"] is False,
                    "complete original source, object, process and axiom cross-bindings")
            if key == "guard4":
                require(record["compressed_original"] == locator["compressed"] and
                        record["original_envelope"] == locator["envelope"] and
                        record["raw_decode_identity_before_install_required"] is True and
                        locator["raw_decode_identity_before_install_required"] is True and
                        locator["raw_identity_verified"] is False and locator["installed"] is False and
                        any(r["path"] == locator["compressed_path"] and r["pin"] == locator["compressed"] and
                            r["status"] == "REMOTE_COMMITTED_FULL_BINARY_READBACK" for r in readback["readbacks"]),
                        "exact retained Guard4 gzip bytes without raw verification adoption")
            else:
                require(record["original_envelope"] == locator["original_envelope"] and
                        locator["compressed_git_readback"] == "FULL_CANONICAL_BASE64_EQUAL" and
                        locator["raw_decode_and_identity_verification"] == "MANDATORY_PENDING_BEFORE_NEW_INSTALL" and
                        locator["original_result"] == CORE97_ADDITIONAL_METADATA_BINDINGS[batch["result_file"]] and
                        locator["original_authentication"] ==
                        CORE97_ADDITIONAL_METADATA_BINDINGS[batch["authentication_file"]],
                        "exact retained Small11 gzip evidence with mandatory new raw gate")
            if module in batch["selected_modules"]:
                require(module not in selected, "no selected original overlap")
                row = current[module]
                compressed = locator["compressed"] if key == "guard4" else locator["transport"]["pin"]
                path = locator["compressed_path"] if key == "guard4" else locator["transport"]["retained_path"]
                require(row["source"] == subject["source"] and row["object"] == subject["object"] and
                        row["original_execution"] == process and row["printed_axioms"] == audit and
                        row["qualification"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                        row["transport"]["kind"] == "gzip" and row["transport"]["pin"] == compressed and
                        row["transport"]["retained_path"] == path and
                        row["transport"]["retained_commit"] == custody["commit"],
                        "selected exact source and original compressed transport")
                selected[module] = {"module": module, "source": row["source"], "object": row["object"],
                    "transport": row["transport"], "original_execution": process, "printed_axioms": audit,
                    "batch": key, "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL"}
    require(set(selected) == set(CORE97_ADDITIONAL_MODULES), "exact Carry and LateGuards selection")
    receipt = {"schema": "p196-remaining97-core-two-additional-original-authentication-v1",
        "status": "TWO_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
        "api": CORE97_ADDITIONAL_ORIGINALS_API, "metadata_bindings": CORE97_ADDITIONAL_METADATA_BINDINGS,
        "objects": [selected[m] for m in CORE97_ADDITIONAL_MODULES],
        "complete_historical_subjects": 15, "selected_originals": 2,
        "historical_outcomes": {"pass": 6, "failed": 2, "blocked": 7},
        "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
        "source_or_native_invocations": 0, "canonical_acceptance": False, "ledger_adoption": False}
    atomic_json(output / "CORE97_ADDITIONAL_ORIGINAL_AUTHENTICATION.json", receipt)
    return receipt


def authenticate_core97_originals(manifest, gate, output):
    require(manifest["current_recent_selection"] == CORE97_CURRENT_RECENT_SELECTION and
            manifest["original_objects"] == EXPECTED_ORIGINAL_ROWS,
            "all eight current original records and explicit historical-only projection")
    originals = {r["module"]: r for r in manifest["original_objects"]}
    historical_rows = CORE97_CURRENT_RECENT_SELECTION["metadata_only_rows"]
    historical_modules = CORE97_CURRENT_RECENT_SELECTION["metadata_only_modules"]
    require(len(originals) == 8 and len(historical_rows) == len(historical_modules) == 2 and
            [r["module"] for r in historical_rows] == historical_modules and
            not set(historical_modules).intersection(originals) and
            not set(historical_modules).intersection(dict(SUBJECTS)) and
            CORE97_CURRENT_RECENT_SELECTION["metadata_only_rows_never_restored"] is True,
            "two complete Local2 historical rows are excluded from restoration and compilation")
    historical_manifest = dict(manifest)
    historical_manifest["original_objects"] = list(manifest["original_objects"]) + historical_rows
    inherited = authenticate_recent_originals(historical_manifest, gate, output)
    require([r["module"] for r in inherited["objects"]] == list(SELECTED_RECENT_MODULES) and
            set(SELECTED_RECENT_MODULES) ==
            set(CORE97_CURRENT_RECENT_SELECTION["historical_api_modules"]),
            "complete unchanged inherited five-original metadata authentication")
    atomic_json(output / "HISTORICAL_RECENT_METADATA_AUTHENTICATION.json", inherited)
    additions = authenticate_core97_additions(manifest, gate, output)
    inherited_selected = [r for r in inherited["objects"] if r["module"] not in historical_modules]
    require(len(inherited_selected) == 3 and
            all(r["module"] in originals and r["source"] == originals[r["module"]]["source"] and
                r["object"] == originals[r["module"]]["object"] and
                r["transport"] == originals[r["module"]]["transport"] for r in inherited_selected),
            "all three inherited current payload rows match the complete restoration")
    current = inherited_selected + additions["objects"]
    require(len(current) == 5 and len({r["module"] for r in current}) == 5 and
            [r["module"] for r in current] == CORE97_CURRENT_RECENT_SELECTION["current_modules"] and
            not set(historical_modules).intersection(r["module"] for r in current) and
            all(r["raw_decode_and_identity_verification"] == "REQUIRED_BEFORE_INSTALL" for r in current),
            "exact five current payloads; historical Local2 remains metadata-only")
    receipt = {"schema": "p196-remaining97-core-two-current-original-authentication-v1",
        "status": "FIVE_CURRENT_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
        "objects": current, "selected_originals": 5,
        "historical_recent_metadata_authentication": inherited,
        "additional_pre_install_metadata_authentication": additions,
        "historical_only_modules": historical_modules,
        "historical_only_payloads_restored": False,
        "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
        "source_or_native_invocations": 0, "canonical_acceptance": False, "ledger_adoption": False}
    atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json", receipt)
    return receipt


def authenticate_finite97_originals(manifest, gate, output):
    require(manifest["original_objects"] == FINITE97_EXPECTED_ORIGINAL_ROWS and
            manifest["finite97_current_originals_api"] == FINITE97_CURRENT_ORIGINALS_API and
            manifest["finite97_current_metadata_bindings"] == FINITE97_CURRENT_METADATA_BINDINGS and
            manifest["selected_finite97_current_modules"] == list(FINITE97_CURRENT_MODULES) and
            manifest["finite97_current_originals"] == FINITE97_CURRENT_ROWS,
            "exact eleven current rows and three-original interface")
    current = {row["module"]: row for row in manifest["original_objects"]}
    require(len(current) == len(manifest["original_objects"]) == 11 and
            len(FINITE97_CURRENT_ROWS) == 3 and
            all(current.get(row["module"]) == row for row in EXPECTED_ORIGINAL_ROWS + FINITE97_CURRENT_ROWS) and
            not {row["module"] for row in EXPECTED_ORIGINAL_ROWS}.intersection(FINITE97_CURRENT_MODULES) and
            not set(current).intersection(dict(SUBJECTS)), "complete disjoint current import accounting")
    historical = dict(manifest)
    historical["original_objects"] = list(EXPECTED_ORIGINAL_ROWS)
    inherited = authenticate_core97_originals(historical, gate, output)
    require(inherited["status"] ==
            "FIVE_CURRENT_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING" and
            inherited["selected_originals"] == len(inherited["objects"]) == 5 and
            inherited["historical_only_payloads_restored"] is False,
            "unchanged five-original authentication with historical-only Local2")
    raw = (gate / "FINITE97_CURRENT_ORIGINALS_API.json").read_bytes()
    verify_bytes(raw, FINITE97_CURRENT_ORIGINALS_API, "finite97 current API")
    api = strict_json(raw)
    require(api["schema"] == "p196-remaining97-finite36-current-originals-api-v1" and
            api["status"] == "EXACT_THREE_PUBLISHED_ORIGINAL_METADATA_ROWS_RAW_VERIFICATION_PENDING" and
            api["selected_modules"] == list(FINITE97_CURRENT_MODULES) and
            api["original_objects"] == FINITE97_CURRENT_ROWS and
            api["metadata_bindings"] == FINITE97_CURRENT_METADATA_BINDINGS and
            api["batches"] == manifest["prior_finite97_current_verifications"] and
            api["counts"] == FINITE97_CURRENT_COUNTS and api["raw_verification_completed"] is False and
            api["raw_before_install_mandatory"] is True and
            api["canonical_acceptance"] is False and api["ledger_adoption"] is False,
            "exact selected rows, complete histories and raw boundary")
    directory = output / "finite97-current-original-metadata"
    directory.mkdir(parents=True)
    (directory / "FINITE97_CURRENT_ORIGINALS_API.json").write_bytes(raw)
    docs = {}
    for filename, pin in FINITE97_CURRENT_METADATA_BINDINGS.items():
        require(Path(filename).name == filename and filename.endswith(".json"), "fixed metadata basename")
        data = (gate / filename).read_bytes()
        verify_bytes(data, pin, "finite97 metadata " + filename)
        docs[filename] = strict_json(data)
        (directory / filename).write_bytes(data)
    old = docs["FINITE97_CORE97_SOURCE_RESTORATION.json"]
    require(old["original_objects"] == EXPECTED_ORIGINAL_ROWS and
            old["foundation_bundle"] == manifest["foundation_bundle"] and old["limits"] == manifest["limits"] and
            len(old["imports"]) == 47 and len(old["subjects"]) == 2 and
            all(manifest["imports"].get(name) == imports for name, imports in old["imports"].items()),
            "whole unchanged forty-five-original producer manifest")
    result, auth = docs["FINITE97_CORE97_RESULT.json"], docs["FINITE97_CORE97_AUTHENTICATION.json"]
    comparison, locators = docs["FINITE97_CORE97_AUTHENTICATION_COMPARISON.json"], docs["FINITE97_CORE97_OBJECT_LOCATORS.json"]
    handoff, readback = docs["FINITE97_CORE97_CUSTODY_HANDOFF.json"], docs["FINITE97_CORE97_COMMITTED_READBACKS.json"]
    release, publication = docs["FINITE97_CORE97_ROOT_RELEASE.json"], docs["FINITE97_CORE97_PUBLICATION.json"]
    require(result["schema"] == "p196-remaining97-core-two-source-verification-result-v1" and
            result["status"] == "REMAINING97_CORE_TWO_OFFICIAL_VERIFICATION_PASS" and
            result["subjects"] == FINITE97_CORE97_SUBJECTS and
            result["activation"] == FINITE97_CORE97_ACTIVATION and
            result["toolchain"] == FINITE97_CORE97_TOOLCHAIN and
            result["official_subjects"] == result["native_invocations"] == 2 and result["restored_original_count"] == 45 and
            result["old_source_compiles"] == result["old_proof_replays"] == result["old_kernel_object_keys_recomputed"] ==
            result["original_actions_artifact_downloads"] == 0 and
            result["canonical_acceptance"] is False and result["ledger_changed"] is False,
            "complete exact successful Core97 producer result")
    require(auth["schema"] == "p196-core97-proof-repair-original-authentication-v1" and
            auth["status"] == comparison["status"] == "AUTHENTICATED_ORIGINAL_TWO_SOURCE_OFFICIAL_PASS" and
            auth["original_identity"] == FINITE97_CORE97_IDENTITY and
            auth["original_result"] == FINITE97_CURRENT_METADATA_BINDINGS["FINITE97_CORE97_RESULT.json"] and
            auth["comparison"] == FINITE97_CURRENT_METADATA_BINDINGS["FINITE97_CORE97_AUTHENTICATION_COMPARISON.json"] and
            auth["checks"] == auth["checks_passed"] == comparison["checks_total"] ==
            comparison["checks_passed"] == len(comparison["checks"]) == 205 and
            all(row["pass"] is True for row in comparison["checks"]) and auth["failures"] == comparison["failures"] == [] and
            auth["outcome"] == {"invoked": 2, "passed": 2, "failed": 0, "blocked": 0} and auth["scope"] == old["scope"] and
            auth["restoration"] == FINITE97_CURRENT_METADATA_BINDINGS["FINITE97_CORE97_SOURCE_RESTORATION.json"] and
            auth["original_log_requests"] == auth["parser_invocations"] == 1 and auth["raw_gzip_decodes"] == 0 and
            auth["canonical_acceptance"] is False and auth["ledger_adoption"] is False,
            "closed205 authentication, complete producer manifest and consumed sole intake")
    custody = FINITE97_CORE97_CUSTODY
    require(handoff["candidate"] == release["candidate"] == publication["candidate"] == readback["candidate"] == custody["candidate"] and
            handoff["tree"] == release["tree"] == publication["tree"] == readback["root"] == custody["tree"] and
            handoff["sole_parent"] == release["sole_parent"] == publication["sole_parent"] == FINITE97_CORE97_IDENTITY["head"] and
            release["reference"] == publication["reference"] == handoff["proposed_reference"] == custody["reference"] and
            release["status"] == "CLOSED_EXACT_DATA_ONLY_PUBLICATION_RELEASE" and release["checks"] == 90 and release["failures"] == 0 and
            release["handoff"] == FINITE97_CURRENT_METADATA_BINDINGS["FINITE97_CORE97_CUSTODY_HANDOFF.json"] and
            release["readbacks"] == FINITE97_CURRENT_METADATA_BINDINGS["FINITE97_CORE97_COMMITTED_READBACKS.json"] and
            publication["status"] == "PUBLISHED_EXACT_REVIEWED_DATA_ONLY_EVIDENCE_REFERENCE" and
            publication["postread"]["object"]["sha"] == custody["candidate"] and
            publication["root_release"] == FINITE97_CURRENT_METADATA_BINDINGS["FINITE97_CORE97_ROOT_RELEASE.json"] and
            publication["create_calls"] == 1 and publication["force"] is False,
            "exact independently released and published Core97 custody")
    require(handoff["authentication"] == release["authentication"] == publication["authentication"] == locators["authentication"] ==
            FINITE97_CURRENT_METADATA_BINDINGS["FINITE97_CORE97_AUTHENTICATION.json"] and
            handoff["result"] == publication["result"] == locators["result"] ==
            FINITE97_CURRENT_METADATA_BINDINGS["FINITE97_CORE97_RESULT.json"] and
            handoff["object_locators"] == publication["object_locators"] ==
            FINITE97_CURRENT_METADATA_BINDINGS["FINITE97_CORE97_OBJECT_LOCATORS.json"] and
            len(readback["files"]) == len({row["path"] for row in readback["files"]}) == 31 and
            sum(row["encoding"] == "base64" for row in readback["files"]) == 2 and
            all(row["ref"] == custody["candidate"] and row["status"] ==
                ("REMOTE_COMMITTED_BASE64_FULL_READBACK" if row["encoding"] == "base64"
                 else "REMOTE_COMMITTED_TEXT_FULL_READBACK") for row in readback["files"]) and
            handoff["raw_gzip_decodes"] == publication["raw_gzip_decodes"] == locators["raw_gzip_decodes"] == 0 and
            handoff["raw_installations"] == publication["raw_installations"] == locators["raw_installations"] == 0 and
            locators["raw_identity_verified"] is False and publication["raw_before_install_mandatory"] is True and
            publication["canonical_acceptance"] is False and publication["ledger_adoption"] is False,
            "all committed source/object evidence retained; raw verification remains mandatory")
    full = {row["module"]: row for row in result["subjects"]}
    authenticated = {row["module"]: row for row in auth["subjects"]}
    located = {row["module"]: row for row in locators["objects"]}
    core_modules = list(FINITE97_CURRENT_MODULES)[1:]
    require(len(full) == len(authenticated) == len(located) == 2 and
            set(full) == set(authenticated) == set(located) == set(core_modules) and
            result["successful_subjects"] == sorted(core_modules), "exact two accepted Core97 imports")
    selected = {}
    for module in core_modules:
        subject, record, locator, row = full[module], authenticated[module], located[module], current[module]
        process, audit = subject["execution"], subject["axioms"]
        old_subject = next(item for item in old["subjects"] if item["module"] == module)
        require(subject["status"] == record["status"] == locator["status"] == row["qualification"] ==
                "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                row["source"] == subject["source"] == record["source"] == locator["source"] == old_subject["source"] and
                subject["source_git_blob"] == row["source"]["git_blob"] and
                row["object"] == subject["object"] == subject["retained_original_object"] == record["raw_object"] == locator["raw_object"] and
                row["original_execution"] == process == record["execution"] == locator["execution"] and
                row["printed_axioms"] == audit == record["axioms"] == locator["axioms"] and
                subject["source_changed"] == record["source_changed"] == locator["source_changed"] and
                subject["prior_status"] == record["prior_status"] == locator["prior_status"] and
                process["returncode"] == 0 and process["termination"] is None and
                process["wall_limit_seconds"] == 1200 and process["address_space_limit_bytes"] == 6442450944 and
                0 <= process["elapsed_seconds"] <= 1200 and process["peak_rss_kib"] > 0 and
                [item["declaration"] for item in audit] == old_subject["axiom_commands"] and
                len(audit) == 2 and all(set(item["axioms"]) <= ALLOWED_AXIOMS for item in audit) and
                manifest["imports"][module] == old_subject["imports"] == locator["imports"],
                "exact source, process, cost and four allowed original audits")
        require(row["transport"]["kind"] == "gzip" and
                row["transport"]["pin"] == record["compressed_original"] == locator["compressed_original"] == locator["transport"]["pin"] and
                row["original_envelope"] == record["original_envelope"] == locator["original_envelope"] and
                row["transport"]["retained_commit"] == custody["candidate"] and locator["transport"]["retained_commit"] is None and
                row["transport"]["retained_path"] == locator["transport"]["retained_path"] and
                any(item["path"] == row["transport"]["retained_path"] and item["pin"] == row["transport"]["pin"] and
                    item["canonical_base64_equal"] is True for item in readback["files"] if item["encoding"] == "base64") and
                row["raw_identity_verified"] is False and row["installed"] is False,
                "published exact compressed bytes; no unverified raw installation")
        selected[module] = {"module": module, "source": row["source"], "object": row["object"],
            "transport": row["transport"], "original_execution": process, "printed_axioms": audit,
            "batch": "core97", "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL"}
    guard_docs = {}
    for filename in ("CORE97_GUARD4_RESULT.json", "CORE97_GUARD4_AUTHENTICATION.json", "CORE97_GUARD4_OBJECT_LOCATORS.json"):
        data = (gate / filename).read_bytes()
        verify_bytes(data, CORE97_ADDITIONAL_METADATA_BINDINGS[filename], "inherited Guard4 metadata")
        guard_docs[filename] = strict_json(data)
    module = FINITE97_CURRENT_MODULES[0]
    row = current[module]
    subject = next(item for item in guard_docs["CORE97_GUARD4_RESULT.json"]["subjects"] if item["module"] == module)
    record = next(item for item in guard_docs["CORE97_GUARD4_AUTHENTICATION.json"]["successful_subjects"] if item["module"] == module)
    locator = next(item for item in guard_docs["CORE97_GUARD4_OBJECT_LOCATORS.json"]["objects"] if item["module"] == module)
    require(inherited["additional_pre_install_metadata_authentication"]["status"] ==
            "TWO_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING" and
            subject["status"] == row["qualification"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
            row["source"] == subject["source"] == record["source"] == locator["source"] and
            row["object"] == subject["object"] == record["object"] == locator["raw_object"] and
            row["original_execution"] == subject["execution"] == record["execution"] == locator["original_execution"] and
            row["printed_axioms"] == subject["axioms"] == record["printed_axioms"] == locator["printed_axioms"] == [] and
            row["original_envelope"] == record["original_envelope"] == locator["envelope"] and
            row["transport"]["kind"] == "gzip" and row["transport"]["pin"] == record["compressed_original"] == locator["compressed"] and
            row["transport"]["retained_path"] == locator["compressed_path"] and
            row["transport"]["retained_commit"] == manifest["prior_additional_verifications"]["guard4"]["custody"]["commit"] and
            row["raw_identity_verified"] is False and row["installed"] is False,
            "Data import selected from the unchanged fully authenticated Guard4 history")
    selected[module] = {"module": module, "source": row["source"], "object": row["object"],
        "transport": row["transport"], "original_execution": row["original_execution"],
        "printed_axioms": [], "batch": "guard4", "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL"}
    objects = inherited["objects"] + [selected[module] for module in FINITE97_CURRENT_MODULES]
    require(len(objects) == len({row["module"] for row in objects}) == 8 and
            all(row["source"] == current[row["module"]]["source"] and row["object"] == current[row["module"]]["object"] and
                row["transport"] == current[row["module"]]["transport"] and
                row["raw_decode_and_identity_verification"] == "REQUIRED_BEFORE_INSTALL" for row in objects) and
            not set(inherited["historical_only_modules"]).intersection(row["module"] for row in objects),
            "eight current recent imports; historical Local2 remains metadata only")
    receipt = {"schema": "p196-remaining97-finite36-current-original-authentication-v1",
        "status": "EIGHT_CURRENT_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
        "objects": objects, "selected_originals": 8, "new_selected_originals": 3,
        "historical_core97_original_authentication": inherited, "current_api": FINITE97_CURRENT_ORIGINALS_API,
        "current_metadata_bindings": FINITE97_CURRENT_METADATA_BINDINGS,
        "historical_only_modules": inherited["historical_only_modules"], "historical_only_payloads_restored": False,
        "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL", "source_or_native_invocations": 0,
        "canonical_acceptance": False, "ledger_adoption": False}
    atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json", receipt)
    return receipt

def main():
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "p196-remaining97-finite36-source-evidence"
    require(not output.exists(), "existing run output refused")
    output.mkdir(parents=True)
    work = Path(os.environ["RUNNER_TEMP"]) / "p196-remaining97-finite36-source-work"
    result = {"schema": "p196-remaining97-finite36-source-verification-result-v1", "status": "SETUP_STARTED",
        "official_subjects": 36,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "canonical_acceptance": False, "ledger_changed": False,
        "subjects": [{"module": m, "source_git_blob": s, "prior_status": SUBJECT_PRIOR_STATUS[m],
                      "status": "NOT_INVOKED"} for m, s in SUBJECTS]}
    signal.signal(signal.SIGTERM, terminate)
    signal.signal(signal.SIGINT, terminate)
    atomic_json(output / "RESULT.json", result)
    exit_code = 2
    try:
        require(not work.exists(), "existing work directory refused")
        work.mkdir()
        gate = root / GATE / "gate"
        config_raw = (gate / "INPUTS.json").read_bytes()
        cfg = strict_json(config_raw)
        result["activation"] = validate_activation(config_raw, cfg, root)
        require(cfg["schema"] == "p196-remaining97-finite36-source-verification-inputs-v1", "configuration schema")
        require(cfg["source_checkpoint"] == "8e92a5ac2e4f901cc0e404bc7acbee3e8c96af0a",
                "source checkpoint")
        verify_bytes(Path(__file__).read_bytes(), cfg["controller"], "controller")
        verify_bytes((gate / "tests.py").read_bytes(), cfg["tests"], "controller fixtures")
        raw = (gate / "RESTORATION.json").read_bytes()
        verify_bytes(raw, cfg["restoration"], "restoration manifest")
        manifest = strict_json(raw)
        restored_modules = validate_scope(manifest)
        require(cfg["scope"] == manifest["scope"], "configuration and restoration scope")
        require(shutil.which("zstd") is not None and sys.version_info >= (3, 12),
                "Python3.12 and zstd prerequisites")
        (output / "INPUTS.original.json").write_bytes(config_raw)
        (output / "RESTORATION.original.json").write_bytes(raw)
        token = os.environ.get("GH_TOKEN", "")
        require(token, "read-only repository token missing")
        basis_raw = (gate / "OFFICIAL_AUTHENTICATION_BASIS.json").read_bytes()
        verify_bytes(basis_raw, OFFICIAL_AUTHENTICATION_BASIS, "official authentication basis")
        basis = strict_json(basis_raw)
        (output / "OFFICIAL_AUTHENTICATION_BASIS.original.json").write_bytes(basis_raw)
        prior_result_raw = git_blob(PRIOR_OFFICIAL_RESULT, token)
        prior_auth_raw = git_blob(PRIOR_OFFICIAL_AUTHENTICATION, token)
        earlier_manifest = dict(basis)
        earlier_manifest["prior_official"] = basis["prior_official"]["previous_prior_official"]
        earlier_reuse = authenticate_reused_official(
            earlier_manifest, strict_json(prior_result_raw), strict_json(prior_auth_raw))
        current_result_raw = git_blob(CURRENT_OFFICIAL_RESULT, token)
        current_auth_raw = git_blob(CURRENT_OFFICIAL_AUTHENTICATION, token)
        result["authenticated_prior_official_originals"] = authenticate_current_official(
            basis, strict_json(current_result_raw), strict_json(current_auth_raw), earlier_reuse)
        result["reused_official_originals"] = select_official_originals(
            manifest, basis, result["authenticated_prior_official_originals"])
        (output / "PRIOR_OFFICIAL_RESULT.json").write_bytes(prior_result_raw)
        (output / "PRIOR_OFFICIAL_AUTHENTICATION.json").write_bytes(prior_auth_raw)
        (output / "CURRENT_OFFICIAL_RESULT.json").write_bytes(current_result_raw)
        (output / "CURRENT_OFFICIAL_AUTHENTICATION.json").write_bytes(current_auth_raw)
        atomic_json(output / "OFFICIAL_ORIGINAL_REUSE.json", result["reused_official_originals"])
        atomic_json(output / "HISTORICAL_FOUR_ORIGINAL_AUTHENTICATION.json",
                    result["authenticated_prior_official_originals"])
        source_root, old_library, new_library = work / "src", work / "original-lib", work / "new-lib"
        source_root.mkdir()
        old_library.mkdir()
        new_library.mkdir()
        for subject in manifest["subjects"]:
            data = (root / GATE / subject["stored_source"]).read_bytes()
            verify_bytes(data, subject["source"], "selected source")
            destination = source_root / module_file(subject["module"], ".lean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            evidence_source = output / "sources" / (subject["module"] + ".lean.txt")
            evidence_source.parent.mkdir(parents=True, exist_ok=True)
            evidence_source.write_bytes(data)
        for review in manifest["source_reviews"]:
            data = git_blob(review, token)
            path = output / "source-reviews" / (review["git_blob"] + ".json")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        result["late_original"] = authenticate_late_original(manifest, gate, output)
        result["recent_originals"] = authenticate_finite97_originals(manifest, gate, output)
        result["historical_forward_original_row"] = HISTORICAL_FORWARD_ROW
        result["legacy_qualified_originals"] = []
        result["status"] = "RESTORING_ORIGINAL_IMPORTS"
        atomic_json(output / "RESULT.json", result)
        restore_started = time.monotonic()
        result["foundation"] = restore_foundation(manifest["foundation_bundle"], work, output,
                                                  old_library, token, restore_started + 1800)
        original_records = []
        recent_records = {row["module"]: row for row in result["recent_originals"]["objects"]}
        legacy_records = {row["module"]: row for row in LEGACY_QUALIFIED_ROWS}
        for row in manifest["original_objects"]:
            require(time.monotonic()-restore_started <= 1800, "original restoration wall limit")
            data = git_blob(row["transport"]["pin"], token)
            module = row["module"]
            if module in recent_records:
                recent = recent_records[module]
                require(recent["source"] == row["source"] and recent["object"] == row["object"] and
                        recent["transport"] == row["transport"],
                        "exact preauthenticated recent original import")
            elif module == LATE_MODULE:
                require(row == LATE_ORIGINAL_ROW, "exact previously authenticated Late original")
            else:
                require(legacy_records.get(module) == row, "exact unchanged legacy qualified original")
            original = decode_object(row["transport"], data, row["module"], row["object"], row["source"])
            copy_original(original, old_library / module_file(row["module"], ".olean"), row["object"])
            if module in recent_records:
                recent_records[module]["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"
                atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json", result["recent_originals"])
                if module == "P196.W20ScalarT240.ActualPrefixForward":
                    result["official_forward_original"] = {
                        "original": recent_records[module], "binding": FORWARD_PROVENANCE_BINDING,
                        "independent_release": FORWARD_PROVENANCE_REVIEW,
                        "historical_row": HISTORICAL_FORWARD_ROW,
                        "status": "OFFICIAL_PRODUCER_AND_IDENTICAL_RAW_OBJECT_VERIFIED_BEFORE_INSTALL",
                        "automatic_downstream_adoption": False,
                        "canonical_acceptance": False, "ledger_adoption": False}
                    atomic_json(output / "OFFICIAL_FORWARD_ORIGINAL_AUTHENTICATION.json",
                                result["official_forward_original"])
            elif module == LATE_MODULE:
                result["late_original"]["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"
                atomic_json(output / "LATE_ORIGINAL_AUTHENTICATION.json", result["late_original"])
            else:
                result["legacy_qualified_originals"].append({
                    "module": module, "basis_record": row,
                    "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL",
                    "qualification_changed": False, "official_producer_inferred": False})
                atomic_json(output / "LEGACY_QUALIFIED_ORIGINALS.json", result["legacy_qualified_originals"])
            original_records.append({"module": row["module"], "source": row["source"],
                "object": row["object"], "transport": row["transport"]["pin"],
                "qualification": row["qualification"], "new_compile": False})
            atomic_json(output / "RESEARCH_RESTORATION.json",
                        {"status": "IN_PROGRESS", "restored": original_records})
        require(all(record["raw_decode_and_identity_verification"] == "EXACT_BEFORE_INSTALL"
                    for record in recent_records.values()) and len(recent_records) == 8,
                "all eight selected recent raw identities exact before installation")
        result["recent_originals"]["status"] = "ALL_EIGHT_SELECTED_ORIGINAL_RAW_IDENTITIES_EXACT_BEFORE_INSTALL"
        result["recent_originals"]["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"
        atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json", result["recent_originals"])
        actual_files = {p.relative_to(old_library).as_posix() for p in old_library.rglob("*") if p.is_file()}
        require(actual_files == {module_file(m, ".olean").as_posix() for m in restored_modules},
                "exact 48 restored import files")
        for path in old_library.rglob("*"):
            if path.is_dir():
                path.chmod(0o555)
        old_library.chmod(0o555)
        atomic_json(output / "RESEARCH_RESTORATION.json",
                    {"status": "EXACT_11_ORIGINALS_RESTORED", "restored": original_records,
                     "source_compiles": 0, "proof_replays": 0, "canonical_acceptance": False})
        result["restored_original_count"] = 48
        result["restored_recent_original_success_count"] = 8
        result["restored_legacy_qualified_original_count"] = 2
        result["restored_late_original_success_count"] = 1
        result["restored_prior_official_success_count"] = 0
        import_library = work / "import-lib"
        result["shared_import_root"] = prepare_shared_import_root(
            old_library, new_library, import_library, restored_modules, set(dict(SUBJECTS)))
        atomic_json(output / "IMPORT_ROOT.json", result["shared_import_root"])
        lean, toolchain = download_toolchain(cfg["toolchain"], work, output, token)
        result["toolchain"] = toolchain
        result["status"] = "VERIFYING_THIRTY_SIX_REMAINING97_FINITE_SOURCES"
        atomic_json(output / "RESULT.json", result)
        env = dict(os.environ)
        env.pop("GH_TOKEN", None)
        env.pop("GITHUB_TOKEN", None)
        env["LEAN_PATH"] = str(import_library)
        passed = set()
        subject_names = set(dict(SUBJECTS))
        for index, subject in enumerate(manifest["subjects"]):
            row = result["subjects"][index]
            module = subject["module"]
            prerequisites = subject_names.intersection(manifest["imports"][module])
            if not prerequisites <= passed:
                row.update(status="BLOCKED_BY_FAILED_SUBJECT", unmet_dependencies=sorted(prerequisites-passed))
                atomic_json(output / "RESULT.json", result)
                continue
            relative = module_file(module, ".lean")
            source = source_root / relative
            require(not (new_library / module_file(module, ".olean")).exists(), "subject object already exists")
            object_path = new_library / module_file(module, ".olean")
            object_path.parent.mkdir(parents=True, exist_ok=True)
            verify_bytes(source.read_bytes(), subject["source"], "pre-invocation source")
            directory = output / "subjects" / module
            directory.mkdir(parents=True)
            row.update(status="OFFICIAL_INVOCATION_STARTED", source=subject["source"],
                       prior_status=subject["prior_status"],
                       source_changed=(subject["source"]["git_blob"] != PREVIOUS_SOURCE_PINS[module]))
            atomic_json(output / "RESULT.json", result)
            atomic_json(directory / "STARTED.json", row)
            process = run_process([str(lean), "-j1", "-o", str(object_path), relative.as_posix()],
                source_root, env, directory / "STDOUT.txt", directory / "STDERR.txt",
                1200, 6442450944, 67108864, 33554432)
            row["execution"] = process
            atomic_json(directory / "PROCESS.json", process)
            atomic_json(output / "RESULT.json", result)
            verify_bytes(source.read_bytes(), subject["source"], "post-invocation source")
            if process["returncode"] != 0 or process["termination"] is not None:
                row["status"] = "OFFICIAL_COMPILE_FAILED"
                if object_path.exists():
                    row["partial_object"] = pin_file(object_path)
                    shutil.copyfile(object_path, directory / "PARTIAL_UNACCEPTED.olean.bin")
                    object_path.unlink()
            else:
                require(object_path.is_file(), "successful compiler output missing")
                data = object_path.read_bytes()
                require(len(data) <= 67108864, "subject object size limit")
                row["object"] = pin_bytes(data)
                retained_object = directory / "ORIGINAL.olean.bin"
                shutil.copyfile(object_path, retained_object)
                require(pin_file(retained_object) == row["object"], "retained original object copy")
                retained_object.chmod(0o444)
                row["retained_original_object"] = row["object"]
                try:
                    audit = audit_axioms((directory / "STDOUT.txt").read_text(),
                                         module, subject["axiom_commands"])
                    object_path.chmod(0o444)
                    row.update(status="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS", axioms=audit)
                    passed.add(module)
                except BaseException as error:
                    if isinstance(error, (KeyboardInterrupt, SystemExit)) or (
                            isinstance(error, RuntimeError) and
                            str(error).startswith("controller interrupted by signal ")):
                        raise
                    passed.discard(module)
                    row.update(status="OFFICIAL_AXIOM_OUTPUT_REJECTED", audit_error=str(error))
                    object_path.unlink()
                atomic_json(directory / "ORIGINAL_OBJECT.json",
                            original_envelope(data, module, subject["source"], process))
            row["retained_log_copies"] = [
                emit_retained_text("stdout", module, directory / "STDOUT.txt", 2 * 1024 * 1024),
                emit_retained_text("stderr", module, directory / "STDERR.txt", 2 * 1024 * 1024)]
            if (directory / "ORIGINAL_OBJECT.json").is_file():
                row["retained_log_copies"].append(emit_retained_text(
                    "original_object_envelope", module, directory / "ORIGINAL_OBJECT.json",
                    8 * 1024 * 1024))
            atomic_json(directory / "EXECUTION.json", row)
            atomic_json(output / "RESULT.json", result)
        result["status"] = "REMAINING97_FINITE36_OFFICIAL_VERIFICATION_PASS" if len(passed) == 36 else "SUBJECT_FAILURES_PRESERVED"
        result["successful_subjects"] = sorted(passed)
        result["verified_original_cohort"] = sorted(passed | set(SELECTED_OFFICIAL_MODULES))
        result["native_invocations"] = sum("execution" in row for row in result["subjects"])
        exit_code = 0 if len(passed) == 36 else 1
    except BaseException as error:
        result["status"] = "STOPPED_WITH_PRESERVED_EVIDENCE"
        result["error"] = {"type": type(error).__name__, "message": str(error)}
        (output / "CONTROLLER_TRACEBACK.txt").write_text(traceback.format_exc())
    finally:
        for pid in tuple(ACTIVE):
            kill_group(pid)
        result["controller_elapsed_seconds"] = time.monotonic()-START
        result["github_metadata_or_retained_blob_requests"] = len(HTTP_CALLS)
        result["original_actions_artifact_downloads"] = 0
        result["permanent_intake_owner"] = "runtime_setup; one original outcome intake after this job"
        atomic_json(output / "HTTP_READS.json", HTTP_CALLS)
        atomic_json(output / "RESULT.json", result)
        encoded = base64.b64encode((output / "RESULT.json").read_bytes()).decode()
        require(len(encoded) <= 2 * 1024 * 1024, "result envelope limit")
        print("P196_REMAINING97_FINITE36_SOURCE_RESULT_BASE64=" + encoded, flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
