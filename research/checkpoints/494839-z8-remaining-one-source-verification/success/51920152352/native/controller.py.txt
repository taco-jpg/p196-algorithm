#!/usr/bin/env python3
"""Verify only the repaired z8 actual source using the retained finite original."""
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
BRANCH = "ci/494839-z8-remaining-one-source-verification"
WORKFLOW = ".github/workflows/p196_z8_remaining_one_source_verification.yml"
GATE = "research/checkpoints/494839-z8-remaining-one-source-verification"
SUBJECTS = (
    ("P196.W20ScalarT240.Terminal20TwelveTwelfthEightCut", "e821c20da6c394f4289320fbd4f18f055dbcc7be"),
)
PREVIOUS_SOURCE_PINS = {
    "P196.W20ScalarT240.Terminal20TwelveTwelfthEightCut":
        "bf0a2d12b215332d467b9e9d0534b73f0a2a119c"
}
OFFICIAL_AUTHENTICATION_BASIS = {
    "git_blob": "94bde0aed28def17d7f73a6892972297475c6bfc",
    "bytes": 367622,
    "sha256": "f0fa1798c2473d63a63b1e59805ab8f3708ca1563fb77303456c0cf1b86f5d5e"
}
SELECTED_OFFICIAL_MODULES = (
    "P196.W20ScalarT240.Terminal20TwelveFiveOneForced",
    "P196.W20ScalarT240.Terminal20TwelveWidthTwelve",
)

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

Z8_ORIGINAL_RESULT = json.loads(r'''{
    "git_blob": "b571d0ff85362b3197dd33c57fac778bb9c1a319",
    "bytes": 136020,
    "sha256": "3f2009d7f034b31a1ac3311a7434d07f232bc849f0a7a8825d0c2ce0068c1ac9"
}''')
Z8_ORIGINAL_AUTHENTICATION = json.loads(r'''{
    "git_blob": "0161ec0e473c4516b4e2060de68f4edfe1603c41",
    "bytes": 17032,
    "sha256": "5f2f1b69753eeccc2871ab88d5cea32d4ccea3afd292b5b3b0c67b4852d827da"
}''')
Z8_ORIGINAL_RETENTION = json.loads(r'''{
    "git_blob": "f81a3a6d79f0724086bd64cb2e91a71a0f1ede0e",
    "bytes": 7933,
    "sha256": "cc07d084da81cbb4c4076e3974ba0420e1ec6d3f904a0c4772cb44ed229f07c4"
}''')
Z8_CUSTODY_PUBLICATION = json.loads(r'''{
    "git_blob": "d883e519fcba7b04f1069e337753c6fae7361cd1",
    "bytes": 1874,
    "sha256": "a3a3d30023baf0ddd7182a97f0a67c2c6a7aac0c675eadcbbf133b733c0a725c"
}''')
Z8_ORIGINAL_IDENTITY = json.loads(r'''{
    "run_id": 51911198067,
    "attempt": 1,
    "job_id": 160496652847,
    "head_sha": "710fd725b84babfe77044d5fc4509f10ac078de2",
    "workflow": ".github/workflows/p196_z8_source_verification.yml",
    "branch": "ci/494839-z8-source-verification"
}''')
Z8_FINITE_MODULE = "P196.W20ScalarT240.Terminal21EighteenTo36Trees"
Z8_FINITE_SOURCE = json.loads(r'''{
    "bytes": 25964,
    "git_blob": "90d4c8017a29911003a79281959b476f3ca5cea6",
    "sha256": "e0be520ee62aad9691a699a45b95456b9e7bfa39c8f2956fe44ab20022ce0c34"
}''')
Z8_FINITE_OBJECT = json.loads(r'''{
    "bytes": 3187808,
    "git_blob": "f9c6cfa20b3d021672842e512a856090abb45f9b",
    "sha256": "4b87db089aa2abee9d1db23f41cf9a9f861cf202e64986f1bb16fbbbcc55f0b3"
}''')
Z8_FINITE_GZIP = json.loads(r'''{
    "git_blob": "19081e387c104890d7e736e73751c04a70192bc8",
    "bytes": 747790,
    "sha256": "e402899e37979511ee3244cf992ead689e3fd610f79429478ce314bc5be0e38e"
}''')
Z8_FINITE_ORIGINAL_COST = 13.833713558999989
Z8_FINITE_AXIOM_COMMANDS = json.loads(r'''[
    "W20ScalarT240.Terminal21EighteenTo36Trees.seedCover",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step21",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step22",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step23",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step24",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step25",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step26",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step27",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step28",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step29",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step30",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step31",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step32",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step33",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step34",
    "W20ScalarT240.Terminal21EighteenTo36Trees.step35",
    "W20ScalarT240.Terminal21EighteenTo36Trees.finalFifths",
    "W20ScalarT240.Terminal21EighteenTo36Trees.phase20EightRaw"
]''')
Z8_FINITE_TRANSPORT = json.loads(r'''{
    "kind": "gzip",
    "pin": {
        "git_blob": "19081e387c104890d7e736e73751c04a70192bc8",
        "bytes": 747790,
        "sha256": "e402899e37979511ee3244cf992ead689e3fd610f79429478ce314bc5be0e38e"
    },
    "retained_commit": "a6e987b6bc47ab655d18c62b494f96b0446d4ea9",
    "retained_path": "research/checkpoints/494839-z8-source-verification/failure/51911198067/subjects/P196.W20ScalarT240.Terminal21EighteenTo36Trees/ORIGINAL.olean.gz",
    "custody_manifest": {
        "git_blob": "f81a3a6d79f0724086bd64cb2e91a71a0f1ede0e",
        "bytes": 7933,
        "sha256": "cc07d084da81cbb4c4076e3974ba0420e1ec6d3f904a0c4772cb44ed229f07c4"
    },
    "authentication": {
        "git_blob": "0161ec0e473c4516b4e2060de68f4edfe1603c41",
        "bytes": 17032,
        "sha256": "5f2f1b69753eeccc2871ab88d5cea32d4ccea3afd292b5b3b0c67b4852d827da"
    },
    "reference_publication": {
        "git_blob": "d883e519fcba7b04f1069e337753c6fae7361cd1",
        "bytes": 1874,
        "sha256": "a3a3d30023baf0ddd7182a97f0a67c2c6a7aac0c675eadcbbf133b733c0a725c"
    }
}''')
Z8_FAILED_SOURCE = json.loads(r'''{
    "bytes": 14572,
    "git_blob": "bf0a2d12b215332d467b9e9d0534b73f0a2a119c",
    "sha256": "cd3e8afc038d13f7cc512026e16143f718bcd901608f0c2da1a8d40cee8b1150"
}''')
Z8_FAILED_ORIGINAL_COST = 1.2567103300000042
Z8_CUSTODY_COMMIT = "a6e987b6bc47ab655d18c62b494f96b0446d4ea9"
Z8_CUSTODY_PREFIX = "research/checkpoints/494839-z8-source-verification/failure/51911198067"
Z8_PRIOR_VERIFICATION = json.loads(r'''{
    "schema": "p196-z8-prior-verification-original-custody-v1",
    "previous_restoration": {
        "git_blob": "798ed8611ef17f95c940cd0c2c344b1d0d4d87c6",
        "bytes": 339597,
        "sha256": "89c9570d5e6e3ecf3552a1fafc18eba4d5f069a28c6a4cf1cbd2ba021e54b99b"
    },
    "previous_metadata_peer": {
        "git_blob": "75492e0f01882b7769214d7e6d23c486fa204480",
        "bytes": 4749,
        "sha256": "6dfd55a255655ad96bd58aab0cfcd398af0ab7899a7c3ac2df26d26750f5db3a"
    },
    "original": {
        "run_id": 51911198067,
        "attempt": 1,
        "job_id": 160496652847,
        "head_sha": "710fd725b84babfe77044d5fc4509f10ac078de2",
        "workflow": ".github/workflows/p196_z8_source_verification.yml",
        "branch": "ci/494839-z8-source-verification"
    },
    "result": {
        "git_blob": "b571d0ff85362b3197dd33c57fac778bb9c1a319",
        "bytes": 136020,
        "sha256": "3f2009d7f034b31a1ac3311a7434d07f232bc849f0a7a8825d0c2ce0068c1ac9"
    },
    "authentication": {
        "git_blob": "0161ec0e473c4516b4e2060de68f4edfe1603c41",
        "bytes": 17032,
        "sha256": "5f2f1b69753eeccc2871ab88d5cea32d4ccea3afd292b5b3b0c67b4852d827da"
    },
    "original_job_log": {
        "git_blob": "268ba0047ab311df9e0763a24bb3fd575157021c",
        "bytes": 2011490,
        "sha256": "daa27e3a1eed98293fcec9b7e38d50d34a577884a9ef1dc772eaf2fa4db889d1"
    },
    "original_artifact_metadata": {
        "git_blob": "5403419f36f3cdc4f785bd5f305e9c99eded7412",
        "bytes": 867,
        "sha256": "708bd5b4f4bac0d8f051326d667526a5610fba4d9fe622c47e71cfe8183ad241"
    },
    "original_artifact_unacquired": true,
    "custody": {
        "commit": "a6e987b6bc47ab655d18c62b494f96b0446d4ea9",
        "tree": "a7a1b0845aeb671ce948a7dc73eecbb61912914d",
        "sole_parent": "710fd725b84babfe77044d5fc4509f10ac078de2",
        "owned_prefix": "research/checkpoints/494839-z8-source-verification/failure/51911198067",
        "owned_tree": "c56ed928fee3e6931d98123f8c5e3316bccc9b1e",
        "owned_files": 30,
        "manifest": {
            "git_blob": "f81a3a6d79f0724086bd64cb2e91a71a0f1ede0e",
            "bytes": 7933,
            "sha256": "cc07d084da81cbb4c4076e3974ba0420e1ec6d3f904a0c4772cb44ed229f07c4"
        },
        "boundary": {
            "git_blob": "c6340693ec049e430ee94d92315a243b10ebfb75",
            "bytes": 31627,
            "sha256": "22f56b389e23a50b344b319006db04757a610c5baec0ac5b6936eff3ce2ff9a3"
        },
        "handoff": {
            "git_blob": "9db1f6f26c74dc3c5aa4641ffdcec1bfd8203b17",
            "bytes": 14608,
            "sha256": "74c597a819c3482b57f363e77207fd82a4dc6614773304e771fc48c8dbf20004"
        },
        "reference_publication": {
            "git_blob": "d883e519fcba7b04f1069e337753c6fae7361cd1",
            "bytes": 1874,
            "sha256": "a3a3d30023baf0ddd7182a97f0a67c2c6a7aac0c675eadcbbf133b733c0a725c"
        }
    },
    "successful_original": {
        "axioms": [
            {
                "axioms": [],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.seedCover"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step21"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step22"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step23"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step24"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step25"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step26"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step27"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step28"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step29"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step30"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step31"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step32"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step33"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step34"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.step35"
            },
            {
                "axioms": [
                    "propext",
                    "Quot.sound"
                ],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.finalFifths"
            },
            {
                "axioms": [],
                "declaration": "W20ScalarT240.Terminal21EighteenTo36Trees.phase20EightRaw"
            }
        ],
        "execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-z8-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-z8-source-work/new-lib/P196/W20ScalarT240/Terminal21EighteenTo36Trees.olean",
                "P196/W20ScalarT240/Terminal21EighteenTo36Trees.lean"
            ],
            "elapsed_seconds": 13.833713558999989,
            "peak_rss_kib": 1146456,
            "returncode": 0,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 1651,
                "git_blob": "88611b55fdd5fe6ae9f6aa89e4675f96e8ada0b5",
                "sha256": "2dc184539de2161cae42f9b5b6ff1b8148933c5b4906e0babac0a3de5b4ffbb2"
            },
            "system_seconds": 0.142,
            "termination": null,
            "user_seconds": 13.680067,
            "wall_limit_seconds": 1200
        },
        "module": "P196.W20ScalarT240.Terminal21EighteenTo36Trees",
        "object": {
            "bytes": 3187808,
            "git_blob": "f9c6cfa20b3d021672842e512a856090abb45f9b",
            "sha256": "4b87db089aa2abee9d1db23f41cf9a9f861cf202e64986f1bb16fbbbcc55f0b3"
        },
        "prior_status": "NOT_INVOKED",
        "retained_log_copies": [
            {
                "kind": "stdout",
                "log_emitted": true,
                "module": "P196.W20ScalarT240.Terminal21EighteenTo36Trees",
                "part_byte_limit": 262144,
                "part_pins": [
                    {
                        "bytes": 1651,
                        "git_blob": "88611b55fdd5fe6ae9f6aa89e4675f96e8ada0b5",
                        "index": 0,
                        "sha256": "2dc184539de2161cae42f9b5b6ff1b8148933c5b4906e0babac0a3de5b4ffbb2"
                    }
                ],
                "parts": 1,
                "schema": "p196-z8-retained-text-parts-v1",
                "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "whole": {
                    "bytes": 1651,
                    "git_blob": "88611b55fdd5fe6ae9f6aa89e4675f96e8ada0b5",
                    "sha256": "2dc184539de2161cae42f9b5b6ff1b8148933c5b4906e0babac0a3de5b4ffbb2"
                }
            },
            {
                "kind": "stderr",
                "log_emitted": true,
                "module": "P196.W20ScalarT240.Terminal21EighteenTo36Trees",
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
                "schema": "p196-z8-retained-text-parts-v1",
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
                "module": "P196.W20ScalarT240.Terminal21EighteenTo36Trees",
                "part_byte_limit": 262144,
                "part_pins": [
                    {
                        "bytes": 262144,
                        "git_blob": "59d0f8e1fb8fb8c5c592c30c37eb965e8203c19c",
                        "index": 0,
                        "sha256": "6a26ddd881188e3bee60202e89bb9090374b610962c3ec4e2d42754869c05eb0"
                    },
                    {
                        "bytes": 262144,
                        "git_blob": "2fc59e1a2d113254005aa50bf99e19e708967d68",
                        "index": 1,
                        "sha256": "f694fd3cec508f921ea7324a171b64fa8acaf07f1ab4c69af1c22f081008215a"
                    },
                    {
                        "bytes": 262144,
                        "git_blob": "768ca3093ae5228f373fc5f6234393e47da81c58",
                        "index": 2,
                        "sha256": "7a9cf1ee3bf71e9c3fd0e0683a4f77e7de9258da6cc69487dbb7f3b50ff17f7a"
                    },
                    {
                        "bytes": 212376,
                        "git_blob": "9faac66ce78dfa4cba09f97ef0f740715c30db80",
                        "index": 3,
                        "sha256": "c8860927d3607ae45f3d8e570e6a877ba6f53e824e8a7fe483fb289bd4c3c950"
                    }
                ],
                "parts": 4,
                "schema": "p196-z8-retained-text-parts-v1",
                "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "whole": {
                    "bytes": 998808,
                    "git_blob": "f0f32bdb2f0d8552058eff6e8785b097e16e65c3",
                    "sha256": "dcfe4d612528a4780e0483f22e7398caba82eb36eb8a78fc5e35d5c1cffd8ef6"
                }
            }
        ],
        "retained_original_object": {
            "bytes": 3187808,
            "git_blob": "f9c6cfa20b3d021672842e512a856090abb45f9b",
            "sha256": "4b87db089aa2abee9d1db23f41cf9a9f861cf202e64986f1bb16fbbbcc55f0b3"
        },
        "source": {
            "bytes": 25964,
            "git_blob": "90d4c8017a29911003a79281959b476f3ca5cea6",
            "sha256": "e0be520ee62aad9691a699a45b95456b9e7bfa39c8f2956fe44ab20022ce0c34"
        },
        "source_changed": false,
        "source_git_blob": "90d4c8017a29911003a79281959b476f3ca5cea6",
        "status": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"
    },
    "failed_original": {
        "execution": {
            "address_space_limit_bytes": 6442450944,
            "command": [
                "/home/runner/work/_temp/p196-z8-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "-j1",
                "-o",
                "/home/runner/work/_temp/p196-z8-source-work/new-lib/P196/W20ScalarT240/Terminal20TwelveTwelfthEightCut.olean",
                "P196/W20ScalarT240/Terminal20TwelveTwelfthEightCut.lean"
            ],
            "elapsed_seconds": 1.2567103300000042,
            "peak_rss_kib": 741604,
            "returncode": 1,
            "stderr": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "stdout": {
                "bytes": 5127,
                "git_blob": "aac86641482d5bbb1377ca30c7d4ee504d22c0af",
                "sha256": "814d299a3eca03ba6937299f77992e8873d239ba277acc538c63c404dc4c0cf2"
            },
            "system_seconds": 0.06798599999999999,
            "termination": null,
            "user_seconds": 1.137775,
            "wall_limit_seconds": 1200
        },
        "module": "P196.W20ScalarT240.Terminal20TwelveTwelfthEightCut",
        "prior_status": "NOT_INVOKED",
        "retained_log_copies": [
            {
                "kind": "stdout",
                "log_emitted": true,
                "module": "P196.W20ScalarT240.Terminal20TwelveTwelfthEightCut",
                "part_byte_limit": 262144,
                "part_pins": [
                    {
                        "bytes": 5127,
                        "git_blob": "aac86641482d5bbb1377ca30c7d4ee504d22c0af",
                        "index": 0,
                        "sha256": "814d299a3eca03ba6937299f77992e8873d239ba277acc538c63c404dc4c0cf2"
                    }
                ],
                "parts": 1,
                "schema": "p196-z8-retained-text-parts-v1",
                "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "whole": {
                    "bytes": 5127,
                    "git_blob": "aac86641482d5bbb1377ca30c7d4ee504d22c0af",
                    "sha256": "814d299a3eca03ba6937299f77992e8873d239ba277acc538c63c404dc4c0cf2"
                }
            },
            {
                "kind": "stderr",
                "log_emitted": true,
                "module": "P196.W20ScalarT240.Terminal20TwelveTwelfthEightCut",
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
                "schema": "p196-z8-retained-text-parts-v1",
                "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "whole": {
                    "bytes": 0,
                    "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                    "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
                }
            }
        ],
        "source": {
            "bytes": 14572,
            "git_blob": "bf0a2d12b215332d467b9e9d0534b73f0a2a119c",
            "sha256": "cd3e8afc038d13f7cc512026e16143f718bcd901608f0c2da1a8d40cee8b1150"
        },
        "source_changed": false,
        "source_git_blob": "bf0a2d12b215332d467b9e9d0534b73f0a2a119c",
        "status": "OFFICIAL_COMPILE_FAILED"
    },
    "original_object_restoration": {
        "module": "P196.W20ScalarT240.Terminal21EighteenTo36Trees",
        "source": {
            "bytes": 25964,
            "git_blob": "90d4c8017a29911003a79281959b476f3ca5cea6",
            "sha256": "e0be520ee62aad9691a699a45b95456b9e7bfa39c8f2956fe44ab20022ce0c34"
        },
        "object": {
            "bytes": 3187808,
            "git_blob": "f9c6cfa20b3d021672842e512a856090abb45f9b",
            "sha256": "4b87db089aa2abee9d1db23f41cf9a9f861cf202e64986f1bb16fbbbcc55f0b3"
        },
        "transport": {
            "kind": "gzip",
            "pin": {
                "git_blob": "19081e387c104890d7e736e73751c04a70192bc8",
                "bytes": 747790,
                "sha256": "e402899e37979511ee3244cf992ead689e3fd610f79429478ce314bc5be0e38e"
            },
            "retained_commit": "a6e987b6bc47ab655d18c62b494f96b0446d4ea9",
            "retained_path": "research/checkpoints/494839-z8-source-verification/failure/51911198067/subjects/P196.W20ScalarT240.Terminal21EighteenTo36Trees/ORIGINAL.olean.gz"
        },
        "original_envelope": {
            "pin": {
                "git_blob": "f0f32bdb2f0d8552058eff6e8785b097e16e65c3",
                "bytes": 998808,
                "sha256": "dcfe4d612528a4780e0483f22e7398caba82eb36eb8a78fc5e35d5c1cffd8ef6"
            },
            "retained_path": "research/checkpoints/494839-z8-source-verification/failure/51911198067/subjects/P196.W20ScalarT240.Terminal21EighteenTo36Trees/ORIGINAL_OBJECT.json"
        },
        "qualification": "Bounded gzip decoding and exact original bytes/SHA256/Git verification using the existing reviewed restoration decoder.",
        "raw_object_decoded_here": false
    },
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
                "/home/runner/work/_temp/p196-z8-source-work/official-lean.tar",
                "/home/runner/work/_temp/p196-z8-source-work/official-lean-4.19.0.tar.zst"
            ],
            "elapsed_seconds": 1.3070371959999818,
            "peak_rss_kib": 66228,
            "returncode": 0,
            "stderr": {
                "bytes": 92,
                "git_blob": "ee0bdc7eaed8e2c8741e8d4ceb14f7f850954aee",
                "sha256": "996beed4e386f03fb03d570231fdbe4151e8e0390e8e6591de71fdfc4ca64c4e"
            },
            "stdout": {
                "bytes": 0,
                "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
                "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "system_seconds": 0.540719,
            "termination": null,
            "user_seconds": 1.30101,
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
                "/home/runner/work/_temp/p196-z8-source-work/toolchain/lean-4.19.0-linux/bin/lean",
                "--version"
            ],
            "elapsed_seconds": 0.054211773999981006,
            "peak_rss_kib": 66904,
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
            "system_seconds": 0.007981,
            "termination": null,
            "user_seconds": 0.022945999999999998,
            "wall_limit_seconds": 30
        }
    },
    "source_repair": {
        "original": {
            "bytes": 14572,
            "git_blob": "bf0a2d12b215332d467b9e9d0534b73f0a2a119c",
            "sha256": "cd3e8afc038d13f7cc512026e16143f718bcd901608f0c2da1a8d40cee8b1150"
        },
        "current": {
            "git_blob": "e821c20da6c394f4289320fbd4f18f055dbcc7be",
            "bytes": 14602,
            "sha256": "731d8e764e1314cedcf4a9437e56ad108529f2d8fbddb1cfc67ab281fcdc5f99"
        },
        "delta": {
            "git_blob": "ed9366bb2363d559379ba936afb3c9649e442780",
            "bytes": 14358,
            "sha256": "f01a174b6f8e2f6077289064ce31ab9635e87b784577290438f65d06b57d5ec7"
        },
        "peer": {
            "git_blob": "7d6142d2cc60b90b547838ab7fc0bda2190040da",
            "bytes": 3934,
            "sha256": "0ac34c25339c04b9d3221003399ed37e2a13932904a46ce60773e1290c5f322a"
        },
        "comparison": {
            "git_blob": "9fad4c62db022c10e30c509953ebd5d1ecbb57ae",
            "bytes": 49754,
            "sha256": "33118a2b94d2bdb5ab65553a9ed6c6cf083fd3d8c359e16aaeb7e99953c1e8e3"
        },
        "changed_guard_targets": 15,
        "status": "NOT_INVOKED",
        "public_types_unchanged": true,
        "imports_unchanged": true
    },
    "historical_subjects": [
        {
            "module": "P196.W20ScalarT240.Terminal21EighteenTo36Trees",
            "source": {
                "git_blob": "90d4c8017a29911003a79281959b476f3ca5cea6",
                "bytes": 25964,
                "sha256": "e0be520ee62aad9691a699a45b95456b9e7bfa39c8f2956fe44ab20022ce0c34"
            },
            "stored_source": "source/P196/W20ScalarT240/Terminal21EighteenTo36Trees.lean.txt",
            "prior_status": "NOT_INVOKED",
            "axiom_commands": [
                "W20ScalarT240.Terminal21EighteenTo36Trees.seedCover",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step21",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step22",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step23",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step24",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step25",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step26",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step27",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step28",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step29",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step30",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step31",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step32",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step33",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step34",
                "W20ScalarT240.Terminal21EighteenTo36Trees.step35",
                "W20ScalarT240.Terminal21EighteenTo36Trees.finalFifths",
                "W20ScalarT240.Terminal21EighteenTo36Trees.phase20EightRaw"
            ]
        },
        {
            "module": "P196.W20ScalarT240.Terminal20TwelveTwelfthEightCut",
            "source": {
                "git_blob": "bf0a2d12b215332d467b9e9d0534b73f0a2a119c",
                "bytes": 14572,
                "sha256": "cd3e8afc038d13f7cc512026e16143f718bcd901608f0c2da1a8d40cee8b1150"
            },
            "stored_source": "source/P196/W20ScalarT240/Terminal20TwelveTwelfthEightCut.lean.txt",
            "prior_status": "NOT_INVOKED",
            "axiom_commands": [
                "W20ScalarT240.Terminal20TwelveTwelfthEightCut.caps_phase21_eighteen_phase36_fifth_profile",
                "W20ScalarT240.Terminal20TwelveTwelfthEightCut.caps_phase21_eighteen_phase36_fifteen_impossible",
                "W20ScalarT240.Terminal20TwelveTwelfthEightCut.caps_phase20_low_twelve_twelfth_not_eight"
            ]
        }
    ],
    "historical_notes": [
        "Only the two exact z8 source modules are new compilation subjects, in the listed order. Both remain NOT_INVOKED.",
        "All 58 foundation selections, 113 other original-object rows, all 173 import records, exact original costs and every inherited resource limit remain unchanged by value.",
        "The full previous official metadata and four-success authentication basis remain preserved. Only FiveOneForced and WidthTwelve are selected for original-object installation; unrelated successful phase45 objects are neither installed nor invoked.",
        "Existing qualified research-object provenance remains unchanged. Importing those originals does not authenticate their older compiler distributions.",
        "This is frozen restoration metadata. Controller, fixtures, workflow, final tree and activation are separate pending tasks; canonical acceptance and ledger adoption remain false."
    ],
    "historical_author_checks": {
        "passed": 291,
        "failed": 0
    },
    "current_original_count": 172,
    "current_other_original_count": 114,
    "current_new_subject_count": 1,
    "current_axiom_commands": 3,
    "original_native_invocations": 2,
    "new_native_invocations_in_this_task": 0,
    "successful_original_recompile": false,
    "canonical_acceptance": false,
    "ledger_changed": false
}''')

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE_RE = re.compile(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+")
ACTIVE = set()
HTTP_CALLS = []
START = time.monotonic()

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
    require(manifest["schema"] == "p196-z8-remaining-one-original-restoration-v1", "restoration schema")
    require(manifest["status"] == "FROZEN_Z8_REMAINING_ONE_RESTORATION_CONFIGURATION_PENDING",
            "restoration status")
    subjects = manifest["subjects"]
    require([(x["module"], x["source"]["git_blob"]) for x in subjects] == list(SUBJECTS),
            "exact repaired actual z8 source identity")
    require(sum(len(x["axiom_commands"]) for x in subjects) == 3, "three source axiom commands")
    require(all(x["prior_status"] == "NOT_INVOKED" for x in subjects), "new subjects uninvoked")
    require(manifest["official_success_authentication_basis"] == OFFICIAL_AUTHENTICATION_BASIS and
            manifest["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES),
            "exact authentication basis and selected original modules")
    originals = manifest["original_objects"]
    foundation = manifest["foundation_bundle"]["selected"]
    require(len(originals) == 114 and len(foundation) == 58, "exact original-object partition")
    reused = {r["module"]: r for r in originals if r["module"] in ALL_REUSED_OFFICIAL_OBJECTS}
    require(set(reused) == set(SELECTED_OFFICIAL_MODULES), "only two needed official originals")
    for module in SELECTED_OFFICIAL_MODULES:
        expected, row = ALL_REUSED_OFFICIAL_OBJECTS[module], reused[module]
        require(row["source"] == expected["source"] and row["object"] == expected["object"] and
                row["transport"] == ALL_REUSED_OFFICIAL_TRANSPORTS[module],
                "immutable original-success import binding")
    finite = [row for row in originals if row["module"] == Z8_FINITE_MODULE]
    require(len(finite) == 1 and finite[0]["source"] == Z8_FINITE_SOURCE and
            finite[0]["object"] == Z8_FINITE_OBJECT and
            finite[0]["transport"] == Z8_FINITE_TRANSPORT and
            finite[0]["new_compile_requested"] is False and
            finite[0]["proof_replay_requested"] is False,
            "exact retained finite original without recompile or replay")
    restored = [x["module"] for x in originals + foundation]
    require(len(set(restored)) == 172 and not set(restored).intersection(dict(SUBJECTS)),
            "no subject preexisting object")
    reached = graph_order(manifest["imports"], list(dict(SUBJECTS)))
    require(reached == set(restored) | set(dict(SUBJECTS)) and len(reached) == 173,
            "exact transitive import closure")
    expected_scope = {"subjects": 1, "original_dependencies": 172, "accepted191_dependencies": 58,
        "other_original_dependencies": 114, "total_modules": 173, "new_source_axiom_commands": 3,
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
            "only the two selected official objects are installed")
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
    return {"schema": "p196-z8-remaining-one-two-selected-official-originals-v1",
            "status": "TWO_SELECTED_OFFICIAL_ORIGINALS_AUTHENTICATED",
            "authentication_basis": OFFICIAL_AUTHENTICATION_BASIS,
            "selected_modules": list(SELECTED_OFFICIAL_MODULES),
            "objects": selected, "historical_originals_authenticated": 4,
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}

def authenticate_z8_original(manifest, original, authentication, retention, publication):
    require(manifest["prior_z8_verification"] == Z8_PRIOR_VERIFICATION,
            "complete pinned prior z8 verification history")
    require(original["schema"] == "p196-z8-source-verification-result-v1" and
            original["status"] == "SUBJECT_FAILURES_PRESERVED" and
            original["native_invocations"] == 2 and original["official_subjects"] == 2 and
            original["restored_original_count"] == 171 and
            original["successful_subjects"] == [Z8_FINITE_MODULE],
            "original z8 one-success one-failure outcome")
    activation = original["activation"]
    require(activation["commit"] == Z8_ORIGINAL_IDENTITY["head_sha"] and
            str(activation["run_id"]) == str(Z8_ORIGINAL_IDENTITY["run_id"]) and
            activation["run_attempt"] == 1 and activation["ready_only_inverse"] is True and
            activation["workflow_hash_only_inverse"] is True,
            "original z8 exact activation and first attempt")
    require(original["canonical_acceptance"] is False and original["ledger_changed"] is False and
            original["old_source_compiles"] == 0 and original["old_proof_replays"] == 0 and
            original["old_kernel_object_keys_recomputed"] == 0,
            "original z8 qualifications unchanged")
    rows = {row["module"]: row for row in original["subjects"]}
    actual_module = SUBJECTS[0][0]
    require(len(original["subjects"]) == 2 and set(rows) == {Z8_FINITE_MODULE, actual_module},
            "original z8 exact two records")
    success, failure = rows[Z8_FINITE_MODULE], rows[actual_module]
    require(success["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
            success["source"] == Z8_FINITE_SOURCE and success["object"] == Z8_FINITE_OBJECT and
            success["retained_original_object"] == Z8_FINITE_OBJECT and
            success["execution"]["returncode"] == 0 and success["execution"]["termination"] is None and
            success["execution"]["elapsed_seconds"] == Z8_FINITE_ORIGINAL_COST,
            "retained finite original identity and exact measured cost")
    require(success["execution"]["wall_limit_seconds"] == 1200 and
            success["execution"]["address_space_limit_bytes"] == 6442450944 and
            [row["declaration"] for row in success["axioms"]] == Z8_FINITE_AXIOM_COMMANDS and
            all(set(row["axioms"]) <= ALLOWED_AXIOMS for row in success["axioms"]),
            "all original finite axiom identities and limits")
    require(failure["status"] == "OFFICIAL_COMPILE_FAILED" and
            failure["source"] == Z8_FAILED_SOURCE and "object" not in failure and
            failure["execution"]["returncode"] == 1 and failure["execution"]["termination"] is None and
            failure["execution"]["elapsed_seconds"] == Z8_FAILED_ORIGINAL_COST,
            "separate actual-source failure and original measured cost")
    require(authentication["schema"] == "p196-z8-original-output-authentication-v1" and
            authentication["status"] == "PASS_ORIGINAL_COMPRESSED_OBJECT_AND_FAILURE_TEXT_CUSTODY" and
            authentication["original"] == Z8_ORIGINAL_IDENTITY and
            authentication["native_result"] == Z8_ORIGINAL_RESULT and
            authentication["successful_original"] == success and
            authentication["failed_original"] == failure and
            authentication["native_invocations_during_intake"] == 0 and
            authentication["original_artifact_acquisitions"] == 0 and
            authentication["original_zip_opens"] == 0 and
            authentication["ledger_changed"] is False and authentication["canonical_acceptance"] is False,
            "exact original compressed-output authentication")
    transport = authentication["original_object_transport"]
    require(transport["kind"] == "gzip" and transport["pin"] == Z8_FINITE_GZIP and
            transport["original"] == Z8_FINITE_OBJECT and
            transport["raw_git_blob_is_identity_only"] is True and
            transport["raw_object_decoded_during_this_intake"] is False,
            "retained compressed bytes require a bounded raw identity check")
    require(retention["schema"] == "p196-z8-original-output-permanent-custody-v1" and
            retention["authentication"] == Z8_ORIGINAL_AUTHENTICATION and
            retention["parent_commit"] == Z8_ORIGINAL_IDENTITY["head_sha"] and
            retention["owned_prefix"] == Z8_CUSTODY_PREFIX and
            retention["original_run"] == Z8_ORIGINAL_IDENTITY["run_id"] and
            retention["original_job"] == Z8_ORIGINAL_IDENTITY["job_id"] and
            retention["manifest_member_count"] == 29 and
            retention["actual_owned_files_including_this_manifest"] == 30 and
            len(retention["files"]) == 29,
            "original z8 permanent custody manifest")
    files = {row["path"]: row for row in retention["files"]}
    require(len(files) == 29, "unique original custody members")
    for path, expected in (
            ("native/RESULT.json", Z8_ORIGINAL_RESULT),
            ("AUTHENTICATION.json", Z8_ORIGINAL_AUTHENTICATION),
            ("subjects/" + Z8_FINITE_MODULE + "/ORIGINAL.olean.gz", Z8_FINITE_GZIP)):
        require(path in files and all(files[path][k] == expected[k]
                for k in ("git_blob", "bytes", "sha256")), "exact original custody member pin")
    require(publication["schema"] == "p196-z8-original-custody-reference-publication-v1" and
            publication["status"] == "PUBLISHED_EXACT_FULL_READBACK" and
            publication["commit"] == Z8_CUSTODY_COMMIT and
            publication["sole_parent"] == Z8_ORIGINAL_IDENTITY["head_sha"] and
            publication["retention"] == Z8_ORIGINAL_RETENTION and
            publication["authentication"] == Z8_ORIGINAL_AUTHENTICATION and
            publication["owned_files"] == 30 and
            publication["exact_final_reference"]["object"]["sha"] == Z8_CUSTODY_COMMIT,
            "published original z8 custody")
    finite = [row for row in manifest["original_objects"] if row["module"] == Z8_FINITE_MODULE]
    require(len(finite) == 1 and finite[0]["source"] == success["source"] and
            finite[0]["object"] == success["object"] and
            finite[0]["original_execution"] == success["execution"] and
            finite[0]["printed_axioms"] == success["axioms"] and
            finite[0]["new_compile_requested"] is False and
            finite[0]["proof_replay_requested"] is False and
            Z8_FINITE_MODULE not in dict(SUBJECTS),
            "finite original import preserves its original execution and audit")
    return {"schema": "p196-z8-remaining-one-finite-original-reuse-v1",
            "status": "METADATA_AUTHENTICATED_BOUNDED_RAW_DECODE_REQUIRED",
            "module": Z8_FINITE_MODULE, "source": success["source"], "object": success["object"],
            "original_execution": success["execution"], "printed_axioms": success["axioms"],
            "compressed_transport": Z8_FINITE_GZIP, "custody_commit": Z8_CUSTODY_COMMIT,
            "result": Z8_ORIGINAL_RESULT, "authentication": Z8_ORIGINAL_AUTHENTICATION,
            "retention": Z8_ORIGINAL_RETENTION, "publication": Z8_CUSTODY_PUBLICATION,
            "failed_source_history": failure, "bounded_raw_decode_verified": False,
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
    require(inventory["selected_object_files"] == 58 and
            inventory["declared_regular_bytes"] == bundle["cache_regular_bytes"],
            "foundation restoration totals")
    receipt = {"retained_commit": bundle["retained_commit"], "original_run_id": bundle["original_run_id"],
        "archive_sha256": archive["zip_sha256"], "archive_bytes": size, "inner": inner_pin,
        "inspection": inventory, "decompression": process, "selected": bundle["selected"],
        "original_actions_artifact_downloads": 0, "new_scoped_inner_streams": 1,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "ledger_read_or_installed": False, "old_acceptance_reclassified": False}
    atomic_json(output / "FOUNDATION_RESTORATION.json", receipt)
    progress.update(status="EXACT_58_ORIGINALS_RESTORED", selected_objects=58)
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
        expected = command if command.startswith(namespace + ".") else namespace + "." + command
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
    header = {"schema": "p196-z8-remaining-one-retained-text-parts-v1", "kind": kind, "module": module,
              "whole": whole, "parts": count, "part_byte_limit": 262144}
    def emit(marker, value):
        raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        print(marker + base64.b64encode(raw).decode(), flush=True)
    emit("P196_Z8_REMAINING_ONE_RETAINED_BEGIN_BASE64=", header)
    parts = []
    for index in range(count):
        chunk = data[index * 262144:(index + 1) * 262144]
        part = {"index": index, **pin_bytes(chunk)}
        emit("P196_Z8_REMAINING_ONE_RETAINED_PART_BASE64=",
             {**header, "part": part, "content_base64": base64.b64encode(chunk).decode()})
        parts.append(part)
    complete = {**header, "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "part_pins": parts, "log_emitted": True}
    emit("P196_Z8_REMAINING_ONE_RETAINED_END_BASE64=", complete)
    return complete

def main():
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "p196-z8-remaining-one-source-evidence"
    require(not output.exists(), "existing run output refused")
    output.mkdir(parents=True)
    work = Path(os.environ["RUNNER_TEMP"]) / "p196-z8-remaining-one-source-work"
    result = {"schema": "p196-z8-remaining-one-source-verification-result-v1", "status": "SETUP_STARTED",
        "original_labeled_local_outcome": "UNKNOWN", "official_subjects": 1,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "canonical_acceptance": False, "ledger_changed": False,
        "subjects": [{"module": m, "source_git_blob": s, "status": "NOT_INVOKED"} for m, s in SUBJECTS]}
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
        require(cfg["schema"] == "p196-z8-remaining-one-source-verification-inputs-v1", "configuration schema")
        require(cfg["source_checkpoint"] == "1186985b708fc76b685347cf07a4a068cb8b7e9e",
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
        z8_result_raw = git_blob(Z8_ORIGINAL_RESULT, token)
        z8_auth_raw = git_blob(Z8_ORIGINAL_AUTHENTICATION, token)
        z8_retention_raw = git_blob(Z8_ORIGINAL_RETENTION, token)
        z8_publication_raw = git_blob(Z8_CUSTODY_PUBLICATION, token)
        result["reused_z8_original"] = authenticate_z8_original(
            manifest, strict_json(z8_result_raw), strict_json(z8_auth_raw),
            strict_json(z8_retention_raw), strict_json(z8_publication_raw))
        for filename, data in (
                ("Z8_PRIOR_RESULT.json", z8_result_raw),
                ("Z8_PRIOR_AUTHENTICATION.json", z8_auth_raw),
                ("Z8_PRIOR_RETENTION.json", z8_retention_raw),
                ("Z8_PRIOR_PUBLICATION.json", z8_publication_raw)):
            (output / filename).write_bytes(data)
        atomic_json(output / "Z8_ORIGINAL_REUSE.json", result["reused_z8_original"])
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
        result["status"] = "RESTORING_ORIGINAL_IMPORTS"
        atomic_json(output / "RESULT.json", result)
        restore_started = time.monotonic()
        result["foundation"] = restore_foundation(manifest["foundation_bundle"], work, output,
                                                  old_library, token, restore_started + 1800)
        original_records = []
        for row in manifest["original_objects"]:
            require(time.monotonic()-restore_started <= 1800, "original restoration wall limit")
            data = git_blob(row["transport"]["pin"], token)
            original = decode_object(row["transport"], data, row["module"], row["object"], row["source"])
            if row["module"] == Z8_FINITE_MODULE:
                require(pin_bytes(original) == Z8_FINITE_OBJECT and
                        result["reused_z8_original"]["object"] == Z8_FINITE_OBJECT,
                        "bounded decoded finite original identity before installation")
            copy_original(original, old_library / module_file(row["module"], ".olean"), row["object"])
            if row["module"] == Z8_FINITE_MODULE:
                result["reused_z8_original"].update(
                    status="EXACT_ORIGINAL_FINITE_OBJECT_RESTORED_WITHOUT_RECOMPILE",
                    bounded_raw_decode_verified=True, raw_object=pin_bytes(original))
                atomic_json(output / "Z8_ORIGINAL_REUSE.json", result["reused_z8_original"])
            original_records.append({"module": row["module"], "source": row["source"],
                "object": row["object"], "transport": row["transport"]["pin"],
                "qualification": row["qualification"], "new_compile": False})
            atomic_json(output / "RESEARCH_RESTORATION.json",
                        {"status": "IN_PROGRESS", "restored": original_records})
        actual_files = {p.relative_to(old_library).as_posix() for p in old_library.rglob("*") if p.is_file()}
        require(actual_files == {module_file(m, ".olean").as_posix() for m in restored_modules},
                "exact 172 restored import files")
        for path in old_library.rglob("*"):
            if path.is_dir():
                path.chmod(0o555)
        old_library.chmod(0o555)
        atomic_json(output / "RESEARCH_RESTORATION.json",
                    {"status": "EXACT_114_ORIGINALS_RESTORED", "restored": original_records,
                     "source_compiles": 0, "proof_replays": 0, "canonical_acceptance": False})
        require(result["reused_z8_original"]["bounded_raw_decode_verified"] is True and
                result["reused_z8_original"]["status"] ==
                    "EXACT_ORIGINAL_FINITE_OBJECT_RESTORED_WITHOUT_RECOMPILE",
                "finite original raw restoration must complete before compilation")
        result["restored_original_count"] = 172
        result["restored_prior_official_success_count"] = 2
        result["restored_z8_success_count"] = 1
        import_library = work / "import-lib"
        result["shared_import_root"] = prepare_shared_import_root(
            old_library, new_library, import_library, restored_modules, set(dict(SUBJECTS)))
        atomic_json(output / "IMPORT_ROOT.json", result["shared_import_root"])
        lean, toolchain = download_toolchain(cfg["toolchain"], work, output, token)
        result["toolchain"] = toolchain
        result["status"] = "VERIFYING_ONE_REPAIRED_Z8_ACTUAL_SUBJECT"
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
                    row.update(status="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS", axioms=audit)
                    passed.add(module)
                    object_path.chmod(0o444)
                except BaseException as error:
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
        result["status"] = "REPAIRED_Z8_ACTUAL_SOURCE_OFFICIAL_VERIFICATION_PASS" if len(passed) == 1 else "SUBJECT_FAILURES_PRESERVED"
        result["successful_subjects"] = sorted(passed)
        result["verified_original_cohort"] = sorted(passed | set(SELECTED_OFFICIAL_MODULES) | {Z8_FINITE_MODULE})
        result["verified_z8_original_cohort"] = sorted(passed | {Z8_FINITE_MODULE})
        result["native_invocations"] = sum("execution" in row for row in result["subjects"])
        exit_code = 0 if len(passed) == 1 else 1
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
        print("P196_Z8_REMAINING_ONE_SOURCE_RESULT_BASE64=" + encoded, flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
