#!/usr/bin/env python3
"""Verify one repaired Data and one blocked Cover using57 immutable qualified originals."""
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
BRANCH = "ci/494839-head25-thirteen-cover-two-source-verification"
WORKFLOW = ".github/workflows/p196_head25_thirteen_cover_two_source_verification.yml"
GATE = "research/checkpoints/494839-head25-thirteen-cover-two-source-verification"
SUBJECTS = (
    ("P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24", "a7d58d0625dc8a6ec1dabdf0d8b2a353c5ee93a9"),
    ("P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover", "264253b7588b9f458950a9e7e0db65d7d444795d"),
)
PREVIOUS_SOURCE_PINS = {
    "P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24": "aae0c901180388357bd8b121e9a3e6ca0e0172a5",
    "P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover": "264253b7588b9f458950a9e7e0db65d7d444795d"
}
SUBJECT_PRIOR_STATUS = {
    "P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover": "BLOCKED_BY_FAILED_SUBJECT"
}
SUBJECT_VERIFICATION_KIND = {
    "P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24": "CURRENT_SOURCE_REPAIR_AFTER_OBSERVED_FAILURE",
    "P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover": "CURRENT_SOURCE_FIRST_INVOCATION"
}
QUALIFICATION_GAP_MODULES = []
SUBJECT_PREPARATION_KIND = {
    "P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24": "REVIEWED_SOURCE_REPAIR_FROM_AUTHENTICATED_ORIGINAL_DIAGNOSTIC",
    "P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover": "REVIEWED_BLOCKED_DEPENDENT_FIRST_NATIVE_VERIFICATION"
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

STD2_MODULE = "P196.W20ScalarT240.ClockZeroThreeRowCellFinite"
STD2_METADATA_PINS = {
    "STD2_CONSUMER_API.json": {
        "git_blob": "6e07c9111458df7e2e640ced473d23489bd87dfb",
        "bytes": 14048,
        "sha256": "84531ace55841f911e95d7d687b24ca55fb5b6456848f3ab6b2b35cc30ddf6c2"
    },
    "STD2_RESULT.json": {
        "git_blob": "3b7211a83d952ee989bf54767f20ad0e25a228f1",
        "bytes": 14287,
        "sha256": "bcf77e433e493228a7dbf41f922fa272aec4b814bccdb9efb53c6c1672411d98"
    },
    "STD2_AUTHENTICATION.json": {
        "git_blob": "efbb1922abbc21a18745e7427c032f876a86b08c",
        "bytes": 12671,
        "sha256": "37754191b73ff99d552165df3432d636be84dfb5d9c698d491a7c43100d0338a"
    },
    "STD2_RETENTION.json": {
        "git_blob": "354aea01923a28d0c5922749dfac7d2990e3d46b",
        "bytes": 24813,
        "sha256": "5847595d399294b1bfbc5ae3825b81f8f5147ece4e37fa499ff7c7a577c39490"
    },
    "STD2_ROOT_REVIEW.json": {
        "git_blob": "692a7a656497b118e3d682421a81258d76dac00d",
        "bytes": 13112,
        "sha256": "dd6c6563a558a70e6467055fd962e19d9ade3e52a5380301fa8be88adb451e79"
    },
    "STD2_PUBLICATION.json": {
        "git_blob": "5cc99f5b4cab4d4410e3911ba9c519b3be183db4",
        "bytes": 4034,
        "sha256": "ad859a9ca26649d984101c4d5f086cad7010dd019d88f5d949115685092b0574"
    }
}

RECENT_API_PIN = {
    "git_blob": "f2cf0809f1a1634e642d25b4b2200c6ce2640489",
    "bytes": 28417,
    "sha256": "4456078a0a5df7f2737fc41c2616d35e287e1294c5f0892930fa02e7fc22a48a"
}
SUBJECT_HISTORY_PIN = {
    "git_blob": "69b81843862c74a201b398e0ace7997bd953fe46",
    "bytes": 8757,
    "sha256": "c1c4d35b58535fa981d520fd22ecb6c929a820e5066ee0636f2de139ce3f859d"
}
PRIOR_HEAD13_METADATA_PINS = {
    "PRIOR_HEAD13_RESULT.json": {
        "git_blob": "4fd3976cebdcd54218ee9dfda2712f135d2a48dc",
        "bytes": 106022,
        "sha256": "493f904392f0b69b388a560498d63c53563d662b6ef48bbc68eeb5d6b5a53b1a"
    },
    "PRIOR_HEAD13_AUTHENTICATION.json": {
        "git_blob": "91e633035190155258cf36ae5a244d5dd54ebef0",
        "bytes": 32861,
        "sha256": "951093cc700aec6a84cf1d887634d63905460614e8f75822ccbeb2e860687f23"
    },
    "PRIOR_HEAD13_DIAGNOSTICS.json": {
        "git_blob": "05f190c9d2d8e036cf1d625e9f6698872e0e5bd1",
        "bytes": 3159,
        "sha256": "f7a94b7e5e56aa4c359749ac5ec2c1a822006c482ae06b1b22a016883d656b2f"
    },
    "PRIOR_HEAD13_CUSTODY_HANDOFF.json": {
        "git_blob": "d1d1e2b8506bc7c6f68e3c49a8659b104d079db9",
        "bytes": 5379,
        "sha256": "4dfd2a555b0ebe2190b676362b9c753dbe2184b99008d56bed18f711b1ca30cf"
    },
    "PRIOR_HEAD13_PUBLICATION.json": {
        "git_blob": "a0824bc8339d1ee9b3e7a9496ce3755f31bcf5a6",
        "bytes": 2949,
        "sha256": "4cfba1d219cac4c7cb801a6028ae9f9157c4e4cbe2b6b2007ca6e77fdc9a3f63"
    }
}
HISTORICAL_RECENT65_API_PIN = {
    "git_blob": "d0b1bf2fe4a6ca8afc0dbd0a224e773807f48ee3",
    "bytes": 284251,
    "sha256": "408524273f6c3a28322c20b28b2e370d99c928ad5b741a6c648fec3519ee0b09"
}
RECENT_SELECTED_MODULES = [
    "P196.W20ScalarT240.ActualPackedCarryGates",
    "P196.W20ScalarT240.PersistentThirdColumnSupport"
]
FOREST7_SELECTED_MODULES = []
NATIVE33_SELECTED_MODULES = [
    "P196.W20ScalarT240.ActualPackedCarryGates",
    "P196.W20ScalarT240.PersistentThirdColumnSupport"
]
HISTORICAL_NATIVE33_RECENT10_API_PIN = {
    "git_blob": "774b43f79577c1b1988f082ffe173473e8e91c7a",
    "bytes": 78153,
    "sha256": "db7c5b53a4fe63f76735d2798feada87a2850979c37f021a55f6b778f220a05a"
}
FORWARD_OFFICIAL_API_PIN = {
    "git_blob": "6e3bd2c6c505e4769730a158ab96f201ef87f6a8",
    "bytes": 28402,
    "sha256": "1885e75899dc24ea7fe79c2fa6a482cdd4dab73a2d56192e55ead08a47a45bc1"
}

FORWARD_OFFICIAL_METADATA_BINDINGS = {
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
    "RECENT_FORWARD_OFFICIAL_CUSTODY_HANDOFF.json": {
        "git_blob": "5e2255b5bf87dee72b1bfa58bf6a177f6fc916f6",
        "bytes": 4699,
        "sha256": "a8dcc10b579eb53562c71a0bcd06cab5dcfe6cad8b03845d53132035d535b34b"
    }
}

SELECTED_FORWARD_OFFICIAL_MODULES = [
    "P196.W20ScalarT240.ActualPrefixForward"
]

FORWARD_OFFICIAL_BATCH_CONTRACT = {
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
        "run_id": 52121440808,
        "job_id": 161167014237,
        "subject_count": 1,
        "restored_original_count": 23,
        "printed_axioms": 3,
        "result_schema": "p196-actual-prefix-forward-official-source-verification-result-v1",
        "result_status": "ACTUAL_PREFIX_FORWARD_OFFICIAL_VERIFICATION_PASS",
        "authentication_schema": "p196-forward-official-producer-original-authentication-v1",
        "authentication_status": "OFFICIAL_PRODUCER_AND_HISTORICAL_OBJECT_PIN_MATCH_AUTHENTICATED_RAW_REUSE_PENDING",
        "publication_status": "PUBLISHED_EXACT_REFERENCE",
        "original_activation": {
            "commit": "7ed97f6b38a2575b8ae167c0fed316e3dc08b4e4",
            "parent": "a6522ee24d968a5dc4dbec9da86e2be0b6536d0f",
            "ready_only_inverse": True,
            "run_attempt": 1,
            "run_id": "52121440808",
            "stage": "b3199f77fadaeee59ef0fd375d1f43f1be77f7ea",
            "stage_tree": "d2499361bd23515dd5a532faa877d1f65c6c3361",
            "workflow_hash_only_inverse": True
        }
    }
}

FORWARD_PROVENANCE_BINDING = {
    "git_blob": "1a87baaac283364646a629deaed459fb4295e204",
    "bytes": 13385,
    "sha256": "b80d31f39c75a162e52da8c6a019868d0733d3c3c69c4eee61c849841494439f"
}

FORWARD_PROVENANCE_REVIEW = {
    "git_blob": "a12132bbb895a7e598dae9b4b96c4f5f6b582905",
    "bytes": 2996,
    "sha256": "96d250927d580cd3b75dc6c1875592587c723e493e82807b6c951a4edbe313a6"
}

HISTORICAL_FORWARD_ROW = {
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
}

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
    require(manifest["schema"] == "p196-head25-thirteen-cover-two-original-import-restoration-v1", "restoration schema")
    require(manifest["status"] == "FROZEN_TWO_HEAD25_THIRTEEN_COVER_SOURCES_WITH_EXACT_ORIGINALS",
            "restoration status")
    subjects = manifest["subjects"]
    require([(x["module"], x["source"]["git_blob"]) for x in subjects] == list(SUBJECTS),
            "exact two Head25 cover source identities")
    require(sum(len(x["axiom_commands"]) for x in subjects) == 6, "exact six source axiom commands")
    require(all(x["prior_status"] == SUBJECT_PRIOR_STATUS[x["module"]] for x in subjects),
            "exact observed-repair and blocked-first-invocation source history")
    require("prior_native103_unknown" not in manifest, "no unrelated current subject history")
    require(manifest["official_success_authentication_basis"] == OFFICIAL_AUTHENTICATION_BASIS and
            manifest["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES),
            "exact authentication basis and empty current official selection")
    originals = manifest["original_objects"]
    foundation = manifest["foundation_bundle"]["selected"]
    require(len(originals) == 7 and len(foundation) == 50, "exact original-object partition")
    reused = {r["module"]: r for r in originals if r["module"] in ALL_REUSED_OFFICIAL_OBJECTS}
    require(set(reused) == set(SELECTED_OFFICIAL_MODULES), "no historical official source selected")
    for module in SELECTED_OFFICIAL_MODULES:
        expected, row = ALL_REUSED_OFFICIAL_OBJECTS[module], reused[module]
        require(row["source"] == expected["source"] and row["object"] == expected["object"] and
                row["transport"] == ALL_REUSED_OFFICIAL_TRANSPORTS[module],
                "immutable original-success import binding")
    restored = [x["module"] for x in originals + foundation]
    require(len(set(restored)) == 57 and not set(restored).intersection(dict(SUBJECTS)),
            "no subject preexisting object")
    reached = graph_order(manifest["imports"], list(dict(SUBJECTS)))
    require(reached == set(restored) | set(dict(SUBJECTS)) and len(reached) == 59,
            "exact transitive import closure")
    order = manifest["dependency_order"]
    require(len(order) == len(set(order)) == 59 and set(order) == reached,
            "complete unique dependency installation order")
    positions = {module: index for index, module in enumerate(order)}
    require(all(dependency in manifest["external"] or positions[dependency] < positions[module]
                for module in order for dependency in manifest["imports"][module]),
            "topological dependency installation order")
    require(manifest["original_order"] == [module for module in order if module in set(restored)],
            "exact original-only dependency order")
    expected_scope = {
        "subjects": 2,
        "original_dependencies": 57,
        "accepted191_dependencies": 50,
        "other_original_dependencies": 7,
        "total_modules": 59,
        "new_source_axiom_commands": 6,
        "planned_current_source_first_invocations": 1,
        "planned_observed_failure_repair_invocations": 1,
        "planned_qualification_gap_reverifications": 0,
        "old_source_compiles": 0,
        "old_proof_replays": 0,
        "old_object_keys_recomputed": 0,
        "diagnostic_object_adoption": 0,
        "ledger_adoption": False,
        "canonical_acceptance": False
    }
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
            "exact historical official object subset selected for installation")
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
    return {"schema": "p196-through36-light-selected-official-originals-v1",
            "status": "EXACT_TWO_SELECTED_OFFICIAL_ORIGINALS_AUTHENTICATED",
            "authentication_basis": OFFICIAL_AUTHENTICATION_BASIS,
            "selected_modules": list(SELECTED_OFFICIAL_MODULES),
            "objects": selected, "historical_originals_authenticated": 4,
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}

def authenticate_std2_original(manifest, metadata):
    require(set(metadata) == set(STD2_METADATA_PINS), "exact six staged Std2 metadata records")
    api = metadata["STD2_CONSUMER_API.json"]
    require(api["schema"] == "p196-clock-boundary-seven-std2-consumer-api-v1" and
            api["status"] == "FROZEN_METADATA_ONLY_CONSUMER_FIELDS", "Std2 consumer schema/status")
    prior = api["prior_std2_verification"]
    expected_row = api["appended_original_object"]
    require(api["selected_std2_modules"] == [STD2_MODULE] and
            api["selected_official_modules"] == [], "Std2 singleton and empty old selector")
    require(manifest["prior_std2_verification"] == prior and
            manifest["selected_std2_modules"] == [STD2_MODULE] and
            manifest["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES),
            "exact Std2 manifest descriptors with separately checked current historical selection")
    require(prior["schema"] == "p196-clock-boundary-seven-prior-std2-verification-v1" and
            prior["run_id"] == 51963935036 and prior["run_attempt"] == 1 and
            prior["job_id"] == 160663261280 and
            prior["head_sha"] == "faf98bfcf1a09a63f05a9e70a5a0196ebb468cbc",
            "exact original Std2 run identity")
    require(prior["selected_modules"] == [STD2_MODULE] and
            prior["raw_decode_required_before_reuse"] is True and
            prior["raw_decode_completed"] is False and
            prior["new_compile_requested"] is False and prior["proof_replay_requested"] is False,
            "Std2 raw verification remains a mandatory pending installation gate")
    require(prior["result"] == STD2_METADATA_PINS["STD2_RESULT.json"] and
            prior["authentication"] == STD2_METADATA_PINS["STD2_AUTHENTICATION.json"],
            "Std2 original result/authentication pins")
    custody = prior["custody"]
    require(custody["commit"] == "4db57b6240f01fe85b3281374e5152230eaf345e" and
            custody["tree"] == "f930d903a9d75563b8935129078edc8259b9adff" and
            custody["sole_parent"] == prior["head_sha"] and
            custody["prefix"] == "research/checkpoints/494839-clock-zero-std-source-verification/evidence/51963935036/inline" and
            custody["reference"] == "research/494839-clock-zero-std-evidence-51963935036",
            "exact published Std2 custody")
    require(custody["retention"] == STD2_METADATA_PINS["STD2_RETENTION.json"] and
            custody["root_review"] == STD2_METADATA_PINS["STD2_ROOT_REVIEW.json"] and
            custody["publication"] == STD2_METADATA_PINS["STD2_PUBLICATION.json"],
            "Std2 custody metadata pins")
    original = metadata["STD2_RESULT.json"]
    auth = metadata["STD2_AUTHENTICATION.json"]
    retention = metadata["STD2_RETENTION.json"]
    review = metadata["STD2_ROOT_REVIEW.json"]
    publication = metadata["STD2_PUBLICATION.json"]
    require(original["schema"] == "p196-clock-zero-std-source-verification-result-v1" and
            original["status"] == "TWO_NEW_CLOCK_ZERO_STD_SOURCE_OFFICIAL_VERIFICATION_PASS" and
            original["activation"]["commit"] == prior["head_sha"] and
            original["activation"]["run_id"] == str(prior["run_id"]) and
            original["activation"]["run_attempt"] == 1, "Std2 original successful invocation")
    require(original["official_subjects"] == 2 and original["native_invocations"] == 2 and
            original["completed_process_records"] == 2 and
            original["native_invocations_count_is_lower_bound"] is False and
            original["started_without_final_process_record"] == [], "two completed original processes")
    require(original["old_source_compiles"] == 0 and original["old_proof_replays"] == 0 and
            original["old_kernel_object_keys_recomputed"] == 0 and
            original["canonical_acceptance"] is False and original["ledger_changed"] is False,
            "Std2 original scope qualifications")
    require(auth["schema"] == "p196-clock-zero-std-original-outcome-authentication-v1" and
            auth["status"] == "TWO_ORIGINAL_NATIVE_PASSES_AND_ALL_RETAINED_TEXT_AUTHENTICATED_RAW_DECODE_PENDING" and
            auth["passed"] == 46 and auth["failed"] == 0, "Std2 full original authentication")
    require(retention["schema"] == "p196-clock-zero-std-original-inline-custody-v1" and
            retention["status"] == "TWO_ORIGINAL_NATIVE_PASSES_RETAINED_RAW_DECODE_PENDING",
            "Std2 exact retained original manifest")
    for data in (auth, retention):
        require(all(data[k] == prior[k] for k in ("run_id", "run_attempt", "job_id", "head_sha")),
                "Std2 original metadata run identity")
        require(data["original_result"] == prior["result"], "Std2 original result binding")
    require(retention["authentication"] == prior["authentication"] and
            retention["sole_parent"] == prior["head_sha"] and
            retention["owned_prefix"] == custody["prefix"] and
            retention["proposed_reference"] == custody["reference"] and
            retention["counts"]["owned_files_including_this_manifest"] == 36 and
            len(retention["files"]) == 35, "Std2 exact custody path set")
    require(review["schema"] == "P196.std2-original-custody-independent-root-review.v1" and
            review["status"] == "PASS_EXACT_CUSTODY_SAFE_TO_PUBLISH_NO_RAW_REUSE" and
            review["passed"] == 96 and review["failed"] == 0, "Std2 independent custody review")
    require(publication["schema"] == "p196-clock-zero-std-original-custody-publication-v1" and
            publication["status"] == "PUBLISHED_EXACT_RESEARCH_EVIDENCE_REFERENCE" and
            publication["one_create_attempt"] is True and publication["create_tool_error"] is False,
            "Std2 exact reference publication")
    for data in (review["candidate"], publication):
        require(all(data[k] == custody[k] for k in ("commit", "tree", "sole_parent", "reference")) and
                data["owned_prefix"] == custody["prefix"] and data["owned_files"] == 36 and
                data["added"] == 36 and data["modified"] == 0 and data["deleted"] == 0 and
                data["outside_changes"] == 0, "Std2 reviewed/published immutable boundary")
    require(publication["final_reference_readback"]["ref"] == "refs/heads/" + custody["reference"] and
            publication["final_reference_readback"]["object"]["type"] == "commit" and
            publication["final_reference_readback"]["object"]["sha"] == custody["commit"] and
            publication["manifest"] == custody["retention"] and
            publication["independent_root_review"] == custody["root_review"] and
            publication["original_result"] == prior["result"] and
            publication["authentication"] == prior["authentication"],
            "Std2 exact final reference and metadata readbacks")
    require(publication["raw_gzip_decodes"] == 0 and publication["raw_installs"] == 0 and
            publication["old_proof_replays"] == 0 and publication["new_native_invocations"] == 0 and
            review["raw_gzip_decodes"] == 0 and review["raw_installs"] == 0,
            "historical raw-install qualifications preserved")
    successes = prior["original_successes"]
    modules = ["P196.W20ScalarT240.ClockZeroTwoRowSuffixFinite", STD2_MODULE]
    require([r["module"] for r in successes] == modules and
            [r["module"] for r in original["subjects"]] == modules and
            original["successful_subjects"] == sorted(modules) and
            original["verified_subjects"] == sorted(modules), "both exact original successes retained")
    require(len(auth["objects"]) == 2 and len(retention["objects"]) == 2,
            "Std2 original authentication/manifest cardinality")
    for index, expected in enumerate(successes):
        row = original["subjects"][index]
        authenticated = auth["objects"][index]
        retained = retention["objects"][index]
        require(row["module"] == expected["module"] and
                row["status"] == expected["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                row["source"] == expected["source"] and row["source_git_blob"] == expected["source"]["git_blob"] and
                row["object"] == row["retained_original_object"] == expected["original_object"] and
                row["execution"] == expected["execution"] and row["axioms"] == expected["axioms"],
                "full Std2 source/object/original cost/axiom binding")
        require(row["execution"]["returncode"] == 0 and row["execution"]["termination"] is None and
                row["execution"]["wall_limit_seconds"] == 1200 and
                row["execution"]["address_space_limit_bytes"] == 6442450944,
                "Std2 original process success and unchanged limits")
        for key in ("module", "source", "status", "original_object", "original_envelope",
                    "compressed_gzip", "execution", "axioms", "raw_bounded_decode", "raw_object_installed"):
            require(authenticated[key] == expected[key] and retained[key] == expected[key],
                    "full retained Std2 provenance " + key)
        require(expected["raw_bounded_decode"] == "PENDING_BEFORE_INSTALLATION_OR_REUSE" and
                expected["raw_object_installed"] is False, "Std2 original decode status remains historical")
        require(len(row["retained_log_copies"]) == 3 and
                row["retained_log_copies"][2]["whole"] == expected["original_envelope"] and
                row["retained_log_copies"][2]["status"] == "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "Std2 original envelope fully retained")
        for key, retained_key in (("committed_gzip", "compressed_gzip"),
                                  ("committed_envelope", "original_envelope")):
            locator = expected[key]
            require(locator["ref"] == custody["commit"] and
                    locator["path"] == custody["prefix"] + "/" + retained["paths"][retained_key] and
                    {k: locator[k] for k in ("git_blob", "bytes", "sha256")} == expected[retained_key],
                    "Std2 exact committed original byte location")
    originals = manifest["original_objects"]
    chosen = [r for r in originals if r["module"] == STD2_MODULE]
    require(chosen == [expected_row] and
            expected_row["source"] == successes[1]["source"] and
            expected_row["object"] == successes[1]["original_object"] and
            expected_row["original_execution"] == successes[1]["execution"] and
            expected_row["printed_axioms"] == successes[1]["axioms"],
            "only selected Std2 exact original row and all original costs")
    require(expected_row["transport"]["kind"] == "gzip" and
            expected_row["transport"]["pin"] == successes[1]["compressed_gzip"] and
            expected_row["transport"]["retained_commit"] == custody["commit"] and
            expected_row["transport"]["retained_path"] == successes[1]["committed_gzip"]["path"] and
            expected_row["transport"]["custody_manifest"] == custody["retention"] and
            expected_row["transport"]["authentication"] == prior["authentication"],
            "selected Std2 immutable gzip restoration transport")
    require(expected_row["bounded_gzip_and_raw_verification_required"] is True and
            expected_row["raw_bounded_decode"] == "PENDING_BEFORE_INSTALLATION_OR_REUSE" and
            expected_row["raw_object_installed"] is False and
            expected_row["new_compile_requested"] is False and
            expected_row["proof_replay_requested"] is False, "Std2 mandatory raw gate before installation")
    require(not set(modules).intersection(dict(SUBJECTS)) and
            modules[0] not in {r["module"] for r in originals + manifest["foundation_bundle"]["selected"]},
            "no original Std2 rebuild and no unneeded two-row installation")
    require(len(successes[1]["axioms"]) == 4 and all(not x["axioms"] for x in successes[1]["axioms"]),
            "four original empty axiom audits")
    return {"schema": "p196-clock-boundary-seven-std2-original-authentication-v1",
            "status": "EXACT_SELECTED_STD2_ORIGINAL_METADATA_AUTHENTICATED_RAW_DECODE_PENDING",
            "original_run_id": prior["run_id"], "original_run_attempt": 1,
            "original_job_id": prior["job_id"], "original_head_sha": prior["head_sha"],
            "selected_modules": [STD2_MODULE], "original_source": expected_row["source"],
            "original_object": expected_row["object"], "original_execution": expected_row["original_execution"],
            "original_axioms": expected_row["printed_axioms"], "transport": expected_row["transport"],
            "custody": custody, "historical_original_successes_preserved": 2,
            "raw_decode_completed": False, "raw_object_installed": False,
            "new_compile": False, "proof_replay": False, "canonical_acceptance": False}


def authenticate_recent_originals(manifest, api, metadata):
    require(api["schema"] == "p196-code1-head-core-recent-originals-api-v1" and
            api["status"] == "FROZEN_2_ORIGINALS_ONLY_NO_RECOMPILE",
            "recent original API identity")
    require(api["selected_modules"] == RECENT_SELECTED_MODULES and
            manifest["selected_recent_modules"] == RECENT_SELECTED_MODULES,
            "exact two restoration-only originals")
    require(set(metadata) == set(api["metadata_bindings"]),
            "complete staged recent-original metadata")
    batches = api["batches"]
    require(set(batches) == {"native33"},
            "exact selected Native33 original history")
    require(manifest["prior_recent_verifications"] == batches and
            manifest["recent_originals"] == api["original_objects"],
            "complete recent-original history and row preservation")
    originals = {row["module"]: row for row in manifest["original_objects"]}
    selected = {row["module"]: row for row in api["original_objects"]}
    require(len(api["original_objects"]) == len(selected) == 2 and
            sorted(selected) == RECENT_SELECTED_MODULES,
            "unique recent-original rows")
    require(all(originals.get(module) == row for module, row in selected.items()),
            "all selected recent rows equal current restoration")
    require(not set(selected).intersection(dict(SUBJECTS)),
            "successful original source must never be invoked")
    expected_counts = {"native33": 2}
    seen = set()
    records = []
    for batch_name in ("native33",):
        batch = batches[batch_name]
        modules = batch["modules"]
        require(modules == sorted(set(modules)) and
                len(modules) == expected_counts[batch_name] and not seen.intersection(modules),
                "exact disjoint original batch selection")
        require(set(modules) <= set(selected), "unknown recent original")
        seen.update(modules)
        filename = batch["result_file"]
        require(filename in metadata and
                batch["original_result"] == api["metadata_bindings"][filename],
                "original result metadata identity")
        result = metadata[filename]
        require(result["canonical_acceptance"] is False and result["ledger_changed"] is False and
                result["old_source_compiles"] == 0 and result["old_proof_replays"] == 0,
                "original qualification and no historical rebuild")
        rows = {row["module"]: row for row in result["subjects"]}
        require(len(rows) == len(result["subjects"]), "unique original result subjects")
        expected_status = "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"
        require(batch["expected_subject_status"] == expected_status,
                "local and official original outcomes remain distinct")
        custody = batch["custody"]
        require(re.fullmatch(r"[0-9a-f]{40}", custody["commit"]) is not None,
                "immutable recent original custody commit")
        custody_prefix = safe_name(custody["prefix"])
        for module in modules:
            row = selected[module]
            original = rows[module]
            require(original["status"] == expected_status and
                    original["source"] == row["source"] and
                    original["object"] == original["retained_original_object"] == row["object"] and
                    original["execution"] == row["original_execution"] and
                    original["axioms"] == row["printed_axioms"],
                    "complete original source/object/cost/axiom identity")
            execution = row["original_execution"]
            require(execution["returncode"] == 0 and execution["termination"] is None and
                    execution["wall_limit_seconds"] == 1200 and
                    execution["address_space_limit_bytes"] == 6442450944,
                    "original successful bounded process")
            require(row.get("new_compile_requested", False) is False and
                    row.get("proof_replay_requested", False) is False and
                    isinstance(row["qualification"], str) and row["qualification"],
                    "original-only reuse and preserved qualification")
            for audit in row["printed_axioms"]:
                require(isinstance(audit["declaration"], str) and audit["declaration"] and
                        set(audit["axioms"]) <= ALLOWED_AXIOMS,
                        "original permitted printed axiom record")
            transport = row["transport"]
            require(transport["retained_commit"] == custody["commit"] and
                    safe_name(transport["retained_path"]).startswith(custody_prefix + "/") and
                    transport["kind"] == "gzip",
                    "exact immutable original transport class and location")
            require(0 < row["object"]["bytes"] <= 67108864,
                    "bounded original object identity")
            records.append({"module": module, "source": row["source"], "object": row["object"],
                "original_execution": execution, "printed_axioms": row["printed_axioms"],
                "original_status": original["status"],
                "original_source_changed": original.get("source_changed"),
                "qualification": row["qualification"], "transport": transport,
                "batch": batch_name, "raw_verification_completed": False,
                "new_compile": False, "proof_replay": False})
    require(seen == set(RECENT_SELECTED_MODULES), "complete two-original metadata coverage")
    native33 = authenticate_native33_originals(manifest, api, metadata)
    return {"schema": "p196-code1-head-core-recent-original-authentication-v1",
            "status": "EXACT_2_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
            "selected_modules": RECENT_SELECTED_MODULES, "objects": records,
            "batch_counts": expected_counts,
            "native33_originals": native33, "original_costs_unchanged": True,
            "local_qualifications_preserved": True, "raw_verification_completed": False,
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}


def authenticate_forest_originals(manifest, api, metadata):
    legacy = metadata["HISTORICAL_RECENT65_API.json"]
    require(api["historical_recent65_api"] == HISTORICAL_RECENT65_API_PIN and
            legacy["schema"] == "p196-five-roots-next-column-recent-originals-api-v1" and
            legacy["status"] == "FROZEN_65_ORIGINALS_ONLY_NO_RECOMPILE" and
            len(legacy["original_objects"]) == 65, "complete prior65 history retained")
    old_rows = {r["module"]: r for r in legacy["original_objects"]}
    rows = {r["module"]: r for r in api["original_objects"]}
    for name in ("native7", "global96"):
        require(api["batches"][name] == legacy["batches"][name],
                "unchanged original selected history")
        require(all(rows[m] == old_rows[m] for m in api["batches"][name]["modules"]),
                "unchanged selected prior65 rows")
    batch = api["batches"]["forest7"]
    custody = batch["custody"]
    original = metadata["RECENT_FOREST7_RESULT.json"]
    auth = metadata["RECENT_FOREST7_AUTH.json"]
    locators = metadata["RECENT_FOREST7_OBJECTS.json"]
    publication = metadata["RECENT_FOREST7_PUBLICATION.json"]
    run = {"run_id": 52047547982, "job_id": 160930649182, "attempt": 1,
           "head_sha": "8a09417faadcf5191fad4bd7f2b6df1cc28b7e13"}
    require(original["schema"] == "p196-generic-forest-seven-source-verification-result-v1" and
            original["status"] == "GENERIC_FOREST_SEVEN_OFFICIAL_VERIFICATION_PASS" and
            original["official_subjects"] == original["native_invocations"] == 7 and
            original["restored_original_count"] == 26 and
            original["activation"]["commit"] == run["head_sha"] and
            original["activation"]["run_id"] == str(run["run_id"]) and
            original["activation"]["run_attempt"] == 1, "original Forest7 successful run")
    require(auth["schema"] == "p196-generic-forest-seven-original-metadata-authentication-v1" and
            auth["status"] ==
            "SEVEN_ORIGINAL_PROCESSES_OUTPUTS_ENVELOPES_COMPRESSED_BYTES_AND_AXIOMS_MATCH_RAW_DECODE_PENDING" and
            auth["run_id"] == run["run_id"] and auth["job_id"] == run["job_id"] and
            auth["run_attempt"] == 1 and auth["head_sha"] == run["head_sha"] and
            auth["original_result"] == batch["original_result"],
            "exact original Forest7 authentication")
    require(locators["schema"] == "p196-forest7-original-object-locators-v1" and
            locators["original_run"] == run and publication["original_run"] == run and
            locators["original_result"] == publication["original_result"] == batch["original_result"],
            "exact Forest7 result and locator provenance")
    require(publication["schema"] == "p196-forest7-original-custody-reference-publication-v1" and
            publication["status"] == "PUBLISHED_EXACT_ORIGINAL_CUSTODY_RAW_VERIFICATION_PENDING" and
            publication["ordinary_create_once"] is True and publication["forced"] is False,
            "original Forest7 custody publication")
    require(all(publication[k] == custody[k] for k in ("commit", "tree", "sole_parent", "reference")) and
            publication["owned_prefix"] == custody["prefix"] == locators["owned_prefix"] and
            publication["object_locators"] == custody["object_locators"] and
            publication["manifest"] == custody["manifest"] and
            publication["independent_root_peer"] == custody["independent_root_peer"] and
            publication["post_reference"]["ref"] == "refs/heads/" + custody["reference"] and
            publication["post_reference"]["object"]["sha"] == custody["commit"] and
            publication["post_reference"]["object"]["type"] == "commit",
            "exact published Forest7 immutable boundary")
    require(publication["raw_objects_installed"] == 0 and
            publication["additional_native_invocations"] == 0 and
            publication["accepted_source_recompilations"] == 0 and
            publication["canonical_acceptance"] is False and publication["ledger_adoption"] is False,
            "historical publication is not a raw-install or canonical claim")
    require(auth["original_toolchain"] == original["toolchain"] and
            auth["original_foundation"] == original["foundation"] and
            auth["original_shared_import_root"] == original["shared_import_root"] and
            auth["qualified_forward_original"] == original["qualified_forward_original"],
            "complete original global receipts")
    forward = original["qualified_forward_original"]
    require(forward["original_status"] == "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY" and
            forward["official_acceptance"] is False and forward["ledger_adoption"] is False and
            forward["canonical_acceptance"] is False and
            forward["source"] == next(r["source"] for r in manifest["original_objects"]
                                      if r["module"] == "P196.W20ScalarT240.ActualPrefixForward"),
            "historical diagnostic Forward is not promoted")
    results = {r["module"]: r for r in original["subjects"]}
    authenticated = {r["module"]: r for r in auth["successful_originals"]}
    retained = {r["module"]: r for r in locators["objects"]}
    require(len(results) == len(original["subjects"]) == 7 and
            len(authenticated) == len(auth["successful_originals"]) == 7 and
            len(retained) == len(locators["objects"]) == 7 and
            set(results) == set(authenticated) == set(retained),
            "all seven original Forest7 records retained uniquely")
    require(auth["counts"]["passed"] == auth["counts"]["invocations"] == 7 and
            auth["counts"]["failed"] == auth["counts"]["blocked"] == 0 and
            auth["counts"]["printed_axioms"] == 23, "complete original Forest7 outcome counts")
    for module, result in results.items():
        a, locator = authenticated[module], retained[module]
        require(result["status"] == a["original_status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                result["source"] == a["source"] == locator["source"] and
                result["object"] == result["retained_original_object"] == a["raw_object"] == locator["raw_object"] and
                result["execution"] == a["execution"] == locator["original_execution"] and
                result["axioms"] == a["axioms"] == locator["printed_axioms"],
                "all seven full original source/process/object/axiom identities")
        require(a["compressed"] == locator["compressed"] == locator["transport"]["pin"] and
                a["envelope"] == locator["original_envelope"] and
                a["stdout"] == locator["stdout"] == result["execution"]["stdout"] and
                a["stderr"] == locator["stderr"] == result["execution"]["stderr"],
                "original Forest7 output and gzip identities")
    selected = batch["modules"]
    require(selected == FOREST7_SELECTED_MODULES and
            not set(selected).intersection(dict(SUBJECTS)), "four Forest7 originals never compiled")
    for module in selected:
        row, result, locator = rows[module], results[module], retained[module]
        require(row["original_toolchain"] == original["toolchain"] and
                row["historical_qualified_forward_preserved"] == forward and
                row["qualification"] == result["status"] and
                row["transport"]["pin"] == locator["compressed"] and
                row["transport"]["retained_path"] == locator["transport"]["retained_path"] and
                row["transport"]["retained_commit"] == custody["commit"] and
                row["canonical_acceptance"] is False and row["ledger_adoption"] is False,
                "selected Forest7 exact provenance and pending raw transport")
    return {"schema": "p196-through36-light-forest7-original-authentication-v1",
            "status": "FOUR_SELECTED_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
            "original_run": run, "selected_modules": selected, "original_successes_preserved": 7,
            "original_costs_unchanged": True, "qualified_forward_preserved": forward,
            "raw_verification_completed": False, "raw_installations": 0,
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_adoption": False}


def authenticate_native33_originals(manifest, api, metadata):
    legacy = metadata["HISTORICAL_NATIVE33_RECENT10_API.json"]
    require(api["historical_native33_recent10_api"] == HISTORICAL_NATIVE33_RECENT10_API_PIN and
            legacy["schema"] == "p196-through36-light-recent-originals-api-v1" and
            legacy["status"] == "FROZEN_10_ORIGINALS_ONLY_NO_RECOMPILE" and
            len(legacy["original_objects"]) == 10, "complete prior10 original API")
    rows = {r["module"]: r for r in api["original_objects"]}
    batch = api["batches"]["native33"]
    custody = batch["custody"]
    original = metadata["RECENT_NATIVE33_RESULT.json"]
    auth = metadata["RECENT_NATIVE33_AUTH.json"]
    locators = metadata["RECENT_NATIVE33_OBJECTS.json"]
    previous = metadata["RECENT_NATIVE33_RESTORATION.json"]
    retained = metadata["RECENT_NATIVE33_MANIFEST.json"]
    boundary = metadata["RECENT_NATIVE33_BOUNDARY.json"]
    readbacks = metadata["RECENT_NATIVE33_READBACKS.json"]
    publication = metadata["RECENT_NATIVE33_PUBLICATION.json"]
    run = {"run_id": 52068797408, "run_attempt": 1, "job_id": 160998588408,
           "head": "5e47c88bb257f674b3becfb95bb35d7cdc84fb28"}
    require(original["schema"] == "p196-through36-light-source-verification-result-v1" and
            original["status"] == "SUBJECT_FAILURES_PRESERVED" and
            original["official_subjects"] == 33 and
            original["native_invocations"] == original["completed_process_records"] == 20 and
            original["native_invocations_count_is_lower_bound"] is False and
            original["started_without_final_process_record"] == [] and
            original["restored_original_count"] == 153 and
            original["activation"]["commit"] == run["head"] and
            original["activation"]["run_id"] == str(run["run_id"]) and
            original["activation"]["run_attempt"] == run["run_attempt"],
            "exact completed Native33 original run")
    require(original["canonical_acceptance"] is False and original["ledger_changed"] is False and
            original["old_source_compiles"] == original["old_proof_replays"] ==
            original["accepted_original_recompiles"] == original["native195_raw_objects_adopted"] == 0,
            "original dependency qualifications and no old proof replay")
    require(auth["schema"] == "p196-through36-light-original-evidence-authentication-v1" and
            auth["status"] ==
            "ORIGINAL_COMPILE_AXIOM_GLOBAL_AND_COMPRESSED_TRANSPORT_RECORDS_AUTHENTICATED_RAW_INSTALLATION_PENDING" and
            {k: auth[k] for k in ("run_id", "run_attempt", "job_id", "head")} == run and
            auth["result"] == batch["original_result"] and
            auth["summary"] == {"checks": 613, "passed": 613, "failed": 0,
                "successful_sources": 14, "failed_sources": 6, "blocked_sources": 13,
                "completed_invocations": 20, "accepted_prints": 15} and
            len(auth["checks"]) == 613 and all(c["pass"] is True for c in auth["checks"]),
            "exact complete original Native33 authentication")
    require(auth["original_toolchain"] == original["toolchain"] and
            auth["original_foundation"] == original["foundation"] and
            auth["canonical_acceptance"] is False and auth["ledger_changed"] is False and
            auth["raw_gzip_decompressions"] == auth["new_compiler_invocations_in_this_authentication"] == 0,
            "complete original globals and truthful pending raw verification")
    dependency_receipts = auth["original_dependency_authentication"]
    require(dependency_receipts == {
                "recent": original["authenticated_recent_originals"],
                "std2": original["authenticated_std2_original"],
                "qualified_forward": original["qualified_forward_original"],
                "selected_official": original["reused_official_originals"],
                "subject_history": original["subject_history_authentication"],
                "shared_import_root": original["shared_import_root"]},
            "complete original dependency authentication receipts")
    require(original["authenticated_recent_originals"]["raw_verification_completed"] is True and
            len(original["authenticated_recent_originals"]["objects"]) == 10 and
            all(r["raw_verification_completed"] is True
                for r in original["authenticated_recent_originals"]["objects"]) and
            original["authenticated_std2_original"]["raw_decode_completed"] is True and
            original["authenticated_std2_original"]["raw_object_installed"] is True and
            original["shared_import_root"]["original_imports"] == 153 and
            original["shared_import_root"]["new_subject_destinations"] == 33,
            "actual complete post-restoration receipts, retaining nested historical snapshots")
    require(previous["schema"] == "p196-through36-light-restoration-v1" and
            len(previous["subjects"]) == 33 and
            auth["restoration"] == api["metadata_bindings"]["RECENT_NATIVE33_RESTORATION.json"],
            "exact prior frozen source and restoration scope")
    old_objects = previous["original_objects"] + previous["foundation_bundle"]["selected"]
    current_objects = {r["module"]: r for r in
                       manifest["original_objects"] + manifest["foundation_bundle"]["selected"]}
    prior_objects = {r["module"]: r for r in old_objects}
    selected_prior = {module: row for module, row in current_objects.items()
                      if module not in NATIVE33_SELECTED_MODULES}
    require(len(old_objects) == len(prior_objects) == 153 and
            len(current_objects) == 55 and len(selected_prior) == 53 and
            not set(NATIVE33_SELECTED_MODULES).intersection(prior_objects) and
            all(prior_objects.get(module) == row for module, row in selected_prior.items()),
            "all53 selected prior original rows exact; complete153 history retained")
    require([r["module"] for r in original["subjects"]] ==
            [r["module"] for r in previous["subjects"]],
            "complete original33 subject order")
    for subject, result in zip(previous["subjects"], original["subjects"]):
        require(result["source_git_blob"] == subject["source"]["git_blob"] and
                result["prior_status"] == subject["prior_status"],
                "original source and prior-status identity")
        if "source" in result:
            require(result["source"] == subject["source"], "full original invoked source pin")
    results = {r["module"]: r for r in original["subjects"]}
    successful = {m: r for m, r in results.items()
                  if r["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"}
    failures = {m: r for m, r in results.items() if r["status"] == "OFFICIAL_COMPILE_FAILED"}
    blocked = {m: r for m, r in results.items() if r["status"] == "BLOCKED_BY_FAILED_SUBJECT"}
    require(len(results) == 33 and len(successful) == 14 and len(failures) == 6 and len(blocked) == 13 and
            set(results) == set(successful) | set(failures) | set(blocked) and
            original["successful_subjects"] == sorted(successful),
            "exact14 successful, six failed and thirteen blocked originals")
    authenticated = {r["module"]: r for r in auth["successes"]}
    objects = {r["module"]: r for r in locators["objects"]}
    require(len(authenticated) == len(auth["successes"]) == len(objects) == len(locators["objects"]) == 14 and
            set(authenticated) == set(objects) == set(successful),
            "all14 original successful records unique")
    require({r["module"] for r in auth["rejected"]} == set(failures) and
            {r["module"] for r in auth["blocked"]} == set(blocked) and
            all("execution" not in r for r in blocked.values()),
            "failed and uninvoked original history preserved")
    for rejected in auth["rejected"]:
        failed = failures[rejected["module"]]
        require(rejected["original_status"] == failed["status"] and
                rejected["source"] == failed["source"] and
                rejected["execution"] == failed["execution"] and
                rejected["stdout"] == failed["execution"]["stdout"] and
                rejected["stderr"] == failed["execution"]["stderr"] and
                failed["execution"]["returncode"] != 0,
                "complete failed original source/process/output history")
    for blocked_record in auth["blocked"]:
        require(blocked_record == blocked[blocked_record["module"]],
                "complete uninvoked original blocked history")
    require(locators["schema"] == "p196-through36-light-original-object-locators-v1" and
            locators["original_run"] == run and locators["original_result"] == batch["original_result"] and
            locators["authentication"] == api["metadata_bindings"]["RECENT_NATIVE33_AUTH.json"],
            "exact original Native33 locator provenance")
    require(publication["schema"] == "p196-through36-light-original-custody-reference-publication-v1" and
            publication["status"] == "EXACT_ORIGINAL_CUSTODY_PUBLISHED_RAW_REUSE_PENDING" and
            publication["original_run"] == run and
            publication["ordinary_create_once"] is True and publication["forced"] is False,
            "ordinary original Native33 custody publication")
    require(publication["raw_objects_installed"] == 0 and
            publication["additional_native_invocations"] == 0 and
            publication["accepted_source_recompilations"] == 0 and
            publication["canonical_acceptance"] is False and publication["ledger_adoption"] is False,
            "custody publication preserves raw-pending and noncanonical qualifications")
    require(all(publication[k] == custody[k] == locators[k] for k in ("commit", "tree", "sole_parent")) and
            publication["owned_prefix"] == custody["prefix"] == locators["prefix"] and
            publication["reference"] == custody["reference"] == locators["proposed_reference"] and
            publication["post_reference"]["ref"] == "refs/heads/" + custody["reference"] and
            publication["post_reference"]["object"]["sha"] == custody["commit"] and
            publication["post_reference"]["object"]["type"] == "commit",
            "exact immutable Native33 published reference")
    require(publication["manifest"] == custody["manifest"] ==
            api["metadata_bindings"]["RECENT_NATIVE33_MANIFEST.json"] and
            publication["object_locators"] == custody["object_locators"] ==
            api["metadata_bindings"]["RECENT_NATIVE33_OBJECTS.json"] and
            publication["boundary"] == custody["boundary"] ==
            api["metadata_bindings"]["RECENT_NATIVE33_BOUNDARY.json"] and
            publication["readbacks"] == custody["readbacks"] ==
            api["metadata_bindings"]["RECENT_NATIVE33_READBACKS.json"] and
            publication["independent_root_peer"] == custody["independent_root_peer"],
            "complete immutable custody metadata bindings")
    peer = metadata["RECENT_NATIVE33_CUSTODY_PEER.json"]
    require(custody["independent_root_peer"] ==
            api["metadata_bindings"]["RECENT_NATIVE33_CUSTODY_PEER.json"] and
            peer["schema"] == "p196-root-native33-immutable-custody-review-v1" and
            peer["status"] == "CLOSED_METADATA_BOUNDARY_ONLY_RAW_REUSE_PENDING" and
            peer["candidate"] == custody["commit"] and peer["tree"] == custody["tree"] and
            peer["sole_parent"] == custody["sole_parent"] and
            peer["proposed_reference"] == custody["reference"] and
            peer["checks"] == {"checks": 271, "preserved": 117, "added": 135, "total": 252} and
            publication["original_result"] == batch["original_result"] and
            publication["authentication"] == api["metadata_bindings"]["RECENT_NATIVE33_AUTH.json"],
            "exact closed custody peer and original result publication")
    require(all(x["commit"] == custody["commit"] and x["tree"] == custody["tree"]
                for x in (retained, boundary, readbacks)) and
            retained["counts"]["original_successes"] == 14 and
            retained["counts"]["full_compressed_readbacks"] == 14 and
            boundary["added_owned_leaves"] == 135 and
            boundary["preserved_owned_leaves"] == 117 and
            boundary["modifications"] == boundary["deletions"] == 0,
            "exact135-path original custody boundary")
    rb = {r["pin"]["git_blob"]: r for r in readbacks["compressed_readbacks"]}
    require(len(rb) == len(readbacks["compressed_readbacks"]) == 14,
            "complete committed original gzip readbacks")
    forward = original["qualified_forward_original"]
    require(forward["original_status"] == "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY" and
            forward["official_acceptance"] is False and forward["canonical_acceptance"] is False and
            forward["ledger_adoption"] is False and
            forward["raw_decode_and_identity_verification"] == "EXACT_BEFORE_INSTALL",
            "historical qualified Forward remains unpromoted")
    for module, result in successful.items():
        a, locator = authenticated[module], objects[module]
        require(result["status"] == a["original_status"] == locator["original_status"] and
                result["source"] == a["source"] == locator["source"] and
                result["object"] == result["retained_original_object"] == a["raw_object"] == locator["raw_object"] and
                result["execution"] == a["original_execution"] == locator["original_execution"] and
                result["axioms"] == a["printed_axioms"] == locator["printed_axioms"],
                "complete original Native33 source/process/object/axiom records")
        require(a["compressed"] == locator["compressed"] == locator["transport"]["pin"] and
                a["envelope"] == locator["envelope"] == locator["retained_envelope"]["pin"] and
                a["stdout"] == locator["stdout"] == result["execution"]["stdout"] and
                a["stderr"] == locator["stderr"] == result["execution"]["stderr"],
                "exact original Native33 outputs and compressed identities")
        readback = rb[a["compressed"]["git_blob"]]
        require(readback["pin"] == a["compressed"] and
                readback["commit"] == custody["commit"] and
                readback["path"] == locator["transport"]["retained_path"] and
                readback["exact_original_base64"] is True and
                readback["raw_gzip_decompression"] is False,
                "full committed original gzip readback without raw-install claim")
    selected = batch["modules"]
    require(selected == NATIVE33_SELECTED_MODULES and set(selected) <= set(successful) and
            not set(selected).intersection(dict(SUBJECTS)),
            "only selected Native33 successful originals restored")
    for module in selected:
        row, result, locator = rows[module], successful[module], objects[module]
        require(row["original_toolchain"] == original["toolchain"] and
                row["historical_qualified_forward_preserved"] == forward and
                row["qualification"] == result["status"] and
                row["source_changed"] == result["source_changed"] and
                row["transport"]["pin"] == locator["compressed"] and
                row["transport"]["retained_commit"] == custody["commit"] and
                row["transport"]["retained_path"] == locator["transport"]["retained_path"] and
                row["canonical_acceptance"] is False and row["ledger_adoption"] is False,
                "selected Native33 provenance and mandatory raw transport")
    return {"schema": "p196-native33-original-authentication-v1",
            "status": "SELECTED_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
            "original_run": run, "selected_modules": selected,
            "complete_original_success_count": 14,
            "complete_original_failure_count": 6, "complete_original_blocked_count": 13,
            "raw_verification_completed": False, "raw_installations": 0,
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_adoption": False}

def authenticate_prior_head13_attempt(manifest, history, metadata):
    prior = manifest["prior_head13_verification"]
    require(prior["schema"] == "p196-head25-thirteen-cover-prior-attempt-v1" and
            prior["status"] == "FULL_ORIGINAL_FAILURE_AND_BLOCKED_DEPENDENT_PRESERVED" and
            prior["metadata_bindings"] == history["prior_head13_metadata_bindings"] ==
            PRIOR_HEAD13_METADATA_PINS and set(metadata) == set(PRIOR_HEAD13_METADATA_PINS),
            "exact five retained original Head13 metadata files")
    old = metadata["PRIOR_HEAD13_RESULT.json"]
    auth = metadata["PRIOR_HEAD13_AUTHENTICATION.json"]
    diagnostic = metadata["PRIOR_HEAD13_DIAGNOSTICS.json"]
    custody = metadata["PRIOR_HEAD13_CUSTODY_HANDOFF.json"]
    publication = metadata["PRIOR_HEAD13_PUBLICATION.json"]
    run = {"run_id": 52141826805, "job_id": 161232338751, "attempt": 1,
           "head": "849d49d9d2318b3e6a87a8c95c293b0678b71486"}
    require(prior["original_run"] == history["original_head13_run"] == run and
            old["schema"] == "p196-head25-thirteen-cover-two-source-verification-result-v1" and
            old["status"] == "SUBJECT_FAILURES_PRESERVED" and
            old["activation"]["commit"] == run["head"] and
            old["activation"]["run_id"] == str(run["run_id"]) and
            old["activation"]["run_attempt"] == run["attempt"] and
            old["official_subjects"] == 2 and old["restored_original_count"] == 57 and
            old["native_invocations"] == old["completed_process_records"] == 1 and
            old["native_invocations_count_is_lower_bound"] is False and
            old["started_without_final_process_record"] == [] and
            old["successful_subjects"] == [] and len(old["subjects"]) == 2 and
            old["canonical_acceptance"] is False and old["ledger_changed"] is False and
            all(old[k] == 0 for k in ("old_source_compiles", "old_proof_replays",
                "old_kernel_object_keys_recomputed", "accepted_original_recompiles",
                "native195_raw_objects_adopted")),
            "exact completed original one-failure/one-blocked attempt")
    require(old["subject_history_authentication"]["prior_histories"] ==
            prior["original_subject_history"]["subjects"] and
            prior["original_subject_history"]["schema"] ==
            "p196-head25-thirteen-cover-two-subject-history-v1" and
            prior["original_subject_history"]["status"] ==
            "EXPLICIT_TWO_FIRST_INVOCATIONS_NO_OBSERVED_FAILURE_CLAIM" and
            prior["original_subject_history"]["counts"] == {
                "current_source_first_invocations": 2,
                "observed_failure_repair_invocations": 0,
                "qualification_gap_reverifications": 0, "accepted_original_recompiles": 0} and
            old["subjects"] == prior["original_subject_records"] ==
            history["original_head13_subject_records"],
            "complete original first-attempt history and actual outcomes retained")
    require(auth["schema"] == "p196-head13-original-authentication-v1" and
            auth["passed"] == 228 and auth["failed"] == [] and
            auth["inputs"]["original_result"] == PRIOR_HEAD13_METADATA_PINS["PRIOR_HEAD13_RESULT.json"] and
            auth["counts"] == {"subjects": 2, "original_imports": 57, "foundations": 50,
                "other_originals": 7, "source_invocations": 1, "successful": 0, "failed": 1,
                "blocked": 1, "accepted_print_reports": 0, "retained_text_groups": 2,
                "new_object_envelopes": 0} and
            auth["failed_subjects"] == old["subjects"][:1] and
            auth["blocked_subjects"] == old["subjects"][1:] and
            auth["successful_subjects"] == [] and auth["new_original_objects"] == [] and
            auth["canonical_acceptance"] is False and auth["ledger_adoption"] is False,
            "original complete authentication and zero-success boundary")
    data, cover = old["subjects"]
    require([r["module"] for r in old["subjects"]] == list(dict(SUBJECTS)) and
            data["status"] == "OFFICIAL_COMPILE_FAILED" and
            data["execution"]["returncode"] == 1 and data["execution"]["termination"] is None and
            data["execution"]["wall_limit_seconds"] == 1200 and
            data["execution"]["address_space_limit_bytes"] == 6442450944 and
            not any(k in data for k in ("object", "axiom_audit", "compressed_object", "partial_object")) and
            cover["status"] == "BLOCKED_BY_FAILED_SUBJECT" and
            cover["unmet_dependencies"] == [data["module"]] and
            not any(k in cover for k in ("execution", "object", "axiom_audit", "compressed_object")),
            "failed Data has no accepted object and Cover was never invoked")
    require(diagnostic["schema"] == "p196-head13-original-diagnostics-v1" and
            all(diagnostic[k] == v for k, v in run.items()) and
            diagnostic["original_result"] == PRIOR_HEAD13_METADATA_PINS["PRIOR_HEAD13_RESULT.json"] and
            diagnostic["source_module"] == data["module"] and diagnostic["source"] == data["source"] and
            diagnostic["execution"] == data["execution"] and
            diagnostic["stdout"] == data["execution"]["stdout"] and
            diagnostic["stderr"] == data["execution"]["stderr"] and
            diagnostic["blocked"] == [cover] and
            diagnostic["accepted_new_sources"] == diagnostic["accepted_new_objects"] == 0,
            "complete original diagnostic and costs")
    verify_bytes(diagnostic["diagnostic"].encode("utf-8"), diagnostic["stdout"],
                 "retained failing Data diagnostic text")
    require(custody["schema"] == "p196-head13-original-custody-handoff-v1" and
            custody["candidate"] == "ca275f98f3a2e688628a49b8e35f8afe81ca5726" and
            custody["sole_parent"] == run["head"] and
            custody["original_result"] == PRIOR_HEAD13_METADATA_PINS["PRIOR_HEAD13_RESULT.json"] and
            custody["authentication"] == PRIOR_HEAD13_METADATA_PINS["PRIOR_HEAD13_AUTHENTICATION.json"] and
            custody["diagnostics"] == PRIOR_HEAD13_METADATA_PINS["PRIOR_HEAD13_DIAGNOSTICS.json"] and
            publication["schema"] == "p196-head13-original-custody-publication-v1" and
            publication["status"] == "EXACT_EVIDENCE_REF_PUBLISHED_AND_READ_BACK" and
            publication["commit"] == custody["candidate"] and
            publication["tree"] == custody["tree"] and publication["sole_parent"] == run["head"] and
            publication["handoff"] == PRIOR_HEAD13_METADATA_PINS["PRIOR_HEAD13_CUSTODY_HANDOFF.json"] and
            publication["result"] == custody["original_result"] and
            publication["authentication"] == custody["authentication"] and
            publication["actual_ref"]["ref"] == publication["ref"] ==
            "refs/heads/research/494839-head25-thirteen-cover-evidence-52141826805" and
            publication["actual_ref"]["object"]["sha"] == custody["candidate"] and
            publication["canonical_acceptance"] is False and publication["ledger_adoption"] is False,
            "published immutable original failure custody")
    return old["subjects"]

def authenticate_subject_history(manifest, history, original, prior_head13):
    require(history["schema"] == "p196-head25-thirteen-cover-two-subject-history-v2" and
            history["status"] == "EXPLICIT_ONE_OBSERVED_FAILURE_REPAIR_AND_ONE_BLOCKED_FIRST_INVOCATION" and
            manifest["subject_history"] == history,
            "exact repaired and blocked-first-invocation history")
    require(history["counts"] == {"current_source_first_invocations": 1,
                "observed_failure_repair_invocations": 1,
                "qualification_gap_reverifications": 0, "accepted_original_recompiles": 0} and
            history["canonical_acceptance"] is False and history["ledger_adoption"] is False and
            history["native195_raw_objects_adopted"] == 0 and
            history["prior_subjects_must_be_disjoint"] is True,
            "one failure repair, one blocked first invocation, and no original proof replay")
    require([r["module"] for r in history["subjects"]] == list(dict(SUBJECTS)) and
            len(history["subjects"]) == 2,
            "exact ordered two subjects")
    require(history["original_native33_result"] ==
            manifest["prior_recent_verifications"]["native33"]["original_result"] and
            original["schema"] == "p196-through36-light-source-verification-result-v1" and
            len(original["subjects"]) == 33,
            "complete retained Native33 history")
    prior_modules = {r["module"] for r in original["subjects"]}
    originals = {r["module"] for r in manifest["original_objects"] +
                 manifest["foundation_bundle"]["selected"]}
    require(len(prior_modules) == 33 and
            not prior_modules.intersection(dict(SUBJECTS)) and
            not originals.intersection(dict(SUBJECTS)),
            "new source is disjoint from prior33 subjects and all57 imports")
    prior_rows = authenticate_prior_head13_attempt(manifest, history, prior_head13)
    for index, (subject, saved, old_row) in enumerate(zip(
            manifest["subjects"], history["subjects"], prior_rows)):
        module = subject["module"]
        changed = index == 0
        require(saved["module"] == old_row["module"] == module and
                saved["current_source"] == subject["source"] and
                saved["previous_source"] == subject["previous_source"] and
                subject["previous_source"]["git_blob"] == PREVIOUS_SOURCE_PINS[module] ==
                old_row["source_git_blob"] and
                saved["prior_status"] == subject["prior_status"] ==
                SUBJECT_PRIOR_STATUS[module] == old_row["status"] and
                (subject["source"] != subject["previous_source"]) is changed and
                (not changed or subject["previous_source"] == old_row["source"]),
                "exact current source and observed or blocked predecessor")
        require(saved["verification_kind"] == subject["verification_kind"] ==
                SUBJECT_VERIFICATION_KIND[module] and
                saved["preparation_kind"] == subject["preparation_kind"] ==
                SUBJECT_PREPARATION_KIND[module],
                "exact repair versus blocked first-invocation category")
        require(saved["source_changed"] is changed and
                saved["original_subject_invocation_observed"] is changed and
                saved["original_failure_claimed"] is changed and
                saved["new_source_invoked"] is False and
                saved["successful_original_recompile"] is False and
                saved["source_peer"] in manifest["source_reviews"],
                "source review and complete original outcome are retained without new invocation")
    return {"schema": "p196-head25-thirteen-cover-two-subject-history-authentication-v2",
            "status": "EXACT_ONE_OBSERVED_FAILURE_REPAIR_AND_ONE_BLOCKED_FIRST_INVOCATION",
            "prior_histories": history["subjects"],
            "original_native33_result": history["original_native33_result"],
            "original_head13_metadata": PRIOR_HEAD13_METADATA_PINS,
            "original_head13_run": history["original_head13_run"],
            "original_head13_subject_records": prior_rows,
            "planned_current_source_first_invocations": 1,
            "planned_observed_failure_repair_invocations": 1,
            "planned_qualification_gap_reverifications": 0,
            "raw_objects_adopted_from_native195": 0,
            "accepted_original_recompiles": 0, "canonical_acceptance": False}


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
    require(inventory["selected_object_files"] == 50 and
            inventory["declared_regular_bytes"] == bundle["cache_regular_bytes"],
            "foundation restoration totals")
    receipt = {"retained_commit": bundle["retained_commit"], "original_run_id": bundle["original_run_id"],
        "archive_sha256": archive["zip_sha256"], "archive_bytes": size, "inner": inner_pin,
        "inspection": inventory, "decompression": process, "selected": bundle["selected"],
        "original_actions_artifact_downloads": 0, "new_scoped_inner_streams": 1,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "ledger_read_or_installed": False, "old_acceptance_reclassified": False}
    atomic_json(output / "FOUNDATION_RESTORATION.json", receipt)
    progress.update(status="EXACT_50_ORIGINALS_RESTORED", selected_objects=50)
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
    header = {"schema": "p196-head25-thirteen-cover-two-retained-text-parts-v1", "kind": kind, "module": module,
              "whole": whole, "parts": count, "part_byte_limit": 262144}
    def emit(marker, value):
        raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        print(marker + base64.b64encode(raw).decode(), flush=True)
    emit("P196_HEAD25_THIRTEEN_COVER_TWO_RETAINED_BEGIN_BASE64=", header)
    parts = []
    for index in range(count):
        chunk = data[index * 262144:(index + 1) * 262144]
        part = {"index": index, **pin_bytes(chunk)}
        emit("P196_HEAD25_THIRTEEN_COVER_TWO_RETAINED_PART_BASE64=",
             {**header, "part": part, "content_base64": base64.b64encode(chunk).decode()})
        parts.append(part)
    complete = {**header, "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "part_pins": parts, "log_emitted": True}
    emit("P196_HEAD25_THIRTEEN_COVER_TWO_RETAINED_END_BASE64=", complete)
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


def authenticate_head13_native33_originals(manifest, api, metadata):
    current_list = manifest["original_objects"] + manifest["foundation_bundle"]["selected"]
    current = {row["module"]: row for row in current_list}
    require(len(manifest["original_objects"]) == 7 and
            len(manifest["foundation_bundle"]["selected"]) == 50 and
            len(current_list) == len(current) == 57,
            "exact current Head13 original partition before historical projection")
    previous = metadata["RECENT_NATIVE33_RESTORATION.json"]
    prior_list = previous["original_objects"] + previous["foundation_bundle"]["selected"]
    prior = {row["module"]: row for row in prior_list}
    require(len(prior_list) == len(prior) == 153,
            "complete unique historical153 original rows")
    added = ("P196.W20ScalarT240.ActualPrefixGuardedForward",
             "P196.W20ScalarT240.PrefixTreeMembership")
    extra_rows = [row for row in manifest["original_objects"] if row["module"] in added]
    require(len(extra_rows) == 2 and {row["module"] for row in extra_rows} == set(added) and
            all(prior.get(module) == current[module] for module in added),
            "both added legacy imports retain complete exact historical rows and qualifications")
    module = "P196.W20ScalarT240.ActualPrefixForward"
    require(manifest["selected_forward_official_modules"] == [module] and
            len(manifest["forward_official_originals"]) == 1 and
            manifest["forward_official_originals"][0] == current[module] and
            current[module]["qualification"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
            prior.get(module) == HISTORICAL_FORWARD_ROW and
            current[module]["source"] == HISTORICAL_FORWARD_ROW["source"] and
            current[module]["object"] == HISTORICAL_FORWARD_ROW["object"],
            "separate official Forward overlay has exactly the historical source and raw object")
    projected = dict(manifest)
    projected["original_objects"] = [
        HISTORICAL_FORWARD_ROW if row["module"] == module else row
        for row in manifest["original_objects"] if row["module"] not in added
    ]
    require(len(projected["original_objects"]) == 5 and
            len(projected["original_objects"]) + len(projected["foundation_bundle"]["selected"]) == 55,
            "exact historical55 authentication view only")
    authenticated = authenticate_recent_originals(projected, api, metadata)
    authenticated["head13_current_import_view"] = {
        "schema": "p196-head13-native33-authentication-projection-v1",
        "status": "CURRENT57_BOUND_TO_EXACT_HISTORICAL55_AUTHENTICATION_VIEW",
        "current_original_count": 57, "historical_view_count": 55,
        "added_legacy_modules": list(added),
        "added_legacy_rows": extra_rows,
        "historical_forward_row": HISTORICAL_FORWARD_ROW,
        "current_official_forward_row": current[module],
        "current_manifest_unchanged": True,
        "projection_for_authentication_only": True,
        "projected_rows_installed": False,
        "official_forward_authentication": "REQUIRED_SEPARATELY_BEFORE_ANY_RESTORATION",
        "raw_verification_completed": False,
        "canonical_acceptance": False, "ledger_adoption": False
    }
    return authenticated

def authenticate_forward_official_originals(manifest, gate, output):
    require(manifest["forward_official_originals_api"] == FORWARD_OFFICIAL_API_PIN and
            manifest["forward_official_metadata_bindings"] == FORWARD_OFFICIAL_METADATA_BINDINGS and
            manifest["selected_forward_official_modules"] == list(SELECTED_FORWARD_OFFICIAL_MODULES),
            "exact recent original metadata contract")
    raw = (gate / "FORWARD_OFFICIAL_ORIGINALS_API.json").read_bytes()
    verify_bytes(raw, FORWARD_OFFICIAL_API_PIN, "recent originals API")
    api = strict_json(raw)
    require(api["schema"] == "p196-head25-thirteen-cover-forward-official-api-v1" and
            api["status"] == "EXACT_ONE_PUBLISHED_OFFICIAL_FORWARD_ORIGINAL_RAW_VERIFICATION_PENDING" and
            api["counts"] == {
                "batches": 1,
                "historical_subjects": 1,
                "selected_subjects": 1,
                "metadata_files": 5,
                "historical_axiom_reports": 3,
                "selected_axiom_reports": 3
            } and
            api["raw_verification_completed"] is False and api["new_source_compiles"] == 0 and
            api["old_proof_replays"] == 0 and api["original_payload_actions"] == 0 and
            api["canonical_acceptance"] is False and api["ledger_adoption"] is False,
            "exact recent API schema counts and pending raw boundary")
    require(api["selected_modules"] == list(SELECTED_FORWARD_OFFICIAL_MODULES) and
            api["metadata_bindings"] == FORWARD_OFFICIAL_METADATA_BINDINGS and
            set(api["batches"]) == set(FORWARD_OFFICIAL_BATCH_CONTRACT),
            "exact recent batch selection and staged files")
    require(api["batch_contracts"] == FORWARD_OFFICIAL_BATCH_CONTRACT and
            manifest["forward_official_originals"] == api["original_objects"] and
            manifest["prior_forward_official_verifications"] == api["batches"] and
            manifest["forward_provenance_binding"] == api["provenance_binding"] == FORWARD_PROVENANCE_BINDING and
            manifest["forward_provenance_review"] == api["provenance_review"] == FORWARD_PROVENANCE_REVIEW and
            api["historical_original_row"] == HISTORICAL_FORWARD_ROW and
            api["historical_qualified_forward_original"] == manifest["qualified_forward_original"],
            "separate official Forward full metadata and historical descriptors")
    require(not set(SELECTED_FORWARD_OFFICIAL_MODULES).intersection(dict(SUBJECTS)),
            "successful originals excluded from compilation subjects")
    rows = {r["module"]: r for r in api["original_objects"]}
    originals = {r["module"]: r for r in manifest["original_objects"]}
    require(len(rows) == len(api["original_objects"]) == len(SELECTED_FORWARD_OFFICIAL_MODULES) and
            set(rows) == set(SELECTED_FORWARD_OFFICIAL_MODULES) and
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
    directory = output / "forward-official-original-metadata"
    directory.mkdir(parents=True)
    docs = {}
    for name, pin in FORWARD_OFFICIAL_METADATA_BINDINGS.items():
        require(Path(name).name == name and name.endswith(".json"), "bounded metadata filename")
        data = (gate / name).read_bytes()
        verify_bytes(data, pin, "recent original metadata " + name)
        docs[name] = strict_json(data)
        (directory / name).write_bytes(data)
    (directory / "FORWARD_OFFICIAL_ORIGINALS_API.json").write_bytes(raw)
    (directory / "FORWARD_PROVENANCE_BINDING.json").write_bytes(binding_raw)
    (directory / "FORWARD_PROVENANCE_REVIEW.json").write_bytes(review_raw)
    selected = {}
    for key, contract in FORWARD_OFFICIAL_BATCH_CONTRACT.items():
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
        require(locators[result_key] == FORWARD_OFFICIAL_METADATA_BINDINGS[batch["result_file"]] and
                locators[auth_key] == FORWARD_OFFICIAL_METADATA_BINDINGS[batch["authentication_file"]],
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
            require(auth["original_result"] == FORWARD_OFFICIAL_METADATA_BINDINGS[batch["result_file"]] and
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
            require(auth["result"] == FORWARD_OFFICIAL_METADATA_BINDINGS[batch["result_file"]] and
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
            require(auth["result"] == FORWARD_OFFICIAL_METADATA_BINDINGS[batch["result_file"]] and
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
    require(set(selected) == set(SELECTED_FORWARD_OFFICIAL_MODULES), "exact one selected official Forward original")
    receipt = {"schema": "p196-head25-thirteen-cover-forward-official-authentication-v1",
        "status": "EXACT_ONE_OFFICIAL_FORWARD_METADATA_ROW_AUTHENTICATED_RAW_VERIFICATION_PENDING",
        "api": FORWARD_OFFICIAL_API_PIN, "metadata_bindings": FORWARD_OFFICIAL_METADATA_BINDINGS,
        "objects": [selected[m] for m in SELECTED_FORWARD_OFFICIAL_MODULES],
        "historical_batch_subjects": 1, "selected_originals": 1,
        "new_compile_count": 0, "old_proof_replays": 0,
        "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
        "canonical_acceptance": False, "ledger_adoption": False}
    atomic_json(output / "FORWARD_OFFICIAL_ORIGINAL_AUTHENTICATION.json", receipt)
    return receipt


def main():
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "p196-head25-thirteen-cover-two-source-evidence"
    require(not output.exists(), "existing run output refused")
    output.mkdir(parents=True)
    work = Path(os.environ["RUNNER_TEMP"]) / "p196-head25-thirteen-cover-two-source-work"
    result = {"schema": "p196-head25-thirteen-cover-two-source-verification-result-v1", "status": "SETUP_STARTED",
        "official_subjects": 2,
        "planned_current_source_first_invocations": 1,
        "planned_observed_failure_repair_invocations": 1, "planned_qualification_gap_reverifications": 0,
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
        require(cfg["schema"] == "p196-head25-thirteen-cover-two-source-verification-inputs-v1", "configuration schema")
        require(cfg["source_checkpoint"] == "18c54ea16fbc3225082a6d5fcea9d7c3eef117eb",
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
        require(cfg["subject_history"] == SUBJECT_HISTORY_PIN, "subject-history configuration binding")
        history_raw = (gate / "SUBJECT_HISTORY.json").read_bytes()
        verify_bytes(history_raw, SUBJECT_HISTORY_PIN, "complete original subject histories")
        history = strict_json(history_raw)
        (output / "SUBJECT_HISTORY.json").write_bytes(history_raw)
        require(cfg["recent_originals_api"] == RECENT_API_PIN, "recent API configuration binding")
        recent_api_raw = (gate / "RECENT_ORIGINALS_API.json").read_bytes()
        verify_bytes(recent_api_raw, RECENT_API_PIN, "recent original API")
        recent_api = strict_json(recent_api_raw)
        (output / "RECENT_ORIGINALS_API.json").write_bytes(recent_api_raw)
        recent_metadata = {}
        for filename, expected in recent_api["metadata_bindings"].items():
            require(re.fullmatch(r"[A-Z][A-Z0-9_]*\.json", filename) is not None,
                    "staged recent-original JSON basename")
            metadata_raw = (gate / filename).read_bytes()
            verify_bytes(metadata_raw, expected, "recent original metadata " + filename)
            recent_metadata[filename] = strict_json(metadata_raw)
            (output / filename).write_bytes(metadata_raw)
        require(cfg["prior_head13_metadata_bindings"] == PRIOR_HEAD13_METADATA_PINS,
                "original Head13 history configuration binding")
        prior_head13 = {}
        for filename, expected in PRIOR_HEAD13_METADATA_PINS.items():
            require(re.fullmatch(r"[A-Z][A-Z0-9_]*\\.json", filename) is not None,
                    "staged prior Head13 JSON basename")
            metadata_raw = (gate / filename).read_bytes()
            verify_bytes(metadata_raw, expected, "prior Head13 original metadata " + filename)
            prior_head13[filename] = strict_json(metadata_raw)
            (output / filename).write_bytes(metadata_raw)
        result["subject_history_authentication"] = authenticate_subject_history(
            manifest, history, recent_metadata["RECENT_NATIVE33_RESULT.json"], prior_head13)
        atomic_json(output / "SUBJECT_HISTORY_AUTHENTICATION.json", result["subject_history_authentication"])
        result["authenticated_recent_originals"] = authenticate_head13_native33_originals(
            manifest, recent_api, recent_metadata)
        atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json",
                    result["authenticated_recent_originals"])
        require(cfg["forward_official_originals_api"] == FORWARD_OFFICIAL_API_PIN,
                "official Forward API configuration binding")
        result["authenticated_forward_official_originals"] = authenticate_forward_official_originals(manifest, gate, output)
        result["historical_forward_original_row"] = HISTORICAL_FORWARD_ROW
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
        original_rows = {row["module"]: row for row in manifest["original_objects"]}
        for original_module in manifest["original_order"]:
            if original_module not in original_rows:
                continue
            row = original_rows[original_module]
            require(time.monotonic()-restore_started <= 1800, "original restoration wall limit")
            data = git_blob(row["transport"]["pin"], token)
            if row["module"] == "P196.W20ScalarT240.ActualPrefixForward":
                verified_forward = result["authenticated_forward_official_originals"]["objects"][0]
                require(verified_forward["module"] == row["module"] and
                        verified_forward["source"] == row["source"] and
                        verified_forward["object"] == row["object"] and
                        verified_forward["transport"] == row["transport"],
                        "official Forward metadata precedes raw decode and installation")
            original = decode_object(row["transport"], data, row["module"], row["object"], row["source"])
            copy_original(original, old_library / module_file(row["module"], ".olean"), row["object"])
            if row["module"] in RECENT_SELECTED_MODULES:
                for recent in result["authenticated_recent_originals"]["objects"]:
                    if recent["module"] == row["module"]:
                        recent["raw_verification_completed"] = True
                atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json",
                            result["authenticated_recent_originals"])
            if row["module"] == "P196.W20ScalarT240.ActualPrefixForward":
                verified_forward["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"
                result["authenticated_forward_official_originals"]["raw_decode_and_identity_verification"] = "EXACT_BEFORE_INSTALL"
                result["authenticated_forward_official_originals"]["status"] = "OFFICIAL_FORWARD_ORIGINAL_RAW_IDENTITY_VERIFIED_BEFORE_INSTALL"
                atomic_json(output / "FORWARD_OFFICIAL_ORIGINAL_AUTHENTICATION.json", result["authenticated_forward_official_originals"])
            original_records.append({"module": row["module"], "source": row["source"],
                "object": row["object"], "transport": row["transport"]["pin"],
                "qualification": row["qualification"], "new_compile": False})
            atomic_json(output / "RESEARCH_RESTORATION.json",
                        {"status": "IN_PROGRESS", "restored": original_records})
        actual_files = {p.relative_to(old_library).as_posix() for p in old_library.rglob("*") if p.is_file()}
        require(actual_files == {module_file(m, ".olean").as_posix() for m in restored_modules},
                "exact57 restored import files")
        for path in old_library.rglob("*"):
            if path.is_dir():
                path.chmod(0o555)
        old_library.chmod(0o555)
        atomic_json(output / "RESEARCH_RESTORATION.json",
                    {"status": "EXACT_7_ORIGINALS_RESTORED", "restored": original_records,
                     "source_compiles": 0, "proof_replays": 0, "canonical_acceptance": False})
        result["restored_original_count"] = 57
        result["restored_prior_official_success_count"] = 0
        require(result["authenticated_forward_official_originals"]["objects"][0]["raw_decode_and_identity_verification"] ==
                result["authenticated_forward_official_originals"]["raw_decode_and_identity_verification"] == "EXACT_BEFORE_INSTALL",
                "selected official Forward raw identity mandatory before any subject invocation")
        result["restored_forward_official_count"] = 1
        require(all(r["raw_verification_completed"] for r in
                    result["authenticated_recent_originals"]["objects"]), "both selected Native33 raw original identities verified")
        result["authenticated_recent_originals"]["raw_verification_completed"] = True
        native33_reuse = result["authenticated_recent_originals"]["native33_originals"]
        native33_reuse["raw_verification_completed"] = True
        native33_reuse["raw_installations"] = len(NATIVE33_SELECTED_MODULES)
        native33_reuse["status"] = "SELECTED_ORIGINALS_RAW_IDENTITIES_VERIFIED_AND_INSTALLED"
        atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json", result["authenticated_recent_originals"])
        import_library = work / "import-lib"
        result["shared_import_root"] = prepare_shared_import_root(
            old_library, new_library, import_library, restored_modules, set(dict(SUBJECTS)))
        atomic_json(output / "IMPORT_ROOT.json", result["shared_import_root"])
        lean, toolchain = download_toolchain(cfg["toolchain"], work, output, token)
        result["toolchain"] = toolchain
        result["status"] = "VERIFYING_TWO_HEAD25_THIRTEEN_COVER_SOURCES"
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
                       verification_kind=SUBJECT_VERIFICATION_KIND[module],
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
        result["status"] = "HEAD25_THIRTEEN_COVER_TWO_OFFICIAL_VERIFICATION_PASS" if len(passed) == 2 else "SUBJECT_FAILURES_PRESERVED"
        result["successful_subjects"] = sorted(passed)
        result["verified_original_cohort"] = sorted(passed | set(SELECTED_OFFICIAL_MODULES))
        result["native_invocations"] = sum("execution" in row for row in result["subjects"])
        exit_code = 0 if len(passed) == 2 else 1
    except BaseException as error:
        result["status"] = "STOPPED_WITH_PRESERVED_EVIDENCE"
        result["error"] = {"type": type(error).__name__, "message": str(error)}
        (output / "CONTROLLER_TRACEBACK.txt").write_text(traceback.format_exc())
    finally:
        for pid in tuple(ACTIVE):
            kill_group(pid)
        result["controller_elapsed_seconds"] = time.monotonic()-START
        result["completed_process_records"] = sum("execution" in r for r in result["subjects"])
        result["native_invocations"] = result["completed_process_records"]
        result["started_without_final_process_record"] = [
            r["module"] for r in result["subjects"]
            if r["status"] == "OFFICIAL_INVOCATION_STARTED" and "execution" not in r]
        result["native_invocations_count_is_lower_bound"] = bool(result["started_without_final_process_record"])
        result["current_source_first_invocations"] = sum(
            "execution" in r and SUBJECT_VERIFICATION_KIND[r["module"]] == "CURRENT_SOURCE_FIRST_INVOCATION"
            for r in result["subjects"])
        result["observed_failure_repair_invocations"] = sum(
            "execution" in r and SUBJECT_VERIFICATION_KIND[r["module"]] ==
            "CURRENT_SOURCE_REPAIR_AFTER_OBSERVED_FAILURE" for r in result["subjects"])
        result["qualification_gap_reverifications"] = sum(
            "execution" in r and SUBJECT_VERIFICATION_KIND[r["module"]] == "QUALIFICATION_GAP_REVERIFICATION"
            for r in result["subjects"])
        result["accepted_original_recompiles"] = 0
        result["native195_raw_objects_adopted"] = 0
        result["github_metadata_or_retained_blob_requests"] = len(HTTP_CALLS)
        result["original_actions_artifact_downloads"] = 0
        result["permanent_intake_owner"] = "runtime_setup; one original outcome intake after this job"
        atomic_json(output / "HTTP_READS.json", HTTP_CALLS)
        atomic_json(output / "RESULT.json", result)
        encoded = base64.b64encode((output / "RESULT.json").read_bytes()).decode()
        require(len(encoded) <= 2 * 1024 * 1024, "result envelope limit")
        print("P196_HEAD25_THIRTEEN_COVER_TWO_SOURCE_RESULT_BASE64=" + encoded, flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
