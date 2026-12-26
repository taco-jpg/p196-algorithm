#!/usr/bin/env python3
"""Read-only admission of four original actual1359 dependency sets.

The caller supplies the exact d42e historical authority, imported without its
main, and the pinned canonical source parser.  Its regular_bytes callback may
be the caller's checked shared reader; all historical function bodies stay
unchanged.  This module performs no download, installation, write, build,
replay, audit, workflow action, or ledger merge.

Authenticate the whole original artifact before selecting four sources,
28 products and two owners.  The archived 6517-byte ledger remains evidence;
the current 6535-byte central-one ledger remains the sole live baseline.
"""
import json
from pathlib import Path
import re

AUTHORITY_GIT_BLOB = "d42e22c4810cc75ebe89d204e182019a331dafa9"
NESTED_PREFIX = "original/generic1359/"
STATUS = "EXACT_ORIGINAL_ACTUAL1359_FOUR_ADDITIONS_VALIDATED_READ_ONLY"
ACTUAL1359_PRODUCER = json.loads(r'''{
  "tag": "actual1359",
  "packet": "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor",
  "runtime": "serotine90-actual-thirteen-five-nine-second-predecessor",
  "project": "Actual196ZeroGapActualThirteenFiveNineSecondPredecessor",
  "workflow": ".github/workflows/research-serotine90-actual-thirteen-five-nine-second-predecessor.yml",
  "report": "serotine90-actual-thirteen-five-nine-second-predecessor-verification.json",
  "acceptance": "serotine90-actual-thirteen-five-nine-second-predecessor-acceptance.json",
  "intake": "serotine90-actual-thirteen-five-nine-second-predecessor-intake.json",
  "log": "serotine90-actual-thirteen-five-nine-second-predecessor-verification.log",
  "modules": [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor"
  ],
  "blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": "a8b0b7ab495eb75024851c047ff50c5e04096d9b",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor": "17350a7b5677ad98117870f5e6d0c03c1a6f86b8"
  },
  "imports": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine",
      "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
    ]
  },
  "endpoints": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourteen_impossible",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_pair_thirteen_five_nine_fourteen_impossible"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_growth_fourth_nine",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_fourth_four_forces_nongrowth"
    ]
  },
  "source_checkpoints": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor/ZeroGapActualThirteenFiveNineFourthNine.lean.txt",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor": "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor/ZeroGapActualNineNineTenNineSecondPredecessor.lean.txt"
  },
  "audits": [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourteen_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_pair_thirteen_five_nine_fourteen_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_growth_fourth_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_fourth_four_forces_nongrowth"
  ],
  "keys": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor": "42452132410d3764c433ac82027d51ea9dc63d4ec8f9101b2322b70e6c5e2a44",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": "86c9b0116f745409bdcbcd8fe1edce8319556366097f620dadb0963fb989f779"
  },
  "fixed_files": {
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor/restore_inputs.py": "d42e22c4810cc75ebe89d204e182019a331dafa9",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor/candidate-inputs.json": "92dc84484689fc1ab1ba877636d3cf6c1ab6bd6a",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor/preflight.py": "04665c240632fc1aa6c60aa2f358fe516f0e7d9e",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor/check_result.py": "93aaddf639b8600e0ddc1d1abc6c4f059d60650d",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor/collect_evidence.py": "d855eb54fc1197a4f3bff70e565ea52e8508fd12",
    ".github/workflows/research-serotine90-actual-thirteen-five-nine-second-predecessor.yml": "6ad03dd558d8f3e4c9b8e08ea18489f357262498",
    "lean/registry.d/Actual196ZeroGapActualThirteenFiveNineSecondPredecessor.json": "c86840143782409514355b7cf53032dcabdbcae3",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor/workflow.yml": "6ad03dd558d8f3e4c9b8e08ea18489f357262498",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor/registry.json": "c86840143782409514355b7cf53032dcabdbcae3"
  },
  "metadata": {
    "tag": "actual1359",
    "id": 17874134064,
    "run_id": 51854054499,
    "job_id": 160313401231,
    "run_attempt": 1,
    "name": "serotine90-actual-thirteen-five-nine-second-predecessor-evidence-51854054499-1",
    "source_commit": "e145708a2a1b10cdf333fc3b2e3270db7e591715",
    "source_tree": "30b4763fcb6e45078e0b801fec51cec66886b738",
    "base_commit": "169f2ef606d54ad7fb947f58027ee0b35216530d",
    "zip_bytes": 153669103,
    "sha256": "07de26e266b5f1ccc4f78ccf40461c7e1dd89e780aa3f0b9c185a669286f0474",
    "binding_count": 1976
  },
  "raw_receipt_pins": {
    "artifact-bindings.json": {
      "bytes": 642529,
      "computed_git_blob": "31ac51fc08cf6c1dcf887e8ddd06bb510f3281e2",
      "sha256": "bc7686785460148a1bc6298858e63e7cc784842988111daca03f873852029279"
    },
    "lean/.lake/kernel-replay-ok.json": {
      "bytes": 6517,
      "computed_git_blob": "e0881f53bf523467f086430dc33d2cda1bcdeb2c",
      "sha256": "39c0933287e19da1c43fb81fcbda54df289176a5d02c23f7da2fcf34d36325a2"
    },
    "serotine90-actual-thirteen-five-nine-second-predecessor-acceptance.json": {
      "bytes": 56796,
      "computed_git_blob": "310069fbf8889d4dc2af207c01e700407fe5a5b2",
      "sha256": "ba76fe616f0c584696015a450cef86c44e53f2227970c4f0f13f0847b7b34491"
    },
    "serotine90-actual-thirteen-five-nine-second-predecessor-verification.json": {
      "bytes": 821328,
      "computed_git_blob": "78fe2fc216f20caae81f20adbfb41ac2efc7c412",
      "sha256": "18bb17738a3ae58a75e8ded418fc804681b63943b7dd297cfc74576e333bbc69"
    }
  }
}''')

ADDITIONAL_MODULES = json.loads(r'''[
  "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry"
]''')

ADDITIONAL_SOURCE_BLOBS = json.loads(r'''{
  "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": "a8b0b7ab495eb75024851c047ff50c5e04096d9b",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "e3fd6af7782f8d08e893c8baabae094f7125c145",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "e3767e4ac909f3349e57639ff1814b01d332cc60",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "dc0e5ed4897658d69508170c8a2de5d780e1306e"
}''')

ADDITIONAL_KEYS = json.loads(r'''{
  "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": "86c9b0116f745409bdcbcd8fe1edce8319556366097f620dadb0963fb989f779",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "989c2e4fa98c9bc0ccdb925476966cd78028afcab7f1499686cc10de2af788db",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "34dc2e7477103941ecbfbf227610f180fb4e4d8145556ebb454d1a410f2f27c3",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "47eaeb078920267e846ff80ff61357d41b7a800834c3c5f0b039ccc5f3678ad1"
}''')

ADDITIONAL_IMPORTS = json.loads(r'''{
  "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": [
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry"
  ],
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": [
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor"
  ],
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": [
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor"
  ],
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": [
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry"
  ]
}''')

ADDITIONAL_AUTHORITY_PATHS = json.loads(r'''{
  "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": "serotine90-actual-thirteen-five-nine-second-predecessor-verification.json",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "original/generic1359/serotine90-thirteen-five-nine-ancestry-verification.json",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "original/generic1359/serotine90-thirteen-five-nine-ancestry-verification.json",
  "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "original/generic1359/serotine90-thirteen-five-nine-ancestry-verification.json"
}''')

ADDITIONAL_PRODUCT_RECORDS = json.loads(r'''{
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.olean": {
    "bytes": 505736,
    "sha256": "e854dc444a97dae00fe1904a1e11f143508ff45a7de46eb17e833a81a43c8684"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.olean.hash": {
    "bytes": 20,
    "sha256": "16cea65a92e0e13c7cfe625a714c60b396e50c82ff34b70409204730bbb074e6"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.ilean": {
    "bytes": 49562,
    "sha256": "51e7b985f05aefe1dc74b18d56fc0d97067ea68bfcdd3cef2f13b29ad5c7b75b"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.ilean.hash": {
    "bytes": 19,
    "sha256": "7c7cfe0a5ee0c70926e3c26308a8febb2167a68ee08837754f9239fbe18e8e51"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.trace": {
    "bytes": 1566,
    "sha256": "b459949605651da65c47109d81991365bd5a453020a3a9064c0359d6396014b6"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.c": {
    "bytes": 1436,
    "sha256": "3cb1b12d8eeaacf422c712c4756aa258deca8c01f968e6788c78f7fedca2a2b9"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.c.hash": {
    "bytes": 20,
    "sha256": "d03d540abefcb4165d54817bc3b4608be0dc08b2d3dcfb699b1aa23d7fa14953"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.olean": {
    "bytes": 1217496,
    "sha256": "c3c7723c85ffd3dc607c776dfe2e9485f6fa7416b78bb0cf1fa9111742dd0b7f"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.olean.hash": {
    "bytes": 20,
    "sha256": "84e149626d38a748cda9a347b938368c5c452f1ecb2bc9a2a0860ce4f6edba4d"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.ilean": {
    "bytes": 36745,
    "sha256": "a113fe473a132d1c135a4fd39b46e7aa4091cc5a0639ab7bc1417ee14d5328bc"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.ilean.hash": {
    "bytes": 19,
    "sha256": "968f266b4441c34c000ae2a24e4670529e63c55746c5c71897186e5e8b4facd9"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.trace": {
    "bytes": 1208,
    "sha256": "c020a61e557d70aa828f963eb90fa169a8b789ac9029720b3393cc4d71282889"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.c": {
    "bytes": 1427,
    "sha256": "b14a6c4e8d7e0ab2a48497babe22f5eaa14e1f13b7ce40f780edab490b93dce7"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.c.hash": {
    "bytes": 20,
    "sha256": "7048ac07c2c84a62cf9914aa13882bd310bef538907f2143b2f472de5687da2e"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.olean": {
    "bytes": 2766144,
    "sha256": "3a4780f693636310719289a710dd63f9b9851085aa14698a07fe3a5fae6dc468"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.olean.hash": {
    "bytes": 19,
    "sha256": "349d8ea8e6449abb2e388dee88c90be57ffb0cacbfbf365fd206949aedcc0d96"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.ilean": {
    "bytes": 134048,
    "sha256": "4c9c0c6fd6a7e3836d105312073c1b43b7d71d5a06d63a32f663de5e24a3bb71"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.ilean.hash": {
    "bytes": 19,
    "sha256": "ccd3b03af0dbf57a10968b6585eb0c759c2a9a6c95b8b18972182236e5be9850"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.trace": {
    "bytes": 1878,
    "sha256": "b673065f25acd8f72aa5ce2134a0750f2c43d2ad9aa36e242118806dc236462d"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.c": {
    "bytes": 9730,
    "sha256": "a1e971fd1fd89e48d28912874dd49242631f2fb4f81595fe981c6489633cca97"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.c.hash": {
    "bytes": 19,
    "sha256": "8f7bb5bbb96f9692c90182e143c6a8759a413363a9b50156c533e2c446e6aab3"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.olean": {
    "bytes": 80360,
    "sha256": "51a4b2a81efa0b9cc9a147a527513a6d40d7e27079c8b786179eb5bc4b101bc6"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.olean.hash": {
    "bytes": 19,
    "sha256": "8120f3083c490471f1faf0a2e0f5f815b257c075ce4a83046b650ab09a9b99a4"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.ilean": {
    "bytes": 6095,
    "sha256": "d8a0eb8e35d48b3f65d96f65d19be26d1222ca3ed1c5598d1d8d19ff368b3002"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.ilean.hash": {
    "bytes": 19,
    "sha256": "727166c4e02abbdb9213e3a362695f994d1de465773996d209f749e7f5b8878b"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.trace": {
    "bytes": 903,
    "sha256": "be3c95f58cab2903f6dd802946a3a8df3283b6ee1cdcc90c2a2e73b955e175e3"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.c": {
    "bytes": 1821,
    "sha256": "a3a637d36a4be0d53f37fffd517a748d78057e360eac6abe6d29f5f2d830791b"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.c.hash": {
    "bytes": 19,
    "sha256": "c5f217988888d1a70379a9c79adadc77e4a034e8f269632d7bbb65798af015ce"
  }
}''')

ADDITIONAL_OWNER_PINS = json.loads(r'''{
  "lean/registry.d/Actual196ZeroGapThirteenFiveNineAncestry.json": "64d08169d07be435975b41aa37c5a354d09c5d9e",
  "lean/registry.d/Actual196ZeroGapActualThirteenFiveNineSecondPredecessor.json": "c86840143782409514355b7cf53032dcabdbcae3"
}''')

ORIGINAL_FRESH_PRODUCT_RECORDS = json.loads(r'''{
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineNineTenNineSecondPredecessor.c": {
    "bytes": 1847,
    "sha256": "08a7e4c6741e4486db21414186ae96f9112f5d3bd7cf24dce3626daffd1f8d48"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineNineTenNineSecondPredecessor.c.hash": {
    "bytes": 20,
    "sha256": "b652a4ffb3846f4c5a34e69e321c60f0a9d625a0aa6e465893ced9c61aa545e4"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.c": {
    "bytes": 1436,
    "sha256": "3cb1b12d8eeaacf422c712c4756aa258deca8c01f968e6788c78f7fedca2a2b9"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.c.hash": {
    "bytes": 20,
    "sha256": "d03d540abefcb4165d54817bc3b4608be0dc08b2d3dcfb699b1aa23d7fa14953"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineNineTenNineSecondPredecessor.ilean": {
    "bytes": 13988,
    "sha256": "eb3c1c7e69560e4b7c288717c1b8e769af26c935f816eee383b7c809557019d2"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineNineTenNineSecondPredecessor.ilean.hash": {
    "bytes": 20,
    "sha256": "ce5721496a7b61316000c6f892cb7f99b887146207f08db6b72a7de7f27858ed"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineNineTenNineSecondPredecessor.olean": {
    "bytes": 142960,
    "sha256": "01f66b0535b974f6e919bcf3c94e09b63c41014831b7165c2093517d89b1ef3b"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineNineTenNineSecondPredecessor.olean.hash": {
    "bytes": 20,
    "sha256": "f5d3c1b67b178050c1a70644b43705ac16d982f5049560a9719294bd4c42ab31"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineNineTenNineSecondPredecessor.trace": {
    "bytes": 1295,
    "sha256": "818ae4727a71581e960d1f2dd9cca57aca322a5a9657a1bd6ba62f299a4b3a44"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.ilean": {
    "bytes": 49562,
    "sha256": "51e7b985f05aefe1dc74b18d56fc0d97067ea68bfcdd3cef2f13b29ad5c7b75b"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.ilean.hash": {
    "bytes": 19,
    "sha256": "7c7cfe0a5ee0c70926e3c26308a8febb2167a68ee08837754f9239fbe18e8e51"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.olean": {
    "bytes": 505736,
    "sha256": "e854dc444a97dae00fe1904a1e11f143508ff45a7de46eb17e833a81a43c8684"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.olean.hash": {
    "bytes": 20,
    "sha256": "16cea65a92e0e13c7cfe625a714c60b396e50c82ff34b70409204730bbb074e6"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.trace": {
    "bytes": 1566,
    "sha256": "b459949605651da65c47109d81991365bd5a453020a3a9064c0359d6396014b6"
  }
}''')

CURRENT_LIVE_LEDGER_PIN = json.loads(r'''{
  "bytes": 6535,
  "computed_git_blob": "4e6549d572829c80184a6505df0ac37a6a87938a",
  "sha256": "42fb48f8d6a7d313b31b86114e5502da47d7e8d0798556293b7af4edace7a972"
}''')

OLDER_HISTORY_FIELDS = json.loads(r'''[
  "original_nine15_control_producer",
  "original_zero_control_producer",
  "original_exit_producer",
  "original_sixth_producer",
  "original_continuation_producer",
  "original_profiles_producer",
  "original_ng_history_producer",
  "original_control_producer",
  "original_growth_producer",
  "original_neighbour_producer",
  "original_early_acceptance_authorities",
  "original_foundation_authority"
]''')

def require_actual1359_authority(authority, parser=None):
    t = authority
    authority_path = Path(t.__file__)
    t.require(not authority_path.is_symlink() and authority_path.is_file(),
              "The exact original actual1359 authority file is required")
    t.require(t.git_blob(authority_path.read_bytes()) == AUTHORITY_GIT_BLOB,
              "The original d42e authority source changed")
    t.require_generic1359_producer_pins()
    t.require_actual1359_target_pins()
    spec = ACTUAL1359_PRODUCER
    t.require(t.ACTUAL1359_PACKET == spec["packet"]
              and t.ACTUAL1359_PROJECT == spec["project"]
              and t.ACTUAL1359_WORKFLOW == spec["workflow"]
              and t.ACTUAL1359_MODULES == spec["modules"]
              and t.ACTUAL1359_BLOBS == spec["blobs"]
              and t.ACTUAL1359_IMPORTS == spec["imports"]
              and t.ACTUAL1359_ENDPOINTS == spec["endpoints"]
              and t.ACTUAL1359_AUDITS == spec["audits"],
              "The historical actual1359 target scope changed")
    t.require(len(ADDITIONAL_MODULES) == len(set(ADDITIONAL_MODULES)) == 4
              and set(ADDITIONAL_MODULES) == set(ADDITIONAL_SOURCE_BLOBS)
                  == set(ADDITIONAL_KEYS) == set(ADDITIONAL_IMPORTS)
                  == set(ADDITIONAL_AUTHORITY_PATHS)
              and len(ADDITIONAL_PRODUCT_RECORDS) == 28
              and len(ADDITIONAL_OWNER_PINS) == 2,
              "Exactly four original additions and two owners are required")
    for module in ADDITIONAL_MODULES:
        if module in spec["modules"]:
            t.require(module == spec["modules"][0]
                      and ADDITIONAL_SOURCE_BLOBS[module] == spec["blobs"][module]
                      and ADDITIONAL_KEYS[module] == spec["keys"][module]
                      and ADDITIONAL_IMPORTS[module] == spec["imports"][module]
                      and ADDITIONAL_AUTHORITY_PATHS[module] == spec["report"],
                      "Current original report selection changed: " + module)
        else:
            parent = t.GENERIC1359_PRODUCER
            t.require(module in parent["modules"]
                      and ADDITIONAL_SOURCE_BLOBS[module] == parent["blobs"][module]
                      and ADDITIONAL_KEYS[module] == parent["keys"][module]
                      and ADDITIONAL_IMPORTS[module] == parent["imports"][module]
                      and ADDITIONAL_AUTHORITY_PATHS[module]
                          == NESTED_PREFIX + parent["report"],
                      "Nested original report selection changed: " + module)
    if parser is not None:
        parser_path = Path(parser.__file__)
        t.require(not parser_path.is_symlink() and parser_path.is_file()
                  and t.sha(parser_path.read_bytes())
                      == t.CONTROL_PINS["tools/lean_source.py"],
                  "The exact canonical source parser is required")


def actual1359_producer_metadata():
    spec = ACTUAL1359_PRODUCER
    value = dict(spec["metadata"])
    value["source_git_blobs"] = dict(spec["blobs"])
    value["accepted_replay_keys"] = dict(spec["keys"])
    value["expected_fresh_modules"] = 2
    value["expected_fresh_replays"] = 2
    value["expected_audited_endpoints"] = 5
    value["raw_receipt_pins"] = dict(spec["raw_receipt_pins"])
    return value


def actual1359_producer_receipt():
    value = actual1359_producer_metadata()
    value["validated_fresh_modules"] = list(ACTUAL1359_PRODUCER["modules"])
    value["validated_fresh_keys"] = dict(ACTUAL1359_PRODUCER["keys"])
    value["validated_audited_endpoints"] = list(ACTUAL1359_PRODUCER["audits"])
    value["selected_original_modules"] = list(ADDITIONAL_MODULES)
    value["selected_original_keys"] = dict(ADDITIONAL_KEYS)
    value["official_acceptance"] = True
    return value


def check_actual1359_raw(data, pin, label, authority):
    authority.check_record(data, pin, label)
    authority.require(authority.git_blob(data) == pin["computed_git_blob"],
                      "Original raw Git identity differs: " + label)


def read_actual1359_producer_packet(directory, authority):
    t = authority
    require_actual1359_authority(t)
    directory = Path(directory)
    t.require(not directory.is_symlink() and directory.is_dir(),
              "Extracted original actual1359 directory required")
    spec = ACTUAL1359_PRODUCER
    metadata = spec["metadata"]
    raw_binding = t.regular_bytes(directory, "artifact-bindings.json")
    check_actual1359_raw(raw_binding, spec["raw_receipt_pins"]["artifact-bindings.json"],
                        "Original actual1359 binding", t)
    binding = t.parse_json(raw_binding, "Original actual1359 binding")
    t.require(binding["source_commit"] == metadata["source_commit"]
              and str(binding["run_id"]) == str(metadata["run_id"])
              and str(binding["run_attempt"]) == str(metadata["run_attempt"])
              and binding["missing"] == []
              and binding.get("custody_errors", []) == []
              and isinstance(binding["files"], dict)
              and len(binding["files"]) == metadata["binding_count"] == 1976,
              "Wrong or incomplete original actual1359 artifact")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        t.require(name != "artifact-bindings.json", "Self-referential original binding")
        data = t.regular_bytes(directory, name)
        t.check_record(data, identity, "Bound original actual1359 member: " + name)
        payload[name] = data
    for name, pin in spec["raw_receipt_pins"].items():
        check_actual1359_raw(payload[name], pin, "Original actual1359 raw receipt: " + name, t)
    for name, blob in spec["fixed_files"].items():
        t.require(t.git_blob(payload[name]) == blob,
                  "Original actual1359 fixed source differs: " + name)
    nested = t.read_generic1359_producer_packet(t.safe_path(directory, NESTED_PREFIX))
    for name, data in nested["payload"].items():
        t.require(NESTED_PREFIX + name in payload
                  and payload[NESTED_PREFIX + name] == data,
                  "Original actual1359 archive lost nested authority: " + name)
    return {"payload": payload, "binding": binding, "nested": nested}


def validate_actual1359_manifest(manifest, payload, authority):
    t = authority
    spec = ACTUAL1359_PRODUCER
    t.require(manifest["base_commit"] == spec["metadata"]["base_commit"]
              and manifest["restorer_source_git_blob"] == AUTHORITY_GIT_BLOB
              and manifest["registry_key"] == spec["project"]
              and manifest["registry_path"] == "lean/registry.d/" + spec["project"] + ".json"
              and manifest["workflow_path"] == spec["workflow"]
              and manifest["endpoints"] == spec["audits"]
              and manifest["expected_fresh_modules"]
                  == manifest["expected_fresh_replays"] == 2
              and manifest["expected_audited_endpoints"] == 5
              and manifest["expected_imported_project_modules"] == 7
              and manifest["expected_restored_project_modules"] == 18
              and manifest["accepted_dependencies"] == t.ACTUAL1359_ACCEPTED_KEYS
              and manifest["imported_dependencies"] == t.ACTUAL1359_IMPORTED_KEYS
              and manifest["dependency_donors"] == {
                  module: "generic1359" for module in t.ACTUAL1359_ACCEPTED_MODULES}
              and manifest["donors"] == [t.generic1359_producer_metadata()]
              and manifest["ownership_file_blobs"] == t.ACTUAL1359_OWNER_PINS
              and set(manifest["ownership_files"]) == set(t.ACTUAL1359_OWNER_PINS)
              and manifest["provenance_only_modules"] == t.ACTUAL1359_PROVENANCE_ONLY_MODULES
              and manifest["live_ledger_donor"] == "generic1359"
              and manifest["absent_accepted_ledger_keys"] == t.ACTUAL1359_ABSENT_IMPORTS,
              "Original actual1359 manifest authority or scope differs")
    t.require(manifest["targets"] == [{
        "module": module, "source_path": t.source_path(module),
        "source_git_blob": spec["blobs"][module],
        "source_checkpoint_path": spec["source_checkpoints"][module],
        "imports": spec["imports"][module], "endpoints": spec["endpoints"][module],
    } for module in spec["modules"]], "Original complete target metadata differs")
    for module in spec["modules"]:
        t.require_actual1359_audit_contract(manifest, module, payload[t.source_path(module)])
    registry = t.parse_json(payload[manifest["registry_path"]], "Original actual1359 registry")
    t.require(list(registry) == [spec["project"]], "Original registry owner differs")
    entry = registry[spec["project"]]
    t.require(entry["roots"] == entry["modules"] == spec["modules"]
              and entry["endpoints"] == spec["audits"]
              and entry["endpoint_modules"] == {
                  endpoint: module for module in spec["modules"]
                  for endpoint in spec["endpoints"][module]},
              "Original registry root or endpoint scope differs")
    for path in (spec["workflow"], spec["packet"] + "/workflow.yml",
                 manifest["registry_path"], spec["packet"] + "/registry.json"):
        t.require(t.git_blob(payload[path]) == spec["fixed_files"][path],
                  "Original independently pinned workflow or registry differs: " + path)


def validate_actual1359_report(report, authority):
    t = authority
    spec = ACTUAL1359_PRODUCER
    t.validate_report(report, spec["metadata"]["source_commit"])
    t.require(report["mode"] == "changed"
              and report["base"] == spec["metadata"]["base_commit"]
              and report["requested_build_modules"] == sorted(spec["modules"])
              and report["requested_audit_projects"] == [spec["project"]]
              and report["phases"]["build"]["selected_module_count"] == 2
              and report["phases"]["axioms"]["endpoint_entries_checked"] == 5,
              "Original actual1359 canonical scope differs")
    replay = report["phases"]["kernel_replay"]
    t.require(replay["module_count"] == replay["requested_replay_count"] == 2
              and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
              and replay["accepted_module_keys"] == spec["keys"],
              "Original actual1359 first SAME-object replay scope differs")
    audit = report["endpoint_audits"][spec["project"]]
    t.require(audit["requested"] == spec["audits"]
              and set(audit["observed_axioms"]) == set(spec["audits"]),
              "Original actual1359 full audit coverage differs")
    for axioms in audit["observed_axioms"].values():
        t.require(isinstance(axioms, list) and set(axioms) == t.AXIOMS,
                  "Original actual1359 standard-three-axiom identity differs")
    return audit


def validate_actual1359_intake(intake, acceptance, manifest, payload, nested, parent_result, authority):
    t = authority
    spec = ACTUAL1359_PRODUCER
    parent_payload = nested["payload"]
    parent_report, parent_acceptance, parent_intake, parent_ledger = parent_result
    expected_parent = t.generic1359_producer_receipt()
    t.require(intake["schema"] == "serotine90-actual-thirteen-five-nine-second-predecessor-intake-v1"
              and intake["status"] == t.ACTUAL1359_SUCCESS
              and intake["carrier_commit"] == spec["metadata"]["source_commit"]
              and intake["candidate_base_commit"] == spec["metadata"]["base_commit"]
              and intake["candidate_manifest"]
                  == t.record(payload[spec["packet"] + "/candidate-inputs.json"])
              and intake["target_modules"] == spec["modules"]
              and intake["requested_new_audits"] == spec["audits"]
              and intake["accepted_module_keys"] == t.ACTUAL1359_ACCEPTED_KEYS
              and intake["imported_module_keys"] == t.ACTUAL1359_IMPORTED_KEYS
              and intake["dependency_donors"] == {
                  module: "generic1359" for module in t.ACTUAL1359_ACCEPTED_MODULES}
              and intake["producer"] == acceptance["original_generic1359_producer"]
                  == expected_parent
              and intake["original_bc77_producer"] == acceptance["original_bc77_producer"]
                  == parent_intake["producer"]
              and intake["acceptance_authorities"] == t.ACTUAL1359_AUTHORITY_PATHS
              and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                  == manifest["provenance_only_modules"] == t.ACTUAL1359_PROVENANCE_ONLY_MODULES
              and intake["target_ledger_entry_absent"] is True,
              "Original actual1359 intake or historical producer identity differs")
    for field in OLDER_HISTORY_FIELDS:
        t.require(intake[field] == acceptance[field] == parent_intake[field],
                  "Original retained historical authority differs: " + field)
    expected_bindings = {
        tag: t.record(parent_payload[path])
        for tag, path in t.ACTUAL1359_ORIGINAL_BINDING_PATHS.items()}
    t.require(intake["original_bindings"] == expected_bindings
              and len(expected_bindings) == 12
              and set(intake["used_original_files"]) == set(parent_payload),
              "Original actual1359 binding or consumed-file coverage differs")
    for name, identity in intake["used_original_files"].items():
        t.check_record(parent_payload[name], identity, "Original consumed generic1359 file: " + name)
    for field in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                  "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        t.require(intake[field] == 0, "Original intake performed an unexpected action: " + field)
    products = {name for module in t.ACTUAL1359_ACCEPTED_MODULES for name in t.build_paths(module)}
    targets = {name for module in spec["modules"] for name in t.build_paths(module)}
    t.require(len(products) == 126
              and set(intake["installed_original_files"]) == products | {t.LEDGER}
              and len(intake["installed_original_files"]) == 127
              and intake["validated_install_plan"] == intake["installed_original_files"]
              and set(intake["installed_dependency_fingerprints"]) == products
              and set(intake["target_products_absent"]) == targets
              and len(intake["target_products_absent"]) == len(targets) == 14
              and intake["dependency_original_files"] == {
                  module: {name: t.actual1359_input_path(module, name)
                           for name in [t.source_path(module), *t.build_paths(module)]}
                  for module in t.ACTUAL1359_ACCEPTED_MODULES},
              "Original eighteen-module installation or custody coverage differs")
    for name in products:
        t.check_record(payload[name], intake["installed_original_files"][name],
                       "Original installed product byte identity: " + name)
        fingerprint = intake["installed_dependency_fingerprints"][name]
        t.check_record(payload[name], fingerprint, "Original fingerprint byte identity: " + name)
        t.require(fingerprint["size"] == len(payload[name])
                  and all(isinstance(fingerprint[field], int) and fingerprint[field] >= 0
                          for field in ("inode", "device", "mtime_ns", "ctime_ns")),
                  "Original fingerprint shape differs: " + name)
    t.check_record(parent_payload[t.LEDGER], intake["installed_original_files"][t.LEDGER],
                   "Original installed genuine generic1359 ledger")
    expected_live = {"donor": "generic1359", "path": t.LEDGER,
                     **t.record(parent_payload[t.LEDGER]), "entries_synthesized": 0}
    t.require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
              and intake["foundation_entry_present_in_original_ledger"] is False
              and acceptance["foundation_entry_present_in_original_ledger"] is False
              and t.FOUNDATION not in parent_ledger
              and intake["absent_accepted_ledger_keys"]
                  == acceptance["absent_accepted_ledger_keys"] == t.ACTUAL1359_ABSENT_IMPORTS,
              "Original partial-ledger preservation differs")
    for name, identity in intake["protected_checkout_files"].items():
        if name in payload:
            t.check_record(payload[name], identity, "Retained protected source bytes: " + name)
    for name in intake["protected_absent_agents_files"]:
        t.require(name not in payload, "Original archive contains a protected-absent instruction file")
    return expected_bindings


def validate_actual1359_sources(payload, report, parser, authority):
    t = authority
    spec = ACTUAL1359_PRODUCER
    parent_payload = {name[len(NESTED_PREFIX):]: data
                      for name, data in payload.items() if name.startswith(NESTED_PREFIX)}
    for name in [*t.CONTROLS, *t.ACTUAL1359_OWNER_PINS]:
        t.require(payload[name] == parent_payload[name],
                  "Original canonical or ownership input changed: " + name)
        if name in t.CONTROL_PINS:
            t.require(t.sha(payload[name]) == t.CONTROL_PINS[name],
                      "Canonical control hash differs: " + name)
    t.require(payload["lean/lean-toolchain"].decode().strip() == t.TOOLCHAIN,
              "Original toolchain differs")
    for name, blob in t.ACTUAL1359_OWNER_PINS.items():
        t.require(t.git_blob(payload[name]) == blob, "Original owner source differs: " + name)
    records = {}
    for module in t.ACTUAL1359_ACCEPTED_MODULES:
        source = payload[t.source_path(module)]
        stem = t.object_stem(module)
        key = t.replay_key(payload[stem + ".olean"], payload[stem + ".trace"])
        t.require(t.git_blob(source) == t.ACTUAL1359_ACCEPTED_SOURCE_BLOBS[module]
                  and parser.imports(source.decode()) == t.ACTUAL1359_ACCEPTED_IMPORTS[module]
                  and key == t.ACTUAL1359_ACCEPTED_KEYS[module],
                  "Original accepted source, imports or object key differs: " + module)
        for name in [t.source_path(module), *t.build_paths(module)]:
            t.require(payload[name] == parent_payload[t.actual1359_input_path(module, name)],
                      "Original selected source/product changed: " + name)
        if module in t.ACTUAL1359_IMPORTED_MODULES:
            t.require(report["source_modules_sha256"][module] == t.sha(source),
                      "Original imported source report differs: " + module)
        records[module] = {"source_sha256": t.sha(source), "accepted_key": key, "unchanged_file_count": 8}
    for module in spec["modules"]:
        data = payload[t.source_path(module)]
        t.require(t.git_blob(data) == spec["blobs"][module]
                  and parser.imports(data.decode()) == spec["imports"][module]
                  and report["source_modules_sha256"][module] == t.sha(data)
                  and payload[spec["source_checkpoints"][module]] == data,
                  "Original fresh source, imports or checkpoint differs: " + module)
        names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                           data.decode(), re.MULTILINE)
        t.require([name if name.startswith(module + ".") else module + "." + name
                   for name in names] == spec["endpoints"][module],
                  "Original source audit declarations differ: " + module)
        stem = t.object_stem(module)
        t.require(t.replay_key(payload[stem + ".olean"], payload[stem + ".trace"])
                  == spec["keys"][module], "Original fresh object/trace key differs: " + module)
    fresh_records = {name: t.record(payload[name])
                     for module in spec["modules"] for name in t.build_paths(module)}
    t.require(fresh_records == ORIGINAL_FRESH_PRODUCT_RECORDS,
              "Original emitted fourteen fresh-product identities differ")
    return records, fresh_records


def validate_actual1359_acceptance(acceptance, audit, imported_records, fresh_records, authority):
    t = authority
    spec = ACTUAL1359_PRODUCER
    t.require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
              and acceptance["source_commit"] == spec["metadata"]["source_commit"]
              and acceptance["fresh_modules"] == spec["modules"]
              and acceptance["fresh_replay_keys"] == spec["keys"]
              and acceptance["audited_endpoints"] == spec["audits"]
              and acceptance["observed_axioms"] == audit["observed_axioms"]
              and acceptance["explicit_argument_counts"] == t.ACTUAL1359_EXPLICIT_ARGUMENTS
              and acceptance["public_result_types"] == t.ACTUAL1359_RESULT_TYPES
              and acceptance["complete_source_public_types"] == t.ACTUAL1359_PUBLIC_TYPES
              and acceptance["imported_module_keys"] == t.ACTUAL1359_IMPORTED_KEYS
              and acceptance["original_dependency_product_count"] == 126
              and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
              and acceptance["unexpected_dependency_build_log_lines"] == []
              and acceptance["dependency_identities_unchanged"] == imported_records
              and acceptance["fresh_build_products"] == fresh_records,
              "Original complete actual1359 acceptance differs")


def select_actual1359_additions(payload, report, parent_report, ledger, authority):
    t = authority
    sources, products, keys = {}, {}, {}
    for module in ADDITIONAL_MODULES:
        source = payload[t.source_path(module)]
        stem = t.object_stem(module)
        key = t.replay_key(payload[stem + ".olean"], payload[stem + ".trace"])
        authority_report = report if module in ACTUAL1359_PRODUCER["modules"] else parent_report
        t.require(t.git_blob(source) == ADDITIONAL_SOURCE_BLOBS[module]
                  and key == ADDITIONAL_KEYS[module] == ledger[module]
                  and authority_report["phases"]["kernel_replay"]["accepted_module_keys"][module] == key,
                  "Selected original source/object/report authority differs: " + module)
        sources[t.source_path(module)] = source
        keys[module] = key
        for name in t.build_paths(module):
            t.check_record(payload[name], ADDITIONAL_PRODUCT_RECORDS[name],
                           "Selected emitted original product identity: " + name)
            products[name] = payload[name]
        if module not in ACTUAL1359_PRODUCER["modules"]:
            for name in [t.source_path(module), *t.build_paths(module)]:
                t.require(payload[name] == payload[NESTED_PREFIX + name],
                          "Selected nested generic1359 original differs: " + name)
    owners = {}
    for name, blob in ADDITIONAL_OWNER_PINS.items():
        t.require(t.git_blob(payload[name]) == blob, "Additional original owner differs: " + name)
        owners[name] = payload[name]
    t.require(len(sources) == 4 and len(products) == 28 and len(owners) == 2,
              "Selected original addition scope differs")
    return sources, products, owners, keys


def validate_actual1359_live_ledger(live_ledger_raw, authority):
    t = authority
    check_actual1359_raw(live_ledger_raw, CURRENT_LIVE_LEDGER_PIN,
                        "Unmodified current central-one live baseline", t)
    ledger = t.parse_json(live_ledger_raw, "Unmodified current central-one live baseline")
    observed = {}
    for module in ADDITIONAL_MODULES:
        present = module in ledger
        if present:
            t.require(ledger[module] == ADDITIONAL_KEYS[module],
                      "Existing selected live key differs: " + module)
        observed[module] = {"present": present,
                            "observed_key": ledger[module] if present else None,
                            "accepted_original_key": ADDITIONAL_KEYS[module]}
    return ledger, observed


def validate_actual1359_producer(bundle, parser, authority, live_ledger_raw):
    t = authority
    require_actual1359_authority(t, parser)
    payload, nested = bundle["payload"], bundle["nested"]
    spec = ACTUAL1359_PRODUCER
    # Reauthenticate the complete caller-supplied bundle, not just its selection.
    raw_binding = payload["artifact-bindings.json"]
    check_actual1359_raw(raw_binding, spec["raw_receipt_pins"]["artifact-bindings.json"],
                        "Original actual1359 binding", t)
    binding = t.parse_json(raw_binding, "Original actual1359 binding")
    t.require(bundle["binding"] == binding
              and binding["source_commit"] == spec["metadata"]["source_commit"]
              and str(binding["run_id"]) == str(spec["metadata"]["run_id"])
              and str(binding["run_attempt"]) == str(spec["metadata"]["run_attempt"])
              and binding["missing"] == [] and binding.get("custody_errors", []) == []
              and len(binding["files"]) == 1976
              and set(payload) == set(binding["files"]) | {"artifact-bindings.json"},
              "Original complete actual1359 bundle coverage differs")
    for name, identity in binding["files"].items():
        t.check_record(payload[name], identity, "Original complete bundle member: " + name)
    for name, pin in spec["raw_receipt_pins"].items():
        check_actual1359_raw(payload[name], pin, "Original raw receipt: " + name, t)
    for name, blob in spec["fixed_files"].items():
        t.require(t.git_blob(payload[name]) == blob, "Original fixed source differs: " + name)
    t.require(set(nested["payload"]) == {
                  name[len(NESTED_PREFIX):] for name in payload if name.startswith(NESTED_PREFIX)},
              "Original complete nested payload coverage differs")
    nested_binding = t.parse_json(nested["payload"]["artifact-bindings.json"],
                                  "Original nested generic1359 binding")
    t.require(nested["binding"] == nested_binding
              and set(nested["payload"])
                  == set(nested_binding["files"]) | {"artifact-bindings.json"},
              "Original nested binding coverage differs")
    t.check_record(nested["payload"]["artifact-bindings.json"],
                   t.GENERIC1359_PRODUCER["metadata"]["binding_pin"],
                   "Original nested generic1359 binding")
    for name, data in nested["payload"].items():
        t.require(NESTED_PREFIX + name in payload and payload[NESTED_PREFIX + name] == data,
                  "Original nested bundle differs: " + name)
        if name != "artifact-bindings.json":
            t.check_record(data, nested_binding["files"][name],
                           "Original nested bound member: " + name)
    parent_result = t.validate_generic1359_producer(nested, parser)
    parent_report, parent_acceptance, parent_intake, parent_ledger = parent_result
    manifest = t.parse_json(payload[spec["packet"] + "/candidate-inputs.json"], "Original actual1359 manifest")
    validate_actual1359_manifest(manifest, payload, t)
    report = t.parse_json(payload[spec["report"]], "Original actual1359 canonical report")
    audit = validate_actual1359_report(report, t)
    acceptance = t.parse_json(payload[spec["acceptance"]], "Original actual1359 acceptance")
    intake = t.parse_json(payload[spec["intake"]], "Original actual1359 intake")
    bindings = validate_actual1359_intake(intake, acceptance, manifest, payload, nested, parent_result, t)
    imported_records, fresh_records = validate_actual1359_sources(payload, report, parser, t)
    validate_actual1359_acceptance(acceptance, audit, imported_records, fresh_records, t)
    ledger = t.parse_json(payload[t.LEDGER], "Original actual1359 archived ledger")
    t.require(all(module not in parent_ledger for module in spec["modules"])
              and ledger == {**parent_ledger, **spec["keys"]}
              and t.FOUNDATION not in ledger,
              "Archived actual1359 ledger is not the genuine parent plus its two keys")
    log = payload[spec["log"]].decode("utf-8")
    unexpected = [line for line in log.splitlines()
                  if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module)
                                   + r"(?![A-Za-z0-9_.])", line)
                         for module in t.ACTUAL1359_ACCEPTED_MODULES)
                  and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
    t.require(unexpected == [], "Original log contains an accepted-input compilation")
    sources, products, owners, keys = select_actual1359_additions(payload, report, parent_report, ledger, t)
    live_ledger, observed = validate_actual1359_live_ledger(live_ledger_raw, t)
    for module, key in t.ACTUAL1359_ACCEPTED_KEYS.items():
        if module in live_ledger:
            t.require(live_ledger[module] == key, "Shared authentic live key differs: " + module)
    consumed = {name: t.record(data) for name, data in payload.items()}
    original_bindings = {"actual1359": t.record(raw_binding)}
    original_bindings.update(bindings)
    receipt = {
        "schema": "actual1359-four-original-additions-read-only-v1",
        "status": STATUS,
        "producer": actual1359_producer_receipt(),
        "selected_modules": list(ADDITIONAL_MODULES),
        "selected_source_git_blobs": dict(ADDITIONAL_SOURCE_BLOBS),
        "selected_imports": dict(ADDITIONAL_IMPORTS),
        "selected_module_keys": keys,
        "selected_source_records": {name: t.record(data) for name, data in sources.items()},
        "selected_product_records": {name: t.record(data) for name, data in products.items()},
        "selected_acceptance_authorities": dict(ADDITIONAL_AUTHORITY_PATHS),
        "additional_owner_pins": dict(ADDITIONAL_OWNER_PINS),
        "additional_owner_records": {name: t.record(data) for name, data in owners.items()},
        "used_original_files": consumed,
        "original_bindings": original_bindings,
        "original_generic1359_producer": intake["producer"],
        "original_bc77_producer": intake["original_bc77_producer"],
        "archived_ledger": {"path": t.LEDGER, **spec["raw_receipt_pins"][t.LEDGER],
                            "installed": False, "merged": False},
        "live_ledger_baseline": {"donor": "centralone", "path": t.LEDGER,
                                 **CURRENT_LIVE_LEDGER_PIN, "entries_synthesized": 0},
        "observed_live_ledger_membership": observed,
        "original_dependency_products_verified": 126,
        "original_stat_fingerprint_scope": "Authenticated original receipt and byte identities; archive filesystem inode and timestamps are not original runtime stats.",
        "download_integrity_scope": "Exact original binding and all bound bytes are checked; the recorded ZIP identity is provenance, not a claim that unavailable ZIP bytes were rehashed.",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
    }
    for field in OLDER_HISTORY_FIELDS:
        receipt[field] = intake[field]
    return {"receipt": receipt, "payload": payload, "binding": binding,
            "report": report, "acceptance": acceptance, "intake": intake,
            "archived_ledger": ledger, "nested": nested, "nested_result": parent_result,
            "selected_sources": sources, "selected_products": products, "owner_files": owners}
