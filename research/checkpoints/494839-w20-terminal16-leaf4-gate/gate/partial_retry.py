#!/usr/bin/env python3
"""Restore three authenticated, unreplayed objects from retained Git byte copies.

Source-bound metadata preserves the original191 foundation, three exact compile
costs, the completed TwoFive failure and the separate earlier HighTail timeout.
Only21 absent selected outputs are written. The50 accepted diagnostic copies are
excluded. This helper has no archive/native process, old payload reader,
object-key calculation or ledger writer.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import re
import runpy
import sys

ORIGINAL = "dd6143f482569ea0eed83119e507988553383d44"
RUN_ID = 51834259328
JOB_ID = 160249954398
REUSED = frozenset(["P196.W20ScalarT240.Terminal16HighTailCut","P196.W20ScalarT240.Terminal16LowTailRefinement","P196.W20ScalarT240.Terminal16To18LowProfiles"])
FAILED = "P196.W20ScalarT240.Terminal16TwoFiveCut"
OBJECT_KEYS = {
    "P196.W20ScalarT240.Terminal16HighTailCut": "ba97a70657041f01cb46292c677b020fb1935fc1589d3861e4453934e43942c7",
    "P196.W20ScalarT240.Terminal16LowTailRefinement": "43c1fb074ac1a3fec09a53a69ce7a3614e9e61fe5110713d595beda00d54bb9a",
    "P196.W20ScalarT240.Terminal16To18LowProfiles": "9dcb565a50c1c7cad343a3fc762c8c5641265158b2d804c69ab5a77f0731f16a"
}
COMPILE_SECONDS = {
    "P196.W20ScalarT240.Terminal16HighTailCut": 3.3937175419999903,
    "P196.W20ScalarT240.Terminal16LowTailRefinement": 4.477362075999963,
    "P196.W20ScalarT240.Terminal16To18LowProfiles": 62.65686593600003
}
FAILED_SECONDS = 2.2889518339999313
EARLIER_FAILURE = json.loads(r'''{
  "authentication": "cb35a46ddf6ca9ffab11cd82e877dde3797034ac",
  "compile_seconds": 1200.150590535,
  "completed_objects": 0,
  "evidence_commit": "f54b15cb2c349655aed60c5f406283db106f2466",
  "failed_source": {
    "bytes": 14104,
    "git_blob": "39bbf01c3e2d2581e49b4bdfd7509d2b4492b908",
    "sha256": "1fd888b787183ca06d6d92b53b1af400c5136346b88417d9bcb59dddf0d1b65f"
  },
  "job": 160198416942,
  "old_cost_applied_to_new_source": false,
  "original_partial_acquired": false,
  "prebuild": "4e8fa68b8755e8cddbd9b1de55fc6c1fd9860d8b",
  "resource": "a87dd37369d5b1e51e3dcae85803296bda365170",
  "run": 51818093897,
  "source_commit": "db951be25c4c38aeab6a19d9e3a9d8d675e3803b"
}''')
FOUNDATION_SHA256 = "09daaf0a55a4323a4781cff11d06c40d7b92886f1e23877f72db69eb42b2e659"
FOUNDATION_INPUT_SHA256 = "73c21fee947ffe23d2979ecaa7d960a5e63d65400c7bfbbffc1e01979976a81a"
RETENTION_ROOT = "research/checkpoints/494839-w20-terminal16-leaf4-gate/failure/51834259328/partial"
STAGING = "w20-partial-retry-original"
REPORT = "w20-partial-retry-intake.json"
LEDGER = ".lake/kernel-replay-ok.json"
INPUT_SCHEMA = "p196-terminal16-leaf4-three-unreplayed-inputs-v1"
MATERIALIZED_SCHEMA = "p196-terminal16-leaf4-three-git-bytes-materialized-v1"
COUNTS = dict(selected_modules=4, projects=4, endpoints=4,
              foundation_modules=191, reused_unreplayed_modules=3,
              preserved_modules=194, preserved_outputs=1358, prebuild_modules=1,
              expected_canonical_first_replays=4, expected_final_ledger_entries=6643)
RAW_NAMES = ["INPUTS.json","w20-prebuild-verification.json","w20-resource-monitor.json","w20-downstream-cache-binding.json","w20-foundation191-intake.json"]
RECORD_NAMES = ["AUTHENTICATION.json","NEW_OBJECTS.json","NEW_OBJECT_RESOURCES.json","NEW_OUTPUT_FILES.json","OBJECT_INVENTORY.json","OBJECT_RESOURCES.json","CURRENT_FAILED_SOURCE_HISTORY.json","INNER_PASS.json","EARLIER_SELECTED_SOURCE_FAILURE.json","FAILED_SOURCE_HISTORY.json"]
IMMUTABLE = json.loads(r'''{
  "raw/INPUTS.json": {
    "bytes": 513054,
    "git_blob": "ae9f237c852de561100aa1b6e4f604d0d69b819d",
    "sha256": "f619647735ff980a617db85cef1517fc76cd3289d04994b6db8eb8eadc2fd543"
  },
  "raw/w20-prebuild-verification.json": {
    "bytes": 671436,
    "git_blob": "70854a0d1f98ff0caf1c973dabe9b6ae1ead3ede",
    "sha256": "ee0dd5cafc43e54133c830683448ae7f606c0d79469b434520453c018400b8a4"
  },
  "raw/w20-resource-monitor.json": {
    "bytes": 705221,
    "git_blob": "1170d95b8a6024d1ce549f505473fa37f50f7ef3",
    "sha256": "1209dceb19026658caa1aa730fc4188f62bb4c9577ac1cf19998ce87e7d8680e"
  },
  "raw/w20-downstream-cache-binding.json": {
    "bytes": 1443884,
    "git_blob": "1773046c01a80330d6fbe78903ed289bc244746b",
    "sha256": "f0ce29e416dfa009ab9c6cd43d1bebec5e1ce98d23c036c6f63a8b831f4a6fba"
  },
  "raw/w20-foundation191-intake.json": {
    "bytes": 1462183,
    "git_blob": "ab106e28137ecbefe7be434bc7937e69b2af7478",
    "sha256": "df27a4c9433848fc52ce4d9f61f2a94499fea8f43bc1914ae568e87c80c5945f"
  },
  "records/AUTHENTICATION.json": {
    "bytes": 20450,
    "git_blob": "b38257b3939129627086c952727e1bf22b8e7200",
    "sha256": "bb89e996c356fe7defcdbcc3954b9b802cfab1a2fa5feec52ec513618b228250"
  },
  "records/NEW_OBJECTS.json": {
    "bytes": 3301,
    "git_blob": "dcce542f57c7339a1e89ca6b9416a7318fc61434",
    "sha256": "b7e2e9b64cc3f199e68c36a581f1ee9f63e18aaf6f8a94c17716d4b31bb10371"
  },
  "records/NEW_OBJECT_RESOURCES.json": {
    "bytes": 8600,
    "git_blob": "d66f3e1a306cda46056927d1ccbbae1f0c9bee3e",
    "sha256": "53bdf79e6ab2a7ed5ee302d986daf5c0566d06516df966fdc636c0efd87c8879"
  },
  "records/NEW_OUTPUT_FILES.json": {
    "bytes": 5197,
    "git_blob": "0c2207d140bc3b4bfa89355073a646f9c53bd97d",
    "sha256": "cc857686952402e91731d06a7ec5f0e208219975a84a03758794e70e53c04113"
  },
  "records/OBJECT_INVENTORY.json": {
    "bytes": 154902,
    "git_blob": "01db15f2d1c9f75f0d0eff88bb12deed4026fd83",
    "sha256": "ad4e685f0044fdb4cf5f2b055f2105fc2beb2b3a27dfaac5860382581ba85455"
  },
  "records/OBJECT_RESOURCES.json": {
    "bytes": 644409,
    "git_blob": "fdfb1a5fc497e7d95f34dd10696da841d2289a47",
    "sha256": "52b4cd174047c4148a0420cf46c65bf038af1415fcb67cf816f03dbac689772c"
  },
  "records/CURRENT_FAILED_SOURCE_HISTORY.json": {
    "bytes": 5452,
    "git_blob": "85087dcaae7bdf97f3c3e1ee40927fe9661806fd",
    "sha256": "4dd0b111d34ef54e5ce01221dc9d7c1436c6c9920d192b29db6128d67405c209"
  },
  "records/INNER_PASS.json": {
    "bytes": 257,
    "git_blob": "3fcefc96d37c88863d4ad1cd5efa64ef9ba40694",
    "sha256": "f2c6ab9e7c2957e518537c051edc16f3042ab49dfd03a1b0d062f0c4678c989e"
  },
  "records/EARLIER_SELECTED_SOURCE_FAILURE.json": {
    "bytes": 687,
    "git_blob": "8ee4a5c8d7b9b55032eb52a94070087f027bc3cf",
    "sha256": "00094b4a7c18db690976979a6f390aae7d175458bd583f66de0af979b60cf5cd"
  },
  "records/FAILED_SOURCE_HISTORY.json": {
    "bytes": 7332,
    "git_blob": "f933bca8f4f70f56f891c2c680cadf62ae5696c4",
    "sha256": "a573284a95a613683359a4eeaf33a9a1b5ca7863361ca45c237189a7bb6573bc"
  },
  "ledger/actual-ledger.json": {
    "bytes": 740298,
    "git_blob": "89f841270c2191b189d3ec64e757b319880b001c",
    "sha256": "4d4310d60c509f506e3c605d6a7f35711fa378ee54eae075e5fcd6e95fd440e4"
  },
  "output_files": {
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16HighTailCut.c": {
      "bytes": 2575,
      "git_blob": "cf05e79cbb85e125bebcf473d6fda276f682766b",
      "sha256": "9e3304258095f9854ef29b5618ba94dcbeb2c0d4283f08dff6a5b34b7bf6fee5"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16HighTailCut.c.hash": {
      "bytes": 19,
      "git_blob": "f69c60fb9b7636eedbe053f3440810b9d9c06941",
      "sha256": "769c1398c2f02c57dee342ae73dc7af1c30c6360aa9743ca6cb24e5776356558"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16LowTailRefinement.c": {
      "bytes": 2587,
      "git_blob": "e664a442caa7e9c12fc61501a59096f884f0ebbc",
      "sha256": "d7fa15488c698b34072dc68b31eacc70ab147fff5459b5be048dd61bbd2ec68e"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16LowTailRefinement.c.hash": {
      "bytes": 20,
      "git_blob": "fc40d7b218e5b8777af4777cf8de34db1a42f8ed",
      "sha256": "1ed2e061fe98f1213660889c953a3c047a464df73d7b407c484d4f4e9971290f"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16To18LowProfiles.c": {
      "bytes": 2343,
      "git_blob": "332beaf4c0f40c470e82e05470b6c670a2060fef",
      "sha256": "ee78d2914d20910f77610ed877d8369075306502fcac6e071d30ba395eb7a080"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16To18LowProfiles.c.hash": {
      "bytes": 19,
      "git_blob": "e69b0806a786a7073e42af55d451c6c92c220094",
      "sha256": "a4baff2d14a8a6a0c7674d25fbe7dc3e4ffbdd0dc31f10e56023dbb0b7218b1b"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16HighTailCut.ilean": {
      "bytes": 49824,
      "git_blob": "a905fc32969788c03214768ade7bd116f855be03",
      "sha256": "b0c537946a1af59aedcf9ceabd18919f21c82ee8af287420493873779dedc20d"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16HighTailCut.ilean.hash": {
      "bytes": 19,
      "git_blob": "c0b0938d75f0d5268cc26f1610461cedd2e3476c",
      "sha256": "da8673794d627d574dfa39d909210eb31bffb528f2b700d6104ecbe7b7907bdc"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16HighTailCut.olean": {
      "bytes": 1252088,
      "git_blob": "ff981a4d6c917e2759c017a257abcd74b01f42a7",
      "sha256": "b9476ca6623943736dcb679b519ae7bdfd79622f178d02609c57e98e6b887bda"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16HighTailCut.olean.hash": {
      "bytes": 19,
      "git_blob": "bf7f4e2d002b193a8761bcf5302b706c036c5c34",
      "sha256": "60c13519ae9561687214959c28ac8cf544459337b82ae4b6bfb3244bfe8060d5"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16HighTailCut.trace": {
      "bytes": 1337,
      "git_blob": "5d014e78e2aec7417fe637bec66c683b602a73cc",
      "sha256": "03cea1b55b3f389f48234e41828f68ee9150a40356760ae7d91218791b8c4b28"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16LowTailRefinement.ilean": {
      "bytes": 47067,
      "git_blob": "231a400aea1cab061e2eda6fe5f26163bf11615c",
      "sha256": "6707ab11922d363c90490dabfe47415a1f4679ee33c884e5eea062efca4271a2"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16LowTailRefinement.ilean.hash": {
      "bytes": 20,
      "git_blob": "d68dc79c77f5b1a131f48efc583dc29568202593",
      "sha256": "454af22a4c15382c1b8c6c6e2e0218d2e3d3c9017decc3f534659cb219a82177"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16LowTailRefinement.olean": {
      "bytes": 1476792,
      "git_blob": "54479df198c4060c43c148fee8dbe3b0b63e09b4",
      "sha256": "2f31b81f253727fecaada5d4ec1746d63d324bb26224655b94cda02a1d3a217a"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16LowTailRefinement.olean.hash": {
      "bytes": 19,
      "git_blob": "e291e475e45450ccbc13dc74a491e15bb8c4c8b9",
      "sha256": "b81a018064108690e9b1f5b0beba4bf0d98bc7bca4be894d37e40ea20ba4e36e"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16LowTailRefinement.trace": {
      "bytes": 714,
      "git_blob": "d16d888bbab537dddc7d4f9964a72a022ec50e77",
      "sha256": "a3e20b37d46d870cd77dbcac4eeeb85f7fa5df186a2c2e74b42fc07a9b2af166"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16To18LowProfiles.ilean": {
      "bytes": 101281,
      "git_blob": "275ffb3f1d354421639daba84cf6951a9fb99327",
      "sha256": "032f21cee459fad0aa3c3bd3a0e887279c4c88482c110e1f7908f8c00f3be11b"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16To18LowProfiles.ilean.hash": {
      "bytes": 19,
      "git_blob": "25b3672e16cc3f65866b43e4201076718357cef3",
      "sha256": "dd4b37ca3edd310a9d7d36cec482481118f692718a7238863856157c5279e8e2"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16To18LowProfiles.olean": {
      "bytes": 8552296,
      "git_blob": "8ebc1cae46a117b632a8acff78c215bbc668f49e",
      "sha256": "c4637d70e9b6a451250d6d1ffa3fd287f22837047d0c5e7158be1a7ee74737ad"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16To18LowProfiles.olean.hash": {
      "bytes": 19,
      "git_blob": "4d895ca7d96619469b8ad0aae87fc9f9ecfa1aac",
      "sha256": "f2874da032ba5c23e33607068dfd89844a172f546f41d1de0d072a6f594dc60a"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16To18LowProfiles.trace": {
      "bytes": 1370,
      "git_blob": "f6d7ce6d5b1bb24d02dc283df05ac534c923bf34",
      "sha256": "a19fb6ef467d9d16279aa029a65dedf4dc183eb698d924b66216734d5198218f"
    }
  },
  "failed_source": {
    "bytes": 7796,
    "git_blob": "e6a2d707f91d6f8c89bf0ae325f480b6b531fc31",
    "sha256": "0faca0611c152019659f1ece300731beea33a68f79766770e3ebf0f9089ba0ba"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16HighTailCut.c": {
    "bytes": 2575,
    "git_blob": "cf05e79cbb85e125bebcf473d6fda276f682766b",
    "sha256": "9e3304258095f9854ef29b5618ba94dcbeb2c0d4283f08dff6a5b34b7bf6fee5"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16HighTailCut.c.hash": {
    "bytes": 19,
    "git_blob": "f69c60fb9b7636eedbe053f3440810b9d9c06941",
    "sha256": "769c1398c2f02c57dee342ae73dc7af1c30c6360aa9743ca6cb24e5776356558"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16LowTailRefinement.c": {
    "bytes": 2587,
    "git_blob": "e664a442caa7e9c12fc61501a59096f884f0ebbc",
    "sha256": "d7fa15488c698b34072dc68b31eacc70ab147fff5459b5be048dd61bbd2ec68e"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16LowTailRefinement.c.hash": {
    "bytes": 20,
    "git_blob": "fc40d7b218e5b8777af4777cf8de34db1a42f8ed",
    "sha256": "1ed2e061fe98f1213660889c953a3c047a464df73d7b407c484d4f4e9971290f"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16To18LowProfiles.c": {
    "bytes": 2343,
    "git_blob": "332beaf4c0f40c470e82e05470b6c670a2060fef",
    "sha256": "ee78d2914d20910f77610ed877d8369075306502fcac6e071d30ba395eb7a080"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16To18LowProfiles.c.hash": {
    "bytes": 19,
    "git_blob": "e69b0806a786a7073e42af55d451c6c92c220094",
    "sha256": "a4baff2d14a8a6a0c7674d25fbe7dc3e4ffbdd0dc31f10e56023dbb0b7218b1b"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16HighTailCut.ilean": {
    "bytes": 49824,
    "git_blob": "a905fc32969788c03214768ade7bd116f855be03",
    "sha256": "b0c537946a1af59aedcf9ceabd18919f21c82ee8af287420493873779dedc20d"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16HighTailCut.ilean.hash": {
    "bytes": 19,
    "git_blob": "c0b0938d75f0d5268cc26f1610461cedd2e3476c",
    "sha256": "da8673794d627d574dfa39d909210eb31bffb528f2b700d6104ecbe7b7907bdc"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16HighTailCut.olean": {
    "bytes": 1252088,
    "git_blob": "ff981a4d6c917e2759c017a257abcd74b01f42a7",
    "sha256": "b9476ca6623943736dcb679b519ae7bdfd79622f178d02609c57e98e6b887bda"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16HighTailCut.olean.hash": {
    "bytes": 19,
    "git_blob": "bf7f4e2d002b193a8761bcf5302b706c036c5c34",
    "sha256": "60c13519ae9561687214959c28ac8cf544459337b82ae4b6bfb3244bfe8060d5"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16HighTailCut.trace": {
    "bytes": 1337,
    "git_blob": "5d014e78e2aec7417fe637bec66c683b602a73cc",
    "sha256": "03cea1b55b3f389f48234e41828f68ee9150a40356760ae7d91218791b8c4b28"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16LowTailRefinement.ilean": {
    "bytes": 47067,
    "git_blob": "231a400aea1cab061e2eda6fe5f26163bf11615c",
    "sha256": "6707ab11922d363c90490dabfe47415a1f4679ee33c884e5eea062efca4271a2"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16LowTailRefinement.ilean.hash": {
    "bytes": 20,
    "git_blob": "d68dc79c77f5b1a131f48efc583dc29568202593",
    "sha256": "454af22a4c15382c1b8c6c6e2e0218d2e3d3c9017decc3f534659cb219a82177"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16LowTailRefinement.olean": {
    "bytes": 1476792,
    "git_blob": "54479df198c4060c43c148fee8dbe3b0b63e09b4",
    "sha256": "2f31b81f253727fecaada5d4ec1746d63d324bb26224655b94cda02a1d3a217a"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16LowTailRefinement.olean.hash": {
    "bytes": 19,
    "git_blob": "e291e475e45450ccbc13dc74a491e15bb8c4c8b9",
    "sha256": "b81a018064108690e9b1f5b0beba4bf0d98bc7bca4be894d37e40ea20ba4e36e"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16LowTailRefinement.trace": {
    "bytes": 714,
    "git_blob": "d16d888bbab537dddc7d4f9964a72a022ec50e77",
    "sha256": "a3e20b37d46d870cd77dbcac4eeeb85f7fa5df186a2c2e74b42fc07a9b2af166"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16To18LowProfiles.ilean": {
    "bytes": 101281,
    "git_blob": "275ffb3f1d354421639daba84cf6951a9fb99327",
    "sha256": "032f21cee459fad0aa3c3bd3a0e887279c4c88482c110e1f7908f8c00f3be11b"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16To18LowProfiles.ilean.hash": {
    "bytes": 19,
    "git_blob": "25b3672e16cc3f65866b43e4201076718357cef3",
    "sha256": "dd4b37ca3edd310a9d7d36cec482481118f692718a7238863856157c5279e8e2"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16To18LowProfiles.olean": {
    "bytes": 8552296,
    "git_blob": "8ebc1cae46a117b632a8acff78c215bbc668f49e",
    "sha256": "c4637d70e9b6a451250d6d1ffa3fd287f22837047d0c5e7158be1a7ee74737ad"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16To18LowProfiles.olean.hash": {
    "bytes": 19,
    "git_blob": "4d895ca7d96619469b8ad0aae87fc9f9ecfa1aac",
    "sha256": "f2874da032ba5c23e33607068dfd89844a172f546f41d1de0d072a6f594dc60a"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16To18LowProfiles.trace": {
    "bytes": 1370,
    "git_blob": "f6d7ce6d5b1bb24d02dc283df05ac534c923bf34",
    "sha256": "a19fb6ef467d9d16279aa029a65dedf4dc183eb698d924b66216734d5198218f"
  }
}''')


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def outputs(module):
    stem = module.replace(".", "/")
    return {".lake/build/lib/lean/" + stem + x for x in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")} | {
        ".lake/build/ir/" + stem + x for x in (".c", ".c.hash")}


def cost(value):
    need(type(value) in (int, float) and math.isfinite(value) and 0 <= value <= 1200,
         "Invalid same-object compile/replay cost")
    return value


def pin3(value):
    return {key: value[key] for key in ("bytes", "sha256", "git_blob")}


def byte_pin(value):
    return {key: value[key] for key in ("bytes", "sha256")}


def check_current_committed(gate, path, raw, message):
    ref = os.environ["GITHUB_SHA"]
    root = Path(os.environ["GATE_ROOT"])
    allowed = {str(root / "gate/partial_retry.py"),
               str(root / "REPAIR1_TWOFIVE_MAP.json")}
    allowed.update("lean/" + m.replace(".", "/") + ".lean" for m in REUSED | {FAILED})
    need(re.fullmatch(r"[0-9a-f]{40}", ref) is not None
         and path in allowed and isinstance(raw, bytes) and 0 < len(raw) <= 1048576,
         "Invalid confined current-source Git read")
    result = gate["git"](
        "-c", "core.packedGitWindowSize=1048576",
        "-c", "core.packedGitLimit=33554432",
        "-c", "core.deltaBaseCacheLimit=8388608",
        "show", ref + ":" + path, check=False)
    evidence = dict(reference=ref, path=path, returncode=result.returncode,
        stdout_bytes=len(result.stdout), stdout_sha256=hashlib.sha256(result.stdout).hexdigest(),
        stderr_bytes=len(result.stderr), stderr_sha256=hashlib.sha256(result.stderr).hexdigest(),
        stderr=result.stderr[:16384].decode("utf-8", "replace"),
        stderr_truncated=len(result.stderr) > 16384,
        packed_git_window_bytes=1048576, packed_git_limit_bytes=33554432,
        delta_base_cache_limit_bytes=8388608)
    need(result.returncode == 0, "Committed Git read failed: " + json.dumps(evidence, sort_keys=True))
    need(result.stdout == raw, message + ": " + json.dumps(evidence, sort_keys=True))


def runtime():
    root = Path(os.environ["GATE_ROOT"])
    gate = runpy.run_path(str(root / "gate/gate.py"))
    cfg, checked_root = gate["settings"]()
    need(root == checked_root, "Current gate root differs")
    need(gate["sha"](root / "gate/foundation191.py") == FOUNDATION_SHA256
         and gate["sha"](root / "FOUNDATION191_INPUTS.json") == FOUNDATION_INPUT_SHA256,
         "Unchanged genuine191 helper/ASCII input bytes differ")
    foundation = runpy.run_path(str(root / "gate/foundation191.py"))
    old_cfg, old_root, _, safe, temp, base, _ = foundation["runtime"]()
    need(old_cfg == cfg and old_root == root, "Foundation191 runtime configuration differs")
    relative = str(root / "gate/partial_retry.py")
    raw = safe["read_regular"](Path.cwd(), relative)
    safe["check_pin"](raw, cfg["support_files"]["gate/partial_retry.py"], relative)
    check_current_committed(gate, relative, raw,
                            "Selective helper differs from the current committed source")
    validate_inputs(cfg["partial_retry"])
    return cfg, root, gate, base, safe, temp


def validate_inputs(pins):
    need(pins["schema"] == INPUT_SCHEMA and pins["ready"] is True
         and pins["original_source_commit"] == ORIGINAL
         and pins["run_id"] == RUN_ID and pins["job_id"] == JOB_ID
         and pins["counts"] == COUNTS and pins["reuse_modules"] == sorted(REUSED)
         and pins["failed_modules"] == [FAILED]
         and pins["retention_root"] == RETENTION_ROOT
         and re.fullmatch(r"[0-9a-f]{40}", pins["retention_commit"]) is not None,
         "Actual three-object custody/configuration is pending or differs")
    p = pins["retention_manifest"]
    need(set(p) == {"path", "bytes", "sha256", "git_blob"} and p["path"] == "RETENTION.json"
         and type(p["bytes"]) is int and 0 < p["bytes"] <= 2 * 1024 * 1024
         and re.fullmatch(r"[0-9a-f]{64}", p["sha256"]) is not None
         and re.fullmatch(r"[0-9a-f]{40}", p["git_blob"]) is not None,
         "Exact permanent custody descriptor is absent")
    need(type(pins["retention_manifest_file_count"]) is int
         and 388 <= pins["retention_manifest_file_count"] <= 1024,
         "Bounded permanent custody map must include the original388 retained files")
    expected = {"raw/" + n: "raw/partial/evidence/" + n + ".bin" for n in RAW_NAMES}
    expected.update({"records/" + n: n for n in RECORD_NAMES})
    expected.update({"outputs/lean/" + n: "selected-output-bytes/" + n + ".bin"
                     for module in REUSED for n in outputs(module)})
    expected["ledger/actual-ledger.json"] = "actual-ledger.json"
    need(set(pins["files"]) == set(expected) and len(expected) == 37,
         "Only five raw records, ten metadata records,21 outputs and one ledger are permitted")
    for name, relative in expected.items():
        row = pins["files"][name]
        need(set(row) == {"path", "bytes", "sha256", "git_blob"}
             and row["path"] == relative and pin3(row) == IMMUTABLE[name],
             "Immutable retained-file binding differs: " + name)
    need(pins["output_files"] == IMMUTABLE["output_files"]
         and set(pins["output_files"]) == {"lean/" + p for m in REUSED for p in outputs(m)}
         and len(pins["output_files"]) == 21
         and sum(p["bytes"] for p in pins["output_files"].values()) <= 32 * 1024 * 1024,
         "Exact21-output metadata or bounded size differs")


def repair_map(cfg, gate, safe):
    pin = cfg["repair_map"]
    need(pin["path"] == str(Path(os.environ["GATE_ROOT"]) / "REPAIR1_TWOFIVE_MAP.json"),
         "Only the active REPAIR1_TWOFIVE map is permitted")
    raw = safe["read_regular"](Path.cwd(), pin["path"])
    safe["check_pin"](raw, pin, "single active source-repair map")
    check_current_committed(gate, pin["path"], raw, "Repair map differs from committed bytes")
    value = safe["json_data"](raw)
    selected = {path[5:-5].replace("/", ".") for path in cfg["source_files"]}
    revisions = {row["module"]: row for row in value["replacements"]}
    need(value["schema"] == "p196-terminal16-leaf4-one-source-repair-map-v1"
         and value["source_changes_ready"] is True and value["proof_acceptance_inferred"] is False
         and value["original_source_commit"] == ORIGINAL
         and value["original_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and value["original_canonical_status"] == "not-invoked"
         and value["original_ledger_entries"] == 6639 and value["counts"] == COUNTS
         and len(value["selected_modules"]) == len(selected) == 4
         and set(value["selected_modules"]) == selected
         and value["reused_unreplayed_modules"] == sorted(REUSED)
         and len(value["prebuild_modules"]) == 1
         and set(value["prebuild_modules"]) == selected - REUSED == {FAILED}
         and len(value["replacements"]) == len(revisions) == 1
         and set(revisions) == {FAILED}, "Exact repair/reuse source scope differs")
    row = revisions[FAILED]
    path = "lean/" + FAILED.replace(".", "/") + ".lean"
    need(row["path"] == path and row["successor"] == cfg["source_files"][path]
         and row["original"] == IMMUTABLE["failed_source"]
         and row["public_statements_imports_options_unchanged"] is True,
         "Proof-only successor or original failed-source identity differs")
    return value, revisions


def retained_plan(pins):
    validate_inputs(pins)
    return pins["files"]


def validate_retention(manifest, pins):
    need(manifest["schema"] == "p196-terminal16-leaf4-original-partial-permanent-custody-v1"
         and manifest["status"] == "ACTUAL_SINGLE_INNER_PASS_COMPLETE_PUBLICATION_PENDING"
         and manifest["original_source_commit"] == ORIGINAL
         and manifest["original_partial"]["id"] == 17867887262
         and manifest["original_partial"]["artifact_name"] == "w20-downstream-partial-builds-" + ORIGINAL + "-51834259328-1"
         and manifest["original_partial"]["bytes"] == 88340145
         and manifest["original_partial"]["sha256"] == "8afc627ffa14bf11b2ed7d398ef536cdf87ee3ac8017638937cdd3a840d2ca0f"
         and manifest["retention_root"] == RETENTION_ROOT
         and manifest["original_zip_acquisitions"] == 1 and manifest["inner_passes"] == 1
         and manifest["new_object_keys_computed"] == 3 and manifest["new_output_files"] == 21
         and manifest["new_successful_modules"] == 3 and manifest["preserved_objects"] == 194
         and manifest["preserved_outputs"] == 1358 and manifest["prior_foundations"] == 191
         and manifest["ledger_entries"] == 6639 and manifest["accepted_new_modules"] == 0
         and manifest["canonical_invocations"] == 0
         and manifest["old_foundation_payloads_rehashed"] == 50
         and manifest["diagnostic_accepted_olean_files"] == 50
         and manifest["diagnostic_files_in_selected_union"] is False
         and len(manifest["files"]) == pins["retention_manifest_file_count"],
         "Original one-pass permanent custody statement differs")
    for name, row in retained_plan(pins).items():
        need(manifest["files"].get(row["path"]) == pin3(row),
             "Permanent custody does not bind requested bytes: " + name)


def materialized_marker(cfg, pins, gate, root):
    return dict(schema=MATERIALIZED_SCHEMA, source_commit=os.environ["GITHUB_SHA"],
        inputs_sha256=os.environ["INPUTS_SHA256"], helper_sha256=gate["sha"](root / "gate/partial_retry.py"),
        original_source_commit=ORIGINAL, retention_commit=pins["retention_commit"],
        retention_manifest=pins["retention_manifest"], materialized_file_count=37,
        selected_output_count=21, original_zip_read=False, original_inner_archive_read=False,
        object_keys_recomputed=False, prior_foundation_payloads_read=False, cache_installed=False)


def materialize():
    cfg, root, gate, base, safe, temp = runtime()
    pins = cfg["partial_retry"]
    gate["fetch_commit"](pins["retention_commit"])
    directory = temp / STAGING
    need(not directory.is_symlink(), "Selective staging redirects")
    directory.mkdir(exist_ok=True)
    need(directory.resolve() == directory
         and safe["read_regular"](directory, "MATERIALIZED.json", missing=True) is None,
         "Selective staging redirects or already contains a completed materialization")
    raw = base["retained_bytes"](pins["retention_commit"], RETENTION_ROOT,
                                  pins["retention_manifest"], safe)
    validate_retention(safe["json_data"](raw), pins)
    base["store_exact"](directory, "RETENTION.json", raw, safe)
    for name, row in sorted(retained_plan(pins).items()):
        safe["checked_parts"](name)
        safe["checked_parts"](row["path"])
        raw = base["retained_bytes"](pins["retention_commit"], RETENTION_ROOT, row, safe)
        base["store_exact"](directory, name, raw, safe)
    base["store_exact"](directory, "MATERIALIZED.json",
        safe["json_bytes"](materialized_marker(cfg, pins, gate, root)), safe)
    print("Three-object original metadata and21 retained Git byte copies materialized.")


def read_materialized(cfg, safe, temp):
    pins = cfg["partial_retry"]
    directory = temp / STAGING
    need(not directory.is_symlink() and directory.resolve() == directory,
         "Selective materialized directory redirects")
    marker = safe["json_data"](safe["read_regular"](directory, "MATERIALIZED.json"))
    expected = dict(schema=MATERIALIZED_SCHEMA, source_commit=os.environ["GITHUB_SHA"],
        inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=cfg["support_files"]["gate/partial_retry.py"]["sha256"],
        original_source_commit=ORIGINAL, retention_commit=pins["retention_commit"],
        retention_manifest=pins["retention_manifest"], materialized_file_count=37,
        selected_output_count=21, original_zip_read=False, original_inner_archive_read=False,
        object_keys_recomputed=False, prior_foundation_payloads_read=False, cache_installed=False)
    need(marker == expected, "Current materialized-byte binding differs")
    manifest_raw = safe["read_regular"](directory, "RETENTION.json")
    safe["check_pin"](manifest_raw, pins["retention_manifest"], "Original permanent custody")
    manifest = safe["json_data"](manifest_raw)
    validate_retention(manifest, pins)
    files = {}
    for name, row in retained_plan(pins).items():
        data = safe["read_regular"](directory, name)
        safe["check_pin"](data, row, "Materialized retained bytes: " + name)
        files[name] = data
    return dict(files=files, manifest=manifest)


def authenticate(raw, pins, cfg, revisions, base, safe, temp):
    validate_inputs(pins)
    validate_retention(raw["manifest"], pins)
    need(set(raw["files"]) == set(retained_plan(pins)), "Materialized file scope differs")
    for name, record in retained_plan(pins).items():
        safe["check_pin"](raw["files"][name], record, "Original retained file: " + name)
    data = {name: safe["json_data"](value) for name, value in raw["files"].items()
            if name.startswith(("raw/", "records/"))}
    auth = data["records/AUTHENTICATION.json"]
    objects = data["records/NEW_OBJECTS.json"]
    resources = data["records/NEW_OBJECT_RESOURCES.json"]
    output_files = data["records/NEW_OUTPUT_FILES.json"]
    inventory = data["records/OBJECT_INVENTORY.json"]
    all_resources = data["records/OBJECT_RESOURCES.json"]
    failed = data["records/CURRENT_FAILED_SOURCE_HISTORY.json"]
    inner = data["records/INNER_PASS.json"]
    earlier = data["records/EARLIER_SELECTED_SOURCE_FAILURE.json"]
    lineage = data["records/FAILED_SOURCE_HISTORY.json"]
    old = data["raw/INPUTS.json"]
    prebuild = data["raw/w20-prebuild-verification.json"]
    monitor = data["raw/w20-resource-monitor.json"]
    binding = data["raw/w20-downstream-cache-binding.json"]
    intake = data["raw/w20-foundation191-intake.json"]
    original_inputs_sha = IMMUTABLE["raw/INPUTS.json"]["sha256"]
    selected = {name[5:-5].replace("/", ".") for name in old["source_files"]}
    foundation = set(old["expected_existing191_sha256"])
    current_selected = {name[5:-5].replace("/", ".") for name in cfg["source_files"]}
    need(len(selected) == 4 and selected == current_selected == REUSED | {FAILED}
         and len(foundation) == 191 and not selected & foundation
         and cfg["expected_existing191_sha256"] == old["expected_existing191_sha256"]
         and cfg["foundation191"] == old["foundation191"]
         and cfg["foundation191_inputs"] == old["foundation191_inputs"]
         and cfg["foundation157"] == old["foundation157"]
         and cfg["projects"] == old["projects"] and len(cfg["projects"]) == 4
         and sum(len(p["endpoints"]) for p in cfg["projects"].values()) == 4
         and cfg["registry_files"] == old["registry_files"]
         and cfg["topological_layers"] == old["topological_layers"]
         and cfg["operating_limits"] == old["operating_limits"],
         "Original selected4/foundation191 sources, registrations or unchanged limits differ")
    need(set(revisions) == {FAILED}, "Only the one failed source may be replaced")
    for path, original in old["source_files"].items():
        module = path[5:-5].replace("/", ".")
        if module == FAILED:
            need(original == revisions[module]["original"] == IMMUTABLE["failed_source"]
                 and cfg["source_files"][path] == revisions[module]["successor"],
                 "Exact failed-source predecessor/successor differs")
        else:
            need(cfg["source_files"][path] == original, "Unchanged selected source differs: " + module)
    old_closure = old["preservation_import_closure_sha256"]
    closure = cfg["preservation_import_closure_sha256"]
    need(len(closure) == len(old_closure) == 195
         and set(closure) == set(old_closure) == foundation | selected
         and all(closure[m] == old_closure[m] for m in closure if m != FAILED)
         and closure[FAILED] == revisions[FAILED]["successor"]["sha256"]
         and len(cfg["required_import_closure_sha256"]) == 54
         and set(cfg["required_import_closure_sha256"]) == set(old["required_import_closure_sha256"])
         and all(v == closure[m] for m, v in cfg["required_import_closure_sha256"].items()),
         "Current195/required54 source hash union differs")
    need(auth["schema"] == "p196-terminal16-leaf4-partial-only-original-authentication-v1"
         and auth["status"] == "ORIGINAL_THREE_UNREPLAYED_OBJECTS_AUTHENTICATED_NOT_ACCEPTANCE"
         and auth["source_commit"] == ORIGINAL and auth["original_run_id"] == RUN_ID
         and auth["original_job_id"] == JOB_ID and auth["original_run_conclusion"] == "failure"
         and auth["selected_module_count"] == 4 and auth["preserved_foundation_count"] == 191
         and auth["prior_declared_output_count"] == 1337 and auth["preserved_unreplayed_count"] == 0
         and auth["authenticated_object_count_after_intake"] == 194
         and auth["unreplayed_object_count"] == 3 and auth["new_authenticated_output_count"] == 21
         and auth["new_successful_objects"] == sorted(REUSED)
         and auth["current_failed_modules"] == [FAILED] and auth["current_active_target"] is None
         and auth["current_failure_kind"] == "completed-returncode-1"
         and auth["blocked_or_uninvoked_modules"] == []
         and auth["actual_hosted_fixture_count"] == 81
         and auth["actual_native_compile_count"] == 4 and auth["actual_native_replay_count"] == 0
         and auth["new_selected_ledger_keys"] == []
         and auth["all191_declared_output_hashes_match_authenticated_metadata"] is True
         and auth["all191_original_resource_histories_unchanged"] is True
         and auth["prior_resource_lineage_preserved_exactly"] is True,
         "Original three-object authentication scope differs")
    for flag in ("acceptance_inferred", "cache_installed", "canonical_started",
                 "compiler_invoked_by_retention", "kernel_replay_invoked_by_retention",
                 "ledger_modified_by_retention", "failed_source_budget_reset",
                 "earlier_failed_source_cost_applied_to_changed_current_object",
                 "diagnostic_copies_in_new_object_or_output_union"):
        need(auth[flag] is False, "Original authentication flag differs: " + flag)
    need(inner == auth["inner_pass"] == dict(actual_ledger_bytes_read=True, completed=True,
         diagnostic_accepted_olean_files_read=50, member_headers_read=1360,
         new_object_keys_computed=3, new_output_files_read=21,
         prior_output_files_rehashed=50, started=True)
         and auth["diagnostic_accepted_olean_count"] == 50
         and auth["diagnostic_accepted_olean_bytes"] == 21913168
         and auth["old_object_keys_recomputed"] == 0,
         "The sole original21-output/ledger pass or separate diagnostic50 metadata differs")
    for field, name in (("new_objects", "NEW_OBJECTS.json"),
                        ("new_object_resources", "NEW_OBJECT_RESOURCES.json"),
                        ("new_output_files", "NEW_OUTPUT_FILES.json"),
                        ("object_inventory", "OBJECT_INVENTORY.json"),
                        ("object_resources", "OBJECT_RESOURCES.json"),
                        ("current_failed_source_history", "CURRENT_FAILED_SOURCE_HISTORY.json"),
                        ("failed_source_history", "FAILED_SOURCE_HISTORY.json")):
        need(auth[field] == IMMUTABLE["records/" + name], "Original record pin differs: " + field)
    for field, name in (("raw_prebuild", "w20-prebuild-verification.json"),
                        ("raw_resource", "w20-resource-monitor.json"),
                        ("raw_cache_binding", "w20-downstream-cache-binding.json"),
                        ("raw_foundation191_intake", "w20-foundation191-intake.json")):
        need(auth[field] == IMMUTABLE["raw/" + name], "Original raw receipt pin differs: " + field)
    need(prebuild["schema"] == "p196-terminal16-leaf4-prebuild-then-canonical-v1"
         and prebuild["source_commit"] == ORIGINAL and prebuild["inputs_sha256"] == original_inputs_sha
         and prebuild["status"] == auth["raw_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and prebuild["phase"] == "complete" and prebuild["active_target"] is None
         and prebuild["canonical_started"] is False and prebuild["canonical_returncode"] is None
         and prebuild["errors"] == auth["raw_prebuild_errors"] == []
         and prebuild["prebuild_target_count"] == 4 and prebuild["preserved_foundation_count"] == 191
         and prebuild["preserved_unreplayed_count"] == 0
         and prebuild["preserved_unreplayed_modules"] == []
         and prebuild["prior_unreplayed_object_resources"] == {}
         and prebuild["all_selected_modules_fresh"] is True
         and prebuild["prebuild_ledger_modified"] is False
         and prebuild["replay_keys_written_by_driver"] is False
         and prebuild["mathematical_acceptance_inferred"] is False
         and prebuild["prior_failed_costs_applied_to_new_objects"] is False,
         "Original completed failed prebuild receipt differs")
    need(len(prebuild["rows"]) == 4
         and prebuild["rows"] == auth["completed_driver_rows"] + auth["failed_driver_rows"]
         and len(auth["completed_driver_rows"]) == 3 and len(auth["failed_driver_rows"]) == 1,
         "Original three successful rows and completed failure differ")
    rows = {r["module"]: r for r in prebuild["rows"]}
    need(set(rows) == selected and len(rows) == 4, "Original row modules differ")
    for module in sorted(selected):
        row = rows[module]
        rc = 1 if module == FAILED else 0
        status = "prebuild-failed" if module == FAILED else "built-unreplayed"
        need(row["status"] == status and row["returncode"] == rc
             and row["command"] == ["lake", "build", module]
             and row["selected_dependencies"] == [] and row["layer"] == 0
             and row["capture"]["full_capture"] is True and row["capture"]["returncode"] == rc
             and row["capture"]["command"] == row["command"],
             "Original completed compiler row differs: " + module)
        for stream in ("stdout", "stderr"):
            need(byte_pin(row["capture"][stream]) == byte_pin(auth["original_compiler_streams"][module][stream]),
                 "Original compiler stream metadata differs: " + module + "/" + stream)
    expected_command = ["python3", "tools/verify.py", "--changed", old["comparison_base_commit"],
                        "--report-json", "/home/runner/work/_temp/w20-downstream-verification.json"]
    need(old["canonical_command"] == expected_command[:5] + ["$" + "{RUNNER_TEMP}/w20-downstream-verification.json"]
         and prebuild["canonical_command"] == expected_command
         and monitor["canonical_command"] == expected_command
         and monitor["command"] == ["python3", old["gate_root"] + "/gate/prebuild_verify.py"]
         and monitor["source_commit"] == ORIGINAL and monitor["status"] == "failed"
         and monitor["driver_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN" and monitor["driver_returncode"] == 1
         and monitor["canonical_was_started"] is False and monitor["actual_canonical_returncode"] is None
         and monitor["monitored_command_kind"] == "prebuild4-then-unchanged-canonical"
         and monitor["module_limit_seconds"] == monitor["invocation_limit_seconds"] == 1200
         and monitor["memory_limit_bytes"] == 6442450944
         and monitor["original_monitor_file_unchanged"] is True
         and monitor["original_resource_observation_and_termination_core_unchanged"] is True
         and monitor["replay_ledger_modified_by_monitor"] is False,
         "Original command/resource limits or canonical-not-invoked state differs")
    need(monitor["driver_receipt_sha256"] == IMMUTABLE["raw/w20-prebuild-verification.json"]["sha256"]
         and monitor["foundation_intake_sha256"] == prebuild["intake_sha256"]
             == IMMUTABLE["raw/w20-foundation191-intake.json"]["sha256"]
         and monitor["scope_driver_sha256"] == prebuild["driver_sha256"]
             == old["support_files"]["gate/prebuild_verify.py"]["sha256"]
         and monitor["scope_adapter_sha256"] == old["support_files"]["gate/prebuild_monitor.py"]["sha256"],
         "Original resource/source/receipt fingerprints differ")
    invocations = {v["module"]: v for v in monitor["invocations"]}
    need(len(monitor["invocations"]) == len(invocations) == 4
         and all(v["kind"] == "compile" for v in monitor["invocations"])
         and set(invocations) == selected
         and monitor["violations"] == auth["resource_violations"] == [],
         "Original four native invocation histories or zero violations differ")
    need(set(objects) == set(resources) == REUSED and set(failed) == {FAILED}
         and inventory == {**intake["objects"], **objects}
         and all_resources == {**intake["prior_object_resources"], **resources},
         "Original194 object/resource metadata does not preserve exact191 histories")
    for module in sorted(REUSED):
        obj, resource, invocation = objects[module], resources[module], invocations[module]
        source_path = "lean/" + module.replace(".", "/") + ".lean"
        need(obj["status"] == "BUILT_UNREPLAYED_ACTUAL_OBJECT"
             and obj["actual_object_key"] == OBJECT_KEYS[module]
             and obj["source_sha256"] == old["source_files"][source_path]["sha256"]
                 == cfg["source_files"][source_path]["sha256"]
             and obj["source_git_blob"] == old["source_files"][source_path]["git_blob"],
             "Authenticated unreplayed object is not bound to its unchanged source: " + module)
        need(resource["actual_object_key"] == OBJECT_KEYS[module]
             and resource["source_sha256"] == obj["source_sha256"]
             and resource["olean_sha256"] == obj["olean_sha256"]
             and resource["trace_sha256"] == obj["trace_sha256"]
             and cost(resource["compile_replay_seconds"])
                 == cost(resource["known_same_object_compile_replay_seconds"]) == COMPILE_SECONDS[module]
             and resource["cost_kind"] == "observed_compile_only_in_original_failed_run"
             and resource["original_source_commit"] == ORIGINAL
             and resource["original_run_id"] == RUN_ID and resource["original_job_id"] == JOB_ID
             and resource["original_invocation"] == invocation
             and resource["raw_resource"] == IMMUTABLE["raw/w20-resource-monitor.json"]
             and invocation["elapsed_seconds"] == COMPILE_SECONDS[module]
             and monitor["module_totals_seconds"][module] == COMPILE_SECONDS[module],
             "Original same-object compile cost was replaced, reset or detached: " + module)
        for flag in ("accepted", "official_replay_performed", "failed_source_costs_applied", "prior_costs_replaced"):
            need(resource[flag] is False, "Same-object resource flag differs: " + module + "/" + flag)
    need(auth["current_module_compile_seconds"] == {**COMPILE_SECONDS, FAILED: FAILED_SECONDS},
         "Original four-module cost summary differs")
    failure = failed[FAILED]
    need(failure["status"] == "COMPLETED_COMPILER_FAILED_NOT_ACCEPTED"
         and failure["schema"] == "p196-original-completed-compiler-failure-history-v1"
         and failure["module"] == FAILED and failure["source_commit"] == ORIGINAL
         and failure["run_id"] == RUN_ID and failure["job_id"] == JOB_ID
         and failure["source"] == revisions[FAILED]["original"] == IMMUTABLE["failed_source"]
         and failure["observed_compile_seconds"] == FAILED_SECONDS
             == monitor["module_totals_seconds"][FAILED] == invocations[FAILED]["elapsed_seconds"]
         and failure["original_invocation"] == invocations[FAILED]
         and failure["original_failed_driver_row"] == rows[FAILED]
         and failure["actual_outer_streams"] == auth["original_compiler_streams"][FAILED]
         and failure["raw_active_target"] is None
         and failure["raw_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and failure["raw_prebuild_errors"] == prebuild["errors"] == []
         and failure["resource_violations"] == monitor["violations"] == []
         and failure["raw_prebuild"] == IMMUTABLE["raw/w20-prebuild-verification.json"]
         and failure["raw_resource"] == IMMUTABLE["raw/w20-resource-monitor.json"]
         and failure["stream_completeness_claimed"] is True,
         "Distinct original completed failure or actual failed-source cost differs")
    for flag in ("acceptance_inferred", "budget_reset", "canonical_started", "ledger_modified",
                 "failed_module_object_adopted", "failed_payload_bytes_read"):
        need(failure[flag] is False, "Original failed-source flag differs: " + flag)
    need(earlier == auth["earlier_selected_source_failure"] == EARLIER_FAILURE
         and lineage["schema"] == "p196-terminal16-leaf4-original-failure-lineage-v1"
         and lineage["current_run_id"] == RUN_ID and lineage["current_source_commit"] == ORIGINAL
         and lineage["current_failures"] == failed
         and lineage["earlier_selected_source_failure"] == earlier
         and lineage["earlier_selected_source_failure_record"] == IMMUTABLE["records/EARLIER_SELECTED_SOURCE_FAILURE.json"]
         and lineage["accepted191_resource_lineage"] == {
             "bytes": 182909, "git_blob": "e81c419944bbba1d1acb7b8f6ba0d17b6d0ac06a",
             "sha256": "86d62b5c06c5e6899ef463ddea38a5a878d6cd9ff6560e356d74cd2c1d64e656"}
         and lineage["accepted191_resource_lineage_preserved_exactly"] is True,
         "Separate earlier1200.150590535 timeout or accepted191 resource lineage differs")
    for flag in ("acceptance_inferred", "budget_reset", "failed_costs_applied_to_successful_objects",
                 "earlier_failed_source_cost_applied_to_changed_current_object"):
        need(lineage[flag] is False, "Original combined failure-lineage flag differs: " + flag)
    need(output_files == pins["output_files"] == IMMUTABLE["output_files"],
         "Original21 retained output identities differ")
    payload = {name: raw["files"]["outputs/" + name] for name in output_files}
    for name, p in output_files.items():
        need(name.startswith("lean/.lake/") and ".." not in Path(name).parts,
             "Unsafe selected output path")
        safe["checked_parts"](name)
        safe["check_pin"](payload[name], p, "Retained selected output: " + name)
    for module in sorted(REUSED):
        module_outputs = {"lean/" + name for name in outputs(module)}
        need(rows[module]["output_files"] == {name: byte_pin(output_files[name]) for name in module_outputs},
             "Original successful row does not bind its seven retained outputs: " + module)
        obj = objects[module]
        for suffix in (".olean", ".ilean", ".trace"):
            name = "lean/.lake/build/lib/lean/" + module.replace(".", "/") + suffix
            need(obj[suffix] == output_files[name], "Original selected object file identity differs")
        need(obj["olean_sha256"] == obj[".olean"]["sha256"]
             and obj["trace_sha256"] == obj[".trace"]["sha256"],
             "Original selected object header hashes differ")
    ledger_raw = raw["files"]["ledger/actual-ledger.json"]
    ledger = safe["ledger_data"](ledger_raw)
    need(len(ledger) == 6639 and not selected & set(ledger)
         and auth["ledger_evidence"]["pin"] == IMMUTABLE["ledger/actual-ledger.json"]
         and auth["ledger_evidence"]["entries"] == 6639
         and auth["ledger_evidence"]["current_inner_ledger_bytes_read"] is True
         and prebuild["ledger_before_sha256"] == safe["digest"](ledger_raw),
         "Original6639 ledger bytes contain new keys or differ")
    need(intake["schema"] == 1
         and intake["status"] == "accepted34-and-authenticated-foundation191-restored"
         and intake["source_commit"] == binding["source_commit"] == ORIGINAL
         and intake["inputs_sha256"] == binding["inputs_sha256"] == original_inputs_sha
         and intake["helper_sha256"] == FOUNDATION_SHA256
         and intake["foundation_input_sha256"] == FOUNDATION_INPUT_SHA256
         and intake["full_closure_source_count"] == len(intake["objects"]) == len(intake["prior_object_resources"]) == 191
         and set(intake["objects"]) == set(intake["prior_object_resources"]) == foundation
         and intake["full_closure_file_count"] == 1338 and intake["installed_output_count"] == 1337
         and len(intake["foundation_output_files"]) == 1337
         and intake["actual_ledger_entries"] == 6639
         and intake["actual_ledger_sha256"] == intake["ledger_after_closure_sha256"] == safe["digest"](ledger_raw)
         and intake["ledger_entries_for_closure"] == {m: ledger.get(m) for m in foundation}
         and intake["original157_outputs_unchanged"] is True
         and intake["original157_resources_unchanged"] is True
         and intake["original_retained_bytes_authenticated"] is True
         and intake["object_keys_recomputed"] is False
         and intake["compiler_or_checker_executed"] is False
         and intake["ledger_entries_synthesized"] is False
         and intake["no_ledger_keys_synthesized"] is True,
         "Original authenticated191 foundation/6639 ledger metadata differs")
    expected_foundation_outputs = {path for m in foundation for path in outputs(m)}
    need(set(intake["foundation_output_files"]) == expected_foundation_outputs
         and not expected_foundation_outputs & {p for m in REUSED for p in outputs(m)}
         and all(intake["objects"][m]["source_sha256"] == old["expected_existing191_sha256"][m]
                 for m in foundation), "Foundation source/output identity scope differs")
    previous_keys, added_keys = intake["accepted_prior_module_keys"], intake["accepted_module_keys"]
    absent = intake["receipt_authenticated_unselected_keys"]
    need(len(previous_keys) == 120 and len(added_keys) == 34
         and not set(previous_keys) & set(added_keys) and len(absent) == 7
         and set(absent) <= foundation and not set(absent) & set(ledger)
         and all(ledger.get(m) == key for m, key in {**previous_keys, **added_keys}.items())
         and all(v["archived_ledger_entry_available"] is False and v["ledger_entry_inserted"] is False
                 and v["accepted_key"] == intake["objects"][m]["actual_object_key"] for m, v in absent.items()),
         "Original154 explicit keys or seven documented absences differ")
    need(binding["status"] == "actual191-foundation-bound-before-fresh4"
         and binding["authenticated_foundation_objects"] == intake["objects"]
         and binding["prior_object_resources"] == intake["prior_object_resources"]
             == prebuild["prior_foundation_object_resources"] == monitor["prior_foundation_object_resources"]
         and binding["foundation_output_files"] == intake["foundation_output_files"]
         and binding["foundation_ledger_entries"] == intake["ledger_entries_for_closure"]
         and binding["accepted_prior_module_keys"] == {**previous_keys, **added_keys}
         and binding["receipt_authenticated_unselected_keys"] == absent
         and binding["current_import_closure_sha256"] == old_closure
         and binding["prebuild_ledger_entries"] == 6639
         and binding["prebuild_ledger_sha256"] == safe["digest"](ledger_raw)
         and binding["inherited191_graph_reused_without_source_reparse"] is True,
         "Original prebuild/cache/foundation resource lineage differs")
    return dict(objects=objects, costs=resources, output_files=output_files, payload=payload,
        selected=selected, foundation=foundation, failed_source_history=failed,
        earlier_failed_source_history=earlier, combined_failed_source_history=lineage,
        foundation_objects=intake["objects"], foundation_resources=intake["prior_object_resources"],
        foundation_outputs=intake["foundation_output_files"], original_intake=intake,
        original_inputs=old, original_binding=binding, original_authentication=auth,
        original_files=raw["files"], ledger_raw=ledger_raw, ledger=ledger,
        original_retained_bytes_authenticated=True)


def bind_current(cfg, root, gate, safe, temp, bundle, revisions):
    repo = Path.cwd()
    for path, record in cfg["source_files"].items():
        current = safe["read_regular"](repo, path)
        safe["check_pin"](current, record, "Current selected source")
        check_current_committed(gate, path, current, "Uncommitted selected source")
    old = bundle["original_inputs"]
    protected = bundle["original_binding"]["preserved_files_sha256"]
    for path in ("tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain"):
        need(gate["sha"](path) == protected[path], "Protected verification/toolchain bytes differ")
    need(cfg["operating_limits"] == old["operating_limits"], "Normal resource limits changed")
    intake_raw = safe["read_regular"](temp, "w20-foundation191-intake.json")
    current = safe["json_data"](intake_raw)
    original = bundle["original_intake"]
    need(current["schema"] == 1 and current["status"] == "accepted34-and-authenticated-foundation191-restored"
         and current["source_commit"] == os.environ["GITHUB_SHA"]
         and current["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and current["helper_sha256"] == FOUNDATION_SHA256
         and current["foundation_input_sha256"] == FOUNDATION_INPUT_SHA256
         and current["objects"] == bundle["foundation_objects"]
         and current["prior_object_resources"] == bundle["foundation_resources"]
         and current["foundation_output_files"] == bundle["foundation_outputs"]
         and current["accepted_prior_module_keys"] == original["accepted_prior_module_keys"]
         and current["accepted_module_keys"] == original["accepted_module_keys"]
         and current["receipt_authenticated_unselected_keys"] == original["receipt_authenticated_unselected_keys"]
         and current["ledger_entries_for_closure"] == original["ledger_entries_for_closure"]
         and current["actual_ledger_entries"] == 6639
         and current["actual_ledger_sha256"] == current["ledger_after_closure_sha256"]
             == safe["digest"](bundle["ledger_raw"])
         and current["full_closure_source_count"] == 191 and current["installed_output_count"] == 1337
         and current["original157_outputs_unchanged"] is True and current["original157_resources_unchanged"] is True
         and current["original_retained_bytes_authenticated"] is True
         and current["object_keys_recomputed"] is False
         and current["compiler_or_checker_executed"] is False
         and current["ledger_entries_synthesized"] is False,
         "Selective install must follow the unchanged current authenticated191 intake")
    need(safe["read_regular"](repo / "lean", LEDGER) == bundle["ledger_raw"],
         "The installed actual6639 ledger bytes differ")
    for module in bundle["selected"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name, missing=True) is None,
                 "Unbound selected output already exists: " + name)
    return dict(ledger_raw=bundle["ledger_raw"], foundation_intake_raw=intake_raw,
                foundation_intake_sha256=safe["digest"](intake_raw))


def installed_objects(repo, bundle, safe):
    for path, record in bundle["output_files"].items():
        safe["check_pin"](safe["read_regular"](repo, path), record, "Installed selected output")
    # The authenticated original keys are compared, never recalculated from payloads.
    need(set(bundle["objects"]) == REUSED
         and {m: bundle["objects"][m]["actual_object_key"] for m in REUSED} == OBJECT_KEYS,
         "Authenticated original selected keys differ")
    return bundle["objects"]


def install_outputs(repo, bundle, plan, safe):
    need(set(bundle["output_files"]) == {"lean/" + p for m in REUSED for p in outputs(m)},
         "Only the exact21 selected targets may be written")
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"],
         "Actual ledger changed before selective installation")
    for path in bundle["output_files"]:
        need(safe["read_regular"](repo, path, missing=True) is None,
             "A selected output appeared before installation")
        safe["check_pin"](bundle["payload"][path], bundle["output_files"][path], "Selected install payload")
    actions = {}
    for path in sorted(bundle["output_files"]):
        actions[path] = safe["atomic_write"](repo, path, bundle["payload"][path], None)
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"],
         "Selective output installation changed actual ledger bytes")
    installed_objects(repo, bundle, safe)
    return actions


def main():
    need(sys.argv[1:] in (["materialize"], ["install"]), "Use materialize or install")
    if sys.argv[1] == "materialize":
        materialize()
        return
    cfg, root, gate, base, safe, temp = runtime()
    need(safe["read_regular"](temp, REPORT, missing=True) is None, "Selective intake receipt already exists")
    _, revisions = repair_map(cfg, gate, safe)
    raw = read_materialized(cfg, safe, temp)
    bundle = authenticate(raw, cfg["partial_retry"], cfg, revisions, base, safe, temp)
    plan = bind_current(cfg, root, gate, safe, temp, bundle, revisions)
    for destination, original in (
        ("w20-partial-retry-prior-resource.json", "raw/w20-resource-monitor.json"),
        ("w20-partial-retry-prior-prebuild.json", "raw/w20-prebuild-verification.json"),
        ("w20-partial-retry-failed-source-history.json", "records/CURRENT_FAILED_SOURCE_HISTORY.json"),
        ("w20-partial-retry-earlier-failed-source-history.json", "records/EARLIER_SELECTED_SOURCE_FAILURE.json"),
        ("w20-partial-retry-combined-failed-source-history.json", "records/FAILED_SOURCE_HISTORY.json")):
        base["store_exact"](temp, destination, raw["files"][original], safe)
    actions = install_outputs(Path.cwd(), bundle, plan, safe)
    need(safe["read_regular"](temp, "w20-foundation191-intake.json") == plan["foundation_intake_raw"],
         "Current foundation191 receipt changed during selective installation")
    ledger_after = safe["read_regular"](Path.cwd() / "lean", LEDGER)
    need(ledger_after == plan["ledger_raw"], "Actual6639 ledger changed after installation")
    pins = cfg["partial_retry"]
    receipt = dict(schema="p196-terminal16-leaf4-three-unreplayed-intake-v1",
        status="UNACCEPTED_THREE_OBJECTS_RESTORED", source_commit=os.environ["GITHUB_SHA"],
        inputs_sha256=os.environ["INPUTS_SHA256"], helper_sha256=gate["sha"](root / "gate/partial_retry.py"),
        original_source_commit=ORIGINAL, original_run_id=RUN_ID, original_job_id=JOB_ID,
        original_canonical_status="not-invoked", original_prebuild_status="PREBUILD_FAILED_CANONICAL_NOT_RUN",
        retention_commit=pins["retention_commit"], retention_manifest=pins["retention_manifest"],
        original_authentication=IMMUTABLE["records/AUTHENTICATION.json"], repair_map=cfg["repair_map"],
        objects=installed_objects(Path.cwd(), bundle, safe), output_files=bundle["output_files"],
        outputs=actions, restored_module_count=3, installed_output_count=21, restored_output_count=21,
        prior_object_resources=bundle["costs"], failed_source_cost_history=bundle["failed_source_history"],
        earlier_failed_source_cost_history=bundle["earlier_failed_source_history"],
        combined_failed_source_cost_history=bundle["combined_failed_source_history"],
        ledger_before_sha256=safe["digest"](plan["ledger_raw"]),
        ledger_after_sha256=safe["digest"](ledger_after), ledger_entries=6639,
        foundation_intake_sha256=plan["foundation_intake_sha256"], preserved_foundation_count=191,
        preserved_output_count=1337, original_retained_bytes_authenticated=True,
        current_successful_object_count=3, current_failed_source_count=1,
        original_completed_failure_preserved=True, earlier_selected_source_failure_preserved=True,
        failed_source_costs_applied_to_other_objects=False,
        object_keys_recomputed=False, original_zip_read=False, original_inner_archive_read=False,
        prior_foundation_payloads_read=False, existing_original_import_graph_reused=True,
        diagnostic_accepted_olean_files_adopted=0, diagnostic_accepted_olean_files_read=0,
        new_parser_execution=False, all_foundation_outputs_unchanged=True,
        foundation_preservation_basis="Exact source-bound191 intake metadata and21 disjoint absent-target writes; no foundation payload reread by this helper.",
        archived_ledger_installed=False, ledger_modified=False, new_replay_entries=0,
        acceptance_inferred=False, compiler_or_checker_executed=False,
        cost_policy="Carry each of the three exact original compile costs on its authenticated same object. Preserve the distinct2.2889518339999313 completed TwoFive failure and earlier1200.150590535 HighTail timeout; the changed source uses unchanged normal limits.")
    safe["atomic_write"](temp, REPORT, safe["json_bytes"](receipt), None)
    print("Three genuine unreplayed objects restored from21 retained copies; original191 metadata and6639 ledger unchanged.")


if __name__ == "__main__":
    main()
