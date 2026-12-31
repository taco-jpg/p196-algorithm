#!/usr/bin/env python3
"""Disabled exact EarlierHead prefix owner: meaningful new source,127 unchanged accepted providers, runtime alias installed and all three gates retained."""
import argparse
import base64
import gzip
import zipfile
import zlib
import io
import hashlib
import json
import os
import re
import resource
import signal
import stat
import subprocess
import sys
import tarfile
import time
import traceback
import email.utils
import urllib.error
import urllib.request
import urllib.parse
from decimal import Decimal
from pathlib import Path, PurePosixPath

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "main"
PACKET = "research/checkpoints/actual196-five-nine-eight-exact-earlier-prefix-owner-verification"
PROVIDER_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter"
PHYSICAL_CUSTODY = (219976, "d95de1fb25e661adbc80c6541e4d05f9bface218eface81fa3ead58a65479270")
PHYSICAL_CUSTODY_GIT = "d1fc8bdf24e935a30025ef2bca163a204297ffc6"
ROOT_ADMITTED_INPUTS = json.loads("{\"f1ada8f959d68146cd9bffd6437a1b54d6edcf86\":{\"commit\":\"9ad305961b467aca0f0ed226a525242d574a7651\",\"path\":\"research/checkpoints/direct196-five-nine-eight-predecessor-repair01/source/P196/Direct196Nongrowth/Earlier000FiveNineEightFlatPredecessor.lean.txt\"},\"3b0c5c32cc12d07cf6a5c3c8635042c82ac81075\":{\"commit\":\"cbef017e61f5ee7f4b949bbac1f33b034ff385bf\",\"path\":\"research/checkpoints/direct196-five-nine-eight-predecessor-native-repair01-admitted/objects/P196/Direct196Nongrowth/Earlier000FiveNineEightFlatPredecessor/part-0001.b64.txt\"},\"38f96e485f705066b32a459682a464b36c5acbdc\":{\"commit\":\"cbef017e61f5ee7f4b949bbac1f33b034ff385bf\",\"path\":\"research/checkpoints/direct196-five-nine-eight-predecessor-native-repair01-admitted/objects/P196/Direct196Nongrowth/Earlier000FiveNineEightFlatPredecessor/part-0002.b64.txt\"},\"7b0be8316196eddd72067cda6176b86390a39893\":{\"commit\":\"cbef017e61f5ee7f4b949bbac1f33b034ff385bf\",\"path\":\"research/checkpoints/direct196-five-nine-eight-predecessor-native-repair01-admitted/objects/P196/Direct196Nongrowth/Earlier000FiveNineEightFlatPredecessor/part-0003.b64.txt\"},\"d91f2ed8ea5f2b379963da75169a443018af6b57\":{\"commit\":\"cbef017e61f5ee7f4b949bbac1f33b034ff385bf\",\"path\":\"research/checkpoints/direct196-five-nine-eight-predecessor-native-repair01-admitted/objects/P196/Direct196Nongrowth/Earlier000FiveNineEightFlatPredecessor/part-0004.b64.txt\"},\"4fea81313bb475a9312034936b7d1eafbdd7690a\":{\"commit\":\"cbef017e61f5ee7f4b949bbac1f33b034ff385bf\",\"path\":\"research/checkpoints/direct196-five-nine-eight-predecessor-native-repair01-admitted/objects/P196/Direct196Nongrowth/Earlier000FiveNineEightFlatPredecessor/part-0005.b64.txt\"},\"7021b38e3a6dabe517a49b8ea5ba54eb76242da5\":{\"commit\":\"cbef017e61f5ee7f4b949bbac1f33b034ff385bf\",\"path\":\"research/checkpoints/direct196-five-nine-eight-predecessor-native-repair01-admitted/objects/P196/Direct196Nongrowth/Earlier000FiveNineEightFlatPredecessor/part-0006.b64.txt\"},\"5ddb5ab9b206e5873ab20568066326b8a6c02c68\":{\"commit\":\"cbef017e61f5ee7f4b949bbac1f33b034ff385bf\",\"path\":\"research/checkpoints/direct196-five-nine-eight-predecessor-native-repair01-admitted/objects/P196/Direct196Nongrowth/Earlier000FiveNineEightFlatPredecessor/part-0007.b64.txt\"},\"a96743e2757510b4977f94797b1ba851f4676fac\":{\"commit\":\"eacc19a459724c5ddc3e7acb0dac7e5b848d4542\",\"path\":\"research/checkpoints/actual196-five-nine-eight-two-step-predecessor-repair02/source/Actual196FiveNineEightTwoStepPredecessorCore.lean.txt\"},\"2c2320f104e72e24cca65f89d031f68b348cdf94\":{\"commit\":\"15f332966f85a2f1bb9b21af292f4bfe4612af58\",\"path\":\"research/checkpoints/actual196-five-nine-eight-two-step-predecessor-native-repair02-admitted/objects/Actual196FiveNineEightTwoStepPredecessorCore/part-0001.b64.txt\"},\"df4c6b9269653c7894a7f002ef6604e6a6c877c2\":{\"commit\":\"15f332966f85a2f1bb9b21af292f4bfe4612af58\",\"path\":\"research/checkpoints/actual196-five-nine-eight-two-step-predecessor-native-repair02-admitted/objects/Actual196FiveNineEightTwoStepPredecessorCore/part-0002.b64.txt\"},\"7011057b5dd6f304ac664a42cae388baff78f668\":{\"commit\":\"15f332966f85a2f1bb9b21af292f4bfe4612af58\",\"path\":\"research/checkpoints/actual196-five-nine-eight-two-step-predecessor-native-repair02-admitted/objects/Actual196FiveNineEightTwoStepPredecessorCore/part-0003.b64.txt\"},\"0f393cf2ce68c33da67149c49b646b64e1b95f08\":{\"commit\":\"15f332966f85a2f1bb9b21af292f4bfe4612af58\",\"path\":\"research/checkpoints/actual196-five-nine-eight-two-step-predecessor-native-repair02-admitted/objects/Actual196FiveNineEightTwoStepPredecessorCore/part-0004.b64.txt\"}}")
# Fixed DATA re-encoding of five existing admitted M203 objects only.
M203_CANONICAL_CAPTURE_PIN = {"bytes":27195,"sha256":"89a074cd084a37311947c9e918d30b68b67ac3ab9ba7065900e60cee187bec26","git_blob":"8442252b547ead84c3148f3a487521e4964f904e"}
M203_FIXED_OBJECT_TEXT = {
  "P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal": {
    "original_repository": "taco-jpg/p196-algorithm",
    "original_ref": "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
    "original_path": "research/checkpoints/direct196-5c8c/m203-original-object-routes/objects/P196/Actual196NongrowthAdjacency/Actual196OuterOneGlobal.olean",
    "raw_pin": {
      "bytes": 133256,
      "sha256": "aa92855fcc6c9edbcefa2694396ba6b89add412703854735ba6e8d44a744fe13",
      "git_blob": "a5781ded3a32013db58aa886fc6900e03aec0d59"
    },
    "canonical_text_pin": {
      "bytes": 177676,
      "sha256": "d2bc38fc8ae00a841ddb880439f869731e5f79c88f46a85bd7aa41b2e5f7adaf",
      "git_blob": "3324ca568f779499d008c6c5cea78fc38910d9c4"
    },
    "parts": [
      {
        "order": 1,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/a5781ded3a32013db58aa886fc6900e03aec0d59.part-0001.b64.txt",
        "bytes": 177676,
        "sha256": "d2bc38fc8ae00a841ddb880439f869731e5f79c88f46a85bd7aa41b2e5f7adaf",
        "git_blob": "3324ca568f779499d008c6c5cea78fc38910d9c4"
      }
    ]
  },
  "P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage": {
    "original_repository": "taco-jpg/p196-algorithm",
    "original_ref": "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
    "original_path": "research/checkpoints/direct196-5c8c/m203-original-object-routes/objects/P196/Actual196NongrowthAdjacency/OuterOneThreeColumnImage.olean",
    "raw_pin": {
      "bytes": 590160,
      "sha256": "25c3961e82497f261ff32e3714eccd6870bb5a03f2cd77d8f65ab8bbea606a62",
      "git_blob": "6b69c17bdd371268f97682a08db0802df10fbadd"
    },
    "canonical_text_pin": {
      "bytes": 786880,
      "sha256": "ed208b2c3a6851106cc1cf126cdee718efc2d68e531525f428472bcf026cee1e",
      "git_blob": "766c06e9a082afa23f059448b918fb50ee8f20d6"
    },
    "parts": [
      {
        "order": 1,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/6b69c17bdd371268f97682a08db0802df10fbadd.part-0001.b64.txt",
        "bytes": 262144,
        "sha256": "3b6b481e120aeabc61b35a4689659fe37d04b9b72f851e6821df2eaedf698cc9",
        "git_blob": "924788c378277726dd67af16358f2583e2d1be29"
      },
      {
        "order": 2,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/6b69c17bdd371268f97682a08db0802df10fbadd.part-0002.b64.txt",
        "bytes": 262144,
        "sha256": "c5b5a59c21166082c3d739d876e60daed15b62ca6b34be8dd3b3f7d99e7e4e55",
        "git_blob": "1bceb31b093e2d33efbe344d5c08864c0b7d62ef"
      },
      {
        "order": 3,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/6b69c17bdd371268f97682a08db0802df10fbadd.part-0003.b64.txt",
        "bytes": 262144,
        "sha256": "d826fdf530f1f7929f8b1fba1db23e1f30523e4508f5f5e0b1a82d7fc9a1db1b",
        "git_blob": "1aeddf516862819a80a2205e3c3d166b2f911f60"
      },
      {
        "order": 4,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/6b69c17bdd371268f97682a08db0802df10fbadd.part-0004.b64.txt",
        "bytes": 448,
        "sha256": "6da0a0ce02a50725a97521d828b0e3da265339095bccaa4012699541e385694c",
        "git_blob": "21f60036a1ccdf332fbe372f36517e5e3e040404"
      }
    ]
  },
  "P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond": {
    "original_repository": "taco-jpg/p196-algorithm",
    "original_ref": "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
    "original_path": "research/checkpoints/direct196-5c8c/m203-original-object-routes/objects/P196/Actual196NongrowthAdjacency/ThirteenSixFifteenLowSecond.olean",
    "raw_pin": {
      "bytes": 1305312,
      "sha256": "ee0718369d518a5d0fd77b16a2d0b656782e8d855195cb8dcdba6513282e7d72",
      "git_blob": "9f228a5db5c66d05b5fc7e106fc1d713f1b4e255"
    },
    "canonical_text_pin": {
      "bytes": 1740416,
      "sha256": "943ec2f7efec0fa7ed926d897f5474fd5a8d5504c0a7162f9702e45a61845a2e",
      "git_blob": "006b86131f406cdfe1af321635bd53e21144a2ef"
    },
    "parts": [
      {
        "order": 1,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/9f228a5db5c66d05b5fc7e106fc1d713f1b4e255.part-0001.b64.txt",
        "bytes": 262144,
        "sha256": "521af620d98b7068a68a966a2440366bd93cb6f984ae0a0295feef28f2d5c26c",
        "git_blob": "50bfcc326467ba10ac2e9cb39809cca8672ae033"
      },
      {
        "order": 2,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/9f228a5db5c66d05b5fc7e106fc1d713f1b4e255.part-0002.b64.txt",
        "bytes": 262144,
        "sha256": "a1f84f01d733d3da824143e5eb48a9422dba99d7e23ce49e3026c62b8f7dd100",
        "git_blob": "ed039e476249a03af26717a4e59d3b774793d1af"
      },
      {
        "order": 3,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/9f228a5db5c66d05b5fc7e106fc1d713f1b4e255.part-0003.b64.txt",
        "bytes": 262144,
        "sha256": "2df424839c108c4103562d334242660815566e8330bbe37d68c7f1f7920e1483",
        "git_blob": "d5193e76eba4619c539b86eda99c563c9be2f109"
      },
      {
        "order": 4,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/9f228a5db5c66d05b5fc7e106fc1d713f1b4e255.part-0004.b64.txt",
        "bytes": 262144,
        "sha256": "bbc755c96e204e7170319964e20d488a67a115db27b27aec456bac38b294576a",
        "git_blob": "a6240eebb857c8fb200b4aad485ab4b939048005"
      },
      {
        "order": 5,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/9f228a5db5c66d05b5fc7e106fc1d713f1b4e255.part-0005.b64.txt",
        "bytes": 262144,
        "sha256": "e34a392e9e35790570a6fa3e7682cd9c52196008ae6f87faecc532123f479820",
        "git_blob": "79b2f49e6f243c2b05ca5da0e5f6541c60878963"
      },
      {
        "order": 6,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/9f228a5db5c66d05b5fc7e106fc1d713f1b4e255.part-0006.b64.txt",
        "bytes": 262144,
        "sha256": "01a32529c5be60db540ae56121241c56ec6a009349af84515be40a1665756c86",
        "git_blob": "c242cdb1b15c0678a432f2cad78a14d727741647"
      },
      {
        "order": 7,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/9f228a5db5c66d05b5fc7e106fc1d713f1b4e255.part-0007.b64.txt",
        "bytes": 167552,
        "sha256": "f6a8d40a30cf57bad3340aaaaad5fb8a7306cbc6806d2588daa8700acfa81821",
        "git_blob": "19361fb1e2bed19e7e12f6d3083f6fd7c1eae742"
      }
    ]
  },
  "P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming": {
    "original_repository": "taco-jpg/p196-algorithm",
    "original_ref": "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
    "original_path": "research/checkpoints/direct196-5c8c/m203-original-object-routes/objects/P196/Actual196NongrowthAdjacency/ThreeFourUniformIncoming.olean",
    "raw_pin": {
      "bytes": 1722064,
      "sha256": "9ae65dc7eb0d4c4f08e33fbeef3ae0c2a9424c7bfaea0f6cce056e3416c14c34",
      "git_blob": "b5b2837071c2ebdc31acacd04809589111827f06"
    },
    "canonical_text_pin": {
      "bytes": 2296088,
      "sha256": "86151e72e958f5db5cbc2de25f41cfaf243f4d9fa4ad788cfec7da0184b110b1",
      "git_blob": "195c842d17d443c80976a9cae0b9052061c327f2"
    },
    "parts": [
      {
        "order": 1,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/b5b2837071c2ebdc31acacd04809589111827f06.part-0001.b64.txt",
        "bytes": 262144,
        "sha256": "b63a6fdecc04b5f0cc7006b60610285efeb4c0c36ba9ed915275770fce5d17b5",
        "git_blob": "7b386c4974e3682e3a4d496a0b5a9312358f4f10"
      },
      {
        "order": 2,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/b5b2837071c2ebdc31acacd04809589111827f06.part-0002.b64.txt",
        "bytes": 262144,
        "sha256": "6fbacfb8e4c1b20835abb64e1e908bc5c76f8cd88e339f2d3cb154fd44734eec",
        "git_blob": "f73772ee5e9da23357bfffd9ac89dbbf7fdfb493"
      },
      {
        "order": 3,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/b5b2837071c2ebdc31acacd04809589111827f06.part-0003.b64.txt",
        "bytes": 262144,
        "sha256": "db8b30b4ff02d8e4e1ff349913fdaf6dfa46b71be03d14dd96d157671af471f2",
        "git_blob": "8f28a53a9c5a44fb46437779bbc53fa8bbdfa7ce"
      },
      {
        "order": 4,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/b5b2837071c2ebdc31acacd04809589111827f06.part-0004.b64.txt",
        "bytes": 262144,
        "sha256": "2df08a25ef77a11470e89eca9f8978ac08525b05798fe03e3724585d8a17b799",
        "git_blob": "0bd97e8567f04de278ce3b8b0f14b3aea76aed92"
      },
      {
        "order": 5,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/b5b2837071c2ebdc31acacd04809589111827f06.part-0005.b64.txt",
        "bytes": 262144,
        "sha256": "f692d43644d5f8d7adcaf6ff31248abb643737c8db563919650b820c84d03818",
        "git_blob": "1ae5ca17b8be13e6170d2b6f0261edd907cd4904"
      },
      {
        "order": 6,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/b5b2837071c2ebdc31acacd04809589111827f06.part-0006.b64.txt",
        "bytes": 262144,
        "sha256": "82d10b9455574e7ac6277900e6af9fca841303b82b3956df9a5d075c22aefb07",
        "git_blob": "a8038b8426ad898f600796ea50d807a579fe3c1b"
      },
      {
        "order": 7,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/b5b2837071c2ebdc31acacd04809589111827f06.part-0007.b64.txt",
        "bytes": 262144,
        "sha256": "6b40a069dde3226d026b7943348b5f20d995e65bc8fcde4deb571fb5798bc5f0",
        "git_blob": "c19cf5e9def0cb151fd77c0d86d145ae66a78b71"
      },
      {
        "order": 8,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/b5b2837071c2ebdc31acacd04809589111827f06.part-0008.b64.txt",
        "bytes": 262144,
        "sha256": "d449b971a8c3e1714f53e68740e1e3c177d8fb45cbf4f0aaf805720662586724",
        "git_blob": "d11f5d83c5af3a5969f08406152ef79098aa76a7"
      },
      {
        "order": 9,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/b5b2837071c2ebdc31acacd04809589111827f06.part-0009.b64.txt",
        "bytes": 198936,
        "sha256": "8b9e733b809e4f75e106d9df291833c0c6cdb4661794b18724262640198f8877",
        "git_blob": "41e0368dfca5040d5f783bd46b497e0c9d70bcad"
      }
    ]
  },
  "P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn": {
    "original_repository": "taco-jpg/p196-algorithm",
    "original_ref": "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
    "original_path": "research/checkpoints/direct196-5c8c/m203-original-object-routes/objects/P196/Actual196NongrowthAdjacency/TwelveNineStrictReturn.olean",
    "raw_pin": {
      "bytes": 817864,
      "sha256": "355e2149b5f2fa5535f307a24a39d90e70aaaaeaafca7df9f9b6469c6aa6b546",
      "git_blob": "6ec1b02bbe638c499862d64c7ae02dd9fbf5f114"
    },
    "canonical_text_pin": {
      "bytes": 1090488,
      "sha256": "85a1513c7e2d758dc562a2f3892219bd2254f1aee9994144a130c053bf3a498e",
      "git_blob": "41c5574c500accd632b7fcd3003ba2aeca66da9d"
    },
    "parts": [
      {
        "order": 1,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/6ec1b02bbe638c499862d64c7ae02dd9fbf5f114.part-0001.b64.txt",
        "bytes": 262144,
        "sha256": "c29075f24031cd68f2f1ac23aaa19661d9a5a0be1f7444656fbe0049ec76572d",
        "git_blob": "b3793741e5298feb557db969c80a5f0c30205675"
      },
      {
        "order": 2,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/6ec1b02bbe638c499862d64c7ae02dd9fbf5f114.part-0002.b64.txt",
        "bytes": 262144,
        "sha256": "9c6edbf66a122dc165d334179ac4e9bc80a46681d01c94a61d93568106e1dd16",
        "git_blob": "079a5c62bd474567a03c0ef65099b4492b2522c7"
      },
      {
        "order": 3,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/6ec1b02bbe638c499862d64c7ae02dd9fbf5f114.part-0003.b64.txt",
        "bytes": 262144,
        "sha256": "4b2573c272cdd2f124c52e65a58a0f61364b5eae8abf243e26861387f5fbb31b",
        "git_blob": "751bdb06cfe7b50d72736decf5b5a678cea3ba01"
      },
      {
        "order": 4,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/6ec1b02bbe638c499862d64c7ae02dd9fbf5f114.part-0004.b64.txt",
        "bytes": 262144,
        "sha256": "fca6323fa29a81a02c0dd68abfb238f8557316dc41d2f3d16d54bdf8906db295",
        "git_blob": "16df03690e7c4b7f5dcb2ca6e2179f0bbef72608"
      },
      {
        "order": 5,
        "path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/6ec1b02bbe638c499862d64c7ae02dd9fbf5f114.part-0005.b64.txt",
        "bytes": 41912,
        "sha256": "9bb6ad75427fa19332a012eebfb527d0d8dbbb7302179afd6eba82684262eb02",
        "git_blob": "f9b6b5bc80421065f307d8744d9c24948ccd98cb"
      }
    ]
  }
}

# Fixed current-head UTF-8 aliases for five unchanged admitted M203 sources.
M203_SOURCE_CAPTURE_PIN = {"bytes":7060,"sha256":"e77c8af132af5656deaeef9b894ff65d13602cc2ab252406e8c18cf2058f85b3","git_blob":"392f16ee0a39c21d235949327fbd31c117e8bd52"}
M203_FIXED_SOURCE_TEXT = {
  "P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal": {
    "original_repository": "taco-jpg/p196-algorithm",
    "original_ref": "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
    "original_path": "research/checkpoints/direct196-5c8c/m203-original-object-routes/sources/P196/Actual196NongrowthAdjacency/Actual196OuterOneGlobal.lean.txt",
    "raw_pin": {
      "bytes": 3700,
      "sha256": "e66e4e7a630bc1c04b75a97d46e5d2015cda7763109ef114f685743d0bd9a699",
      "git_blob": "6fa560c3a352be635de2120f401c02814e53c0a3"
    },
    "current_path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/sources/P196/Actual196NongrowthAdjacency/Actual196OuterOneGlobal.lean.txt"
  },
  "P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage": {
    "original_repository": "taco-jpg/p196-algorithm",
    "original_ref": "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
    "original_path": "research/checkpoints/direct196-5c8c/m203-original-object-routes/sources/P196/Actual196NongrowthAdjacency/OuterOneThreeColumnImage.lean.txt",
    "raw_pin": {
      "bytes": 11163,
      "sha256": "c85323a84fae0f427df945076e95668e55901bbdb740be9a461bba86b924ac96",
      "git_blob": "620d88ba610cbc9ce9764e01052c09cf6321a314"
    },
    "current_path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/sources/P196/Actual196NongrowthAdjacency/OuterOneThreeColumnImage.lean.txt"
  },
  "P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond": {
    "original_repository": "taco-jpg/p196-algorithm",
    "original_ref": "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
    "original_path": "research/checkpoints/direct196-5c8c/m203-original-object-routes/sources/P196/Actual196NongrowthAdjacency/ThirteenSixFifteenLowSecond.lean.txt",
    "raw_pin": {
      "bytes": 15574,
      "sha256": "cfd4c9dd6d4749c3255b8dd450027fb7fbac743fa1af300fbf3a206e84160344",
      "git_blob": "68a72bd499b88a894703938eda7384b8eac8e39f"
    },
    "current_path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/sources/P196/Actual196NongrowthAdjacency/ThirteenSixFifteenLowSecond.lean.txt"
  },
  "P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming": {
    "original_repository": "taco-jpg/p196-algorithm",
    "original_ref": "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
    "original_path": "research/checkpoints/direct196-5c8c/m203-original-object-routes/sources/P196/Actual196NongrowthAdjacency/ThreeFourUniformIncoming.lean.txt",
    "raw_pin": {
      "bytes": 22905,
      "sha256": "853a46714028ea1883b31a59b4e6fc8c1b7ddf7f4fb01d7e5f8dd1682dd93f84",
      "git_blob": "2f118738e1a27ec3454ba6c5045d2fac310e36fd"
    },
    "current_path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/sources/P196/Actual196NongrowthAdjacency/ThreeFourUniformIncoming.lean.txt"
  },
  "P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn": {
    "original_repository": "taco-jpg/p196-algorithm",
    "original_ref": "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
    "original_path": "research/checkpoints/direct196-5c8c/m203-original-object-routes/sources/P196/Actual196NongrowthAdjacency/TwelveNineStrictReturn.lean.txt",
    "raw_pin": {
      "bytes": 11877,
      "sha256": "a19e0fd38e0c1566efcf3ba7ed99e53dce6240c0229fb82693c602990a5dcf3d",
      "git_blob": "9b37202fe4ecc8b7079cbd3245c5103b13803005"
    },
    "current_path": "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/carriers/m203/sources/P196/Actual196NongrowthAdjacency/TwelveNineStrictReturn.lean.txt"
  }
}

SELECTED_PROVIDERS = ["Actual196FiveNineEightTwoStepPredecessorCore","P196.Actual196BSecondNongrowingElevenAncestryCore","P196.Actual196BSecondNongrowingRootOneGrowingRestriction","P196.Actual196BSecondNongrowingRootOneLowFifthContinuation","P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort","P196.Actual196BSecondNongrowingRootOneLowFourStepMode","P196.Actual196BSecondNongrowingRootOneLowFourthRowShape","P196.Actual196BSecondNongrowingRootOneLowReturnObstruction","P196.Actual196BSecondNongrowingRootOneLowZeroFifthRow","P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness","P196.Actual196BSecondNongrowingRootOneThreeStepMode","P196.Actual196FourteenSourceEighteenBranch","P196.Actual196FourteenSourceEighteenModes","P196.Actual196FourteenSourceEighteenNongrowingReturn","P196.Actual196FourteenSourceEighteenOneGrowing","P196.Actual196FourteenSourceEighteenOneNongrowing","P196.Actual196FourteenSourceEighteenRestriction","P196.Actual196FourteenSourceEighteenTerminalReturn","P196.Actual196FourteenSourceEighteenZeroRestriction","P196.Actual196FourteenSourceEighteenZeroReturn","P196.Actual196FourteenSourceEighteenZeroReturnObstructions","P196.Actual196FourteenSourceEighteenZeroReturnSourceForms","P196.Actual196FourteenSourceEighteenZeroReturnStructure","P196.Actual196FourteenSourceNineReturnSlice01","P196.Actual196FourteenSourceNineReturnSlice02","P196.Actual196FourteenSourceNineReturnSlice03","P196.Actual196FourteenSourceNineReturnSlice04","P196.Actual196FourteenSourceNineReturnSlice05","P196.Actual196FourteenSourceNineReturnSlice06","P196.Actual196FourteenSourceNineReturnSlice07","P196.Actual196FourteenSourceNineReturnSlice08","P196.Actual196TwoFourteenEighteenDescent","P196.Actual196TwoFourteenOuterAncestry","P196.Actual196TwoFourteenOuterBoundary","P196.Actual196TwoFourteenOuterBoundaryDescent","P196.Actual196TwoFourteenOuterDescent","P196.Actual196TwoFourteenOuterFirstRows","P196.Actual196TwoFourteenOuterGrowingRows","P196.Actual196TwoFourteenOuterLastRows","P196.Actual196TwoFourteenOuterMiddleRows","P196.Actual196TwoFourteenOuterOneZeroCorrelation","P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext","P196.Actual196TwoFourteenOuterResiduals","P196.Agent104P620Witness.ActualPrefix","P196.Agent104P620Witness.Agent124PrefixK","P196.Agent104P620Witness.FastInverse","P196.Agent104P620Witness.FastRowsBase","P196.Agent104P620Witness.LongRowsBase","P196.Agent104P620Witness.PalindromeBridge","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.ShortBoundary","P196.Agent117P2641.Agent124CodeCert","P196.Agent117P2641.Agent124FastPred","P196.Agent117P2641.Agent124LeadOne","P196.Agent117P2641.Agent124PrefixL","P196.Agent117P2641.Agent124PrefixR","P196.Agent124ForwardInvariant.A124W3Branch","P196.Agent124ForwardInvariant.A124W3Data000","P196.Agent124ForwardInvariant.A124W3Data001","P196.Agent124ForwardInvariant.A124W3Final","P196.Agent124ForwardInvariant.A124W3Fwd000","P196.Agent124ForwardInvariant.A124W3Fwd001","P196.Agent124ForwardInvariant.A124W3Fwd002","P196.Agent124ForwardInvariant.A124W3Fwd003","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward","P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor","P196.Direct196Overflow.Boundary","P196.Direct196Overflow.DigitBoundary","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.Prefix101001Seventh","P196.Direct196Overflow.Prefix101001SeventhData","P196.Direct196Overflow.Prefix101001SeventhRows0","P196.Direct196Overflow.Prefix101001SeventhRows1","P196.Direct196Overflow.Prefix101001SeventhRows10","P196.Direct196Overflow.Prefix101001SeventhRows11","P196.Direct196Overflow.Prefix101001SeventhRows12","P196.Direct196Overflow.Prefix101001SeventhRows13","P196.Direct196Overflow.Prefix101001SeventhRows14","P196.Direct196Overflow.Prefix101001SeventhRows15","P196.Direct196Overflow.Prefix101001SeventhRows2","P196.Direct196Overflow.Prefix101001SeventhRows3","P196.Direct196Overflow.Prefix101001SeventhRows4","P196.Direct196Overflow.Prefix101001SeventhRows5","P196.Direct196Overflow.Prefix101001SeventhRows6","P196.Direct196Overflow.Prefix101001SeventhRows7","P196.Direct196Overflow.Prefix101001SeventhRows8","P196.Direct196Overflow.Prefix101001SeventhRows9","P196.Direct196Overflow.Prefix101001SeventhShort","P196.Direct196Overflow.Prefix101001SeventhShortBase","P196.Direct196Overflow.Prefix101001SeventhShortSlices0","P196.Direct196Overflow.Prefix101001SeventhShortSlices1","P196.Direct196Overflow.Prefix101001SeventhShortSlices2","P196.Direct196Overflow.Prefix101001SeventhShortSlices3","P196.Direct196Overflow.Prefix101001SeventhShortSlices4","P196.Direct196Overflow.Prefix101001SeventhShortSlices5","P196.Direct196Overflow.Prefix101001SeventhShortSlices6","P196.Direct196Overflow.Prefix101001SeventhShortSlices7","P196.Direct196Overflow.Prefix101001SeventhShortSlices8","P196.Direct196Overflow.Prefix101001SeventhShortSlices9","P196.Direct196Overflow.Prefix10101Sixth","P196.Direct196Overflow.Prefix10101SixthData","P196.Direct196Overflow.Prefix10101SixthRows0","P196.Direct196Overflow.Prefix10101SixthRows1","P196.Direct196Overflow.Prefix10101SixthRows2","P196.Direct196Overflow.Prefix10101SixthRows3","P196.Direct196Overflow.Prefix10101SixthShort","P196.Direct196Overflow.Prefix1011Fifth","P196.Direct196Overflow.Prefix1100Sixth","P196.Direct196Overflow.Prefix11011","P196.Direct196Overflow.SeventhBoundary","P196.Direct196Overflow.SixthBoundary","P196.Direct196Overflow.ZeroGap196","P196.Direct196Overflow.ZeroGap196Strong","P196.Direct196Overflow.ZeroGapA","P196.Direct196Overflow.ZeroGapAActual","P196.Direct196Overflow.ZeroGapAImageWidth","P196.Direct196Overflow.ZeroGapASecond","P196.Direct196Overflow.ZeroGapASecondActual","P196.Direct196Overflow.ZeroGapAWhole","P196.Direct196Overflow.ZeroGapB","P196.Direct196Overflow.ZeroGapBActual","P196.Direct196Overflow.ZeroGapBImageWidth","P196.Direct196Overflow.ZeroGapBWhole","P196.Direct196Overflow.ZeroGapCoverage","P196.Foundations.LychrelDigitSums"]
TARGETS = json.loads("[{\"module\":\"Actual196FiveNineEightEarlierHeadRefinementCore\",\"source_pin\":[261717,\"40eb671c432d0184ba217a86df2d370fd9688e939a20a88fb58efafd35031a7c\"],\"source_git_sha1\":\"2b3d37dc742fbd689bbbd9bbf7d46298a726ec42\",\"source_imports\":[\"Actual196FiveNineEightTwoStepPredecessorCore\"],\"source_commands\":[\"#check P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_eleven_seven_seven_two_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_eleven_seven_seven_two_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_five_nine_eight_same_earlier_head_restriction\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_five_nine_eight_same_earlier_head_restriction\",\"#check P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_five_nine_eight_same_exact_earlier_prefix\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_five_nine_eight_same_exact_earlier_prefix\",\"#check P196.Direct196Nongrowth.FiveNineEightOneSixColumnAncestry.actual_five_nine_eight_one_same_six_column_ancestry\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightOneSixColumnAncestry.actual_five_nine_eight_one_same_six_column_ancestry\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_eleven_seven_sixteen_eleven_four_seventeen_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_eleven_seven_sixteen_eleven_four_seventeen_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_eleven_seven_sixteen_eleven_four_six_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_eleven_seven_sixteen_eleven_four_six_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_five_nine_eight_same_high_eleven_six_exclusions\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_five_nine_eight_same_high_eleven_six_exclusions\",\"#check P196.Direct196Nongrowth.ScheduledActualPrefixes.actual_scheduled_six_prefix_history\",\"#print axioms P196.Direct196Nongrowth.ScheduledActualPrefixes.actual_scheduled_six_prefix_history\",\"#check P196.Direct196Nongrowth.ScheduledActualPrefixes.actual_scheduled_six_prefix_nonempty\",\"#print axioms P196.Direct196Nongrowth.ScheduledActualPrefixes.actual_scheduled_six_prefix_nonempty\",\"#check P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusion.actual_one_eight_nine_three_five_high_sixth_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusion.actual_one_eight_nine_three_five_high_sixth_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusion.actual_five_nine_eight_same_zero_branch\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusion.actual_five_nine_eight_same_zero_branch\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_six_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_six_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_fifteen_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_fifteen_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_six_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_six_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_fifteen_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_fifteen_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_four_fifteen_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_four_fifteen_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_six_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_six_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_fifteen_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_fifteen_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_eight_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_eight_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_seventeen_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_seventeen_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_eight_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_eight_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_four_eight_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_four_eight_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_eight_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_eight_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_seventeen_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_seventeen_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_five_nine_eight_same_high_eleven_unique_six\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_five_nine_eight_same_high_eleven_unique_six\",\"#check P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusion.actual_eleven_seven_sixteen_two_six_prefixes_impossible\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusion.actual_eleven_seven_sixteen_two_six_prefixes_impossible\",\"#check P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusion.actual_five_nine_eight_same_third_two_exclusion\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusion.actual_five_nine_eight_same_third_two_exclusion\",\"#check P196.Direct196Nongrowth.FiveNineEightUniqueEarlierSix.actual_five_nine_eight_same_unique_earlier_six\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightUniqueEarlierSix.actual_five_nine_eight_same_unique_earlier_six\",\"#check P196.Direct196Nongrowth.FiveNineEightSeventhColumnRestriction.actual_five_nine_eight_same_seventh_column_restriction\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightSeventhColumnRestriction.actual_five_nine_eight_same_seventh_column_restriction\"],\"source_queries\":[[\"check\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_eleven_seven_seven_two_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_eleven_seven_seven_two_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_five_nine_eight_same_earlier_head_restriction\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_five_nine_eight_same_earlier_head_restriction\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_five_nine_eight_same_exact_earlier_prefix\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement.actual_five_nine_eight_same_exact_earlier_prefix\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightOneSixColumnAncestry.actual_five_nine_eight_one_same_six_column_ancestry\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightOneSixColumnAncestry.actual_five_nine_eight_one_same_six_column_ancestry\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_eleven_seven_sixteen_eleven_four_seventeen_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_eleven_seven_sixteen_eleven_four_seventeen_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_eleven_seven_sixteen_eleven_four_six_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_eleven_seven_sixteen_eleven_four_six_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_five_nine_eight_same_high_eleven_six_exclusions\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions.actual_five_nine_eight_same_high_eleven_six_exclusions\"],[\"check\",\"P196.Direct196Nongrowth.ScheduledActualPrefixes.actual_scheduled_six_prefix_history\"],[\"axioms\",\"P196.Direct196Nongrowth.ScheduledActualPrefixes.actual_scheduled_six_prefix_history\"],[\"check\",\"P196.Direct196Nongrowth.ScheduledActualPrefixes.actual_scheduled_six_prefix_nonempty\"],[\"axioms\",\"P196.Direct196Nongrowth.ScheduledActualPrefixes.actual_scheduled_six_prefix_nonempty\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusion.actual_one_eight_nine_three_five_high_sixth_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusion.actual_one_eight_nine_three_five_high_sixth_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusion.actual_five_nine_eight_same_zero_branch\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusion.actual_five_nine_eight_same_zero_branch\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_six_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_six_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_fifteen_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_fifteen_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_six_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_six_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_fifteen_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_fifteen_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_four_fifteen_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_four_fifteen_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_six_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_six_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_fifteen_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_fifteen_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_eight_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_eight_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_seventeen_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_four_seventeen_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_eight_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_seven_eleven_thirteen_eight_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_four_eight_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_four_eight_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_eight_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_eight_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_seventeen_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_eleven_seven_sixteen_eleven_thirteen_seventeen_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_five_nine_eight_same_high_eleven_unique_six\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSix.actual_five_nine_eight_same_high_eleven_unique_six\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusion.actual_eleven_seven_sixteen_two_six_prefixes_impossible\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusion.actual_eleven_seven_sixteen_two_six_prefixes_impossible\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusion.actual_five_nine_eight_same_third_two_exclusion\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusion.actual_five_nine_eight_same_third_two_exclusion\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightUniqueEarlierSix.actual_five_nine_eight_same_unique_earlier_six\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightUniqueEarlierSix.actual_five_nine_eight_same_unique_earlier_six\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightSeventhColumnRestriction.actual_five_nine_eight_same_seventh_column_restriction\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightSeventhColumnRestriction.actual_five_nine_eight_same_seventh_column_restriction\"]],\"source_relative_path\":\"Actual196FiveNineEightEarlierHeadRefinementCore.lean\",\"source_archive_path\":\"source/Actual196FiveNineEightEarlierHeadRefinementCore.lean.txt\",\"audit_pin\":[61129,\"93481639c887047cc5aef303b3dddb5e15ef1b545344e6a5419423f220ca41b2\"],\"audit_git_sha1\":\"0fb00616630eeaa96ca3e650ba3c37c126044775\",\"audit_imports\":[\"Actual196FiveNineEightEarlierHeadRefinementCore\"],\"audit_commands\":[\"#check P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_eleven_seven_seven_two_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_eleven_seven_seven_two_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_five_nine_eight_same_earlier_head_restriction_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_five_nine_eight_same_earlier_head_restriction_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_five_nine_eight_same_exact_earlier_prefix_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_five_nine_eight_same_exact_earlier_prefix_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightOneSixColumnAncestryLiteralAudit.actual_five_nine_eight_one_same_six_column_ancestry_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightOneSixColumnAncestryLiteralAudit.actual_five_nine_eight_one_same_six_column_ancestry_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_eleven_seven_sixteen_eleven_four_seventeen_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_eleven_seven_sixteen_eleven_four_seventeen_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_eleven_seven_sixteen_eleven_four_six_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_eleven_seven_sixteen_eleven_four_six_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_five_nine_eight_same_high_eleven_six_exclusions_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_five_nine_eight_same_high_eleven_six_exclusions_literal\",\"#check P196.Direct196Nongrowth.ScheduledActualPrefixesLiteralAudit.actual_scheduled_six_prefix_history_literal\",\"#print axioms P196.Direct196Nongrowth.ScheduledActualPrefixesLiteralAudit.actual_scheduled_six_prefix_history_literal\",\"#check P196.Direct196Nongrowth.ScheduledActualPrefixesLiteralAudit.actual_scheduled_six_prefix_nonempty_literal\",\"#print axioms P196.Direct196Nongrowth.ScheduledActualPrefixesLiteralAudit.actual_scheduled_six_prefix_nonempty_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusionLiteralAudit.actual_one_eight_nine_three_five_high_sixth_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusionLiteralAudit.actual_one_eight_nine_three_five_high_sixth_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusionLiteralAudit.actual_five_nine_eight_same_zero_branch_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusionLiteralAudit.actual_five_nine_eight_same_zero_branch_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_six_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_six_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_fifteen_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_fifteen_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_six_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_six_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_fifteen_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_fifteen_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_four_fifteen_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_four_fifteen_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_six_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_six_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_fifteen_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_fifteen_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_eight_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_eight_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_seventeen_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_seventeen_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_eight_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_eight_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_four_eight_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_four_eight_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_eight_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_eight_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_seventeen_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_seventeen_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_five_nine_eight_same_high_eleven_unique_six_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_five_nine_eight_same_high_eleven_unique_six_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusionLiteralAudit.actual_eleven_seven_sixteen_two_six_prefixes_impossible_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusionLiteralAudit.actual_eleven_seven_sixteen_two_six_prefixes_impossible_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusionLiteralAudit.actual_five_nine_eight_same_third_two_exclusion_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusionLiteralAudit.actual_five_nine_eight_same_third_two_exclusion_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightUniqueEarlierSixLiteralAudit.actual_five_nine_eight_same_unique_earlier_six_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightUniqueEarlierSixLiteralAudit.actual_five_nine_eight_same_unique_earlier_six_literal\",\"#check P196.Direct196Nongrowth.FiveNineEightSeventhColumnRestrictionLiteralAudit.actual_five_nine_eight_same_seventh_column_restriction_literal\",\"#print axioms P196.Direct196Nongrowth.FiveNineEightSeventhColumnRestrictionLiteralAudit.actual_five_nine_eight_same_seventh_column_restriction_literal\"],\"audit_queries\":[[\"check\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_eleven_seven_seven_two_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_eleven_seven_seven_two_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_five_nine_eight_same_earlier_head_restriction_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_five_nine_eight_same_earlier_head_restriction_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_five_nine_eight_same_exact_earlier_prefix_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinementLiteralAudit.actual_five_nine_eight_same_exact_earlier_prefix_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightOneSixColumnAncestryLiteralAudit.actual_five_nine_eight_one_same_six_column_ancestry_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightOneSixColumnAncestryLiteralAudit.actual_five_nine_eight_one_same_six_column_ancestry_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_eleven_seven_sixteen_eleven_four_seventeen_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_eleven_seven_sixteen_eleven_four_seventeen_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_eleven_seven_sixteen_eleven_four_six_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_eleven_seven_sixteen_eleven_four_six_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_five_nine_eight_same_high_eleven_six_exclusions_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusionsLiteralAudit.actual_five_nine_eight_same_high_eleven_six_exclusions_literal\"],[\"check\",\"P196.Direct196Nongrowth.ScheduledActualPrefixesLiteralAudit.actual_scheduled_six_prefix_history_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.ScheduledActualPrefixesLiteralAudit.actual_scheduled_six_prefix_history_literal\"],[\"check\",\"P196.Direct196Nongrowth.ScheduledActualPrefixesLiteralAudit.actual_scheduled_six_prefix_nonempty_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.ScheduledActualPrefixesLiteralAudit.actual_scheduled_six_prefix_nonempty_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusionLiteralAudit.actual_one_eight_nine_three_five_high_sixth_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusionLiteralAudit.actual_one_eight_nine_three_five_high_sixth_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusionLiteralAudit.actual_five_nine_eight_same_zero_branch_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightOneScheduledExclusionLiteralAudit.actual_five_nine_eight_same_zero_branch_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_six_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_six_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_fifteen_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_fifteen_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_six_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_six_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_fifteen_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_fifteen_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_four_fifteen_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_four_fifteen_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_six_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_six_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_fifteen_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_fifteen_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_eight_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_eight_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_seventeen_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_four_seventeen_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_eight_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_seven_eleven_thirteen_eight_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_four_eight_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_four_eight_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_eight_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_eight_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_seventeen_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_eleven_seven_sixteen_eleven_thirteen_seventeen_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_five_nine_eight_same_high_eleven_unique_six_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightHighElevenUniqueSixLiteralAudit.actual_five_nine_eight_same_high_eleven_unique_six_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusionLiteralAudit.actual_eleven_seven_sixteen_two_six_prefixes_impossible_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusionLiteralAudit.actual_eleven_seven_sixteen_two_six_prefixes_impossible_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusionLiteralAudit.actual_five_nine_eight_same_third_two_exclusion_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightThirdTwoSixPrefixExclusionLiteralAudit.actual_five_nine_eight_same_third_two_exclusion_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightUniqueEarlierSixLiteralAudit.actual_five_nine_eight_same_unique_earlier_six_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightUniqueEarlierSixLiteralAudit.actual_five_nine_eight_same_unique_earlier_six_literal\"],[\"check\",\"P196.Direct196Nongrowth.FiveNineEightSeventhColumnRestrictionLiteralAudit.actual_five_nine_eight_same_seventh_column_restriction_literal\"],[\"axioms\",\"P196.Direct196Nongrowth.FiveNineEightSeventhColumnRestrictionLiteralAudit.actual_five_nine_eight_same_seventh_column_restriction_literal\"]],\"audit_relative_path\":\"Actual196FiveNineEightEarlierHeadRefinementCoreLiteralAudit.lean\",\"audit_archive_path\":\"source/Actual196FiveNineEightEarlierHeadRefinementCoreLiteralAudit.lean.txt\",\"literal_declarations\":29,\"public_theorem_declarations\":29,\"predicate_declarations\":3,\"object_relative_path\":\"Actual196FiveNineEightEarlierHeadRefinementCore.olean\",\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"full_literal_audit\"],\"required_leaf_stage_count\":3,\"source_review_blob\":\"5aba5dedb3c0059d6da1ece5310b4d22d7eaa9e8\",\"source_review_scope\":\"Genuine focused 30/8 two-helper proof repair review; complete29 public/full interfaces and58+58 ordered queries unchanged. Prior33/12 composition review retained without rerun.\",\"source_plan_git_sha1\":\"d1fc8bdf24e935a30025ef2bca163a204297ffc6\",\"source_status\":\"GENUINE_COMPLETE29_PROOF_REPAIR01_SOURCE_ONLY_NATIVE_PENDING\",\"provider_scope\":{\"accepted\":127,\"pending\":0,\"targets\":1,\"nodes\":128,\"provider_project_edges\":198,\"total_project_edges\":199,\"standard_runtime_roots\":[\"Lean.PrivateName\",\"Std\"],\"provider_execution_permitted\":false},\"enabled\":false,\"activation_authority\":\"NONE_DISABLED_DESCRIPTOR_ONLY\",\"source_path\":\"Actual196FiveNineEightEarlierHeadRefinementCore.lean\",\"audit_path\":\"Actual196FiveNineEightEarlierHeadRefinementCoreLiteralAudit.lean\",\"source_publication\":\"4e09df0771a90e856625368d53af9fdabcbd6d4a\",\"source_review_publication\":\"6122e3da5a9b1cf8619c6f47b5636eabc294ad43\",\"source_review_path\":\"research/checkpoints/actual196-seventh-composition-proof-repair01-source/CURRENT_SOURCE_REVIEW.json\",\"source_origin\":{\"publication\":\"4e09df0771a90e856625368d53af9fdabcbd6d4a\",\"path\":\"research/checkpoints/actual196-seventh-composition-proof-repair01-source/source/Module.lean.txt\"},\"full_literal_audit_origin\":{\"publication\":\"4e09df0771a90e856625368d53af9fdabcbd6d4a\",\"path\":\"research/checkpoints/actual196-seventh-composition-proof-repair01-source/source/ModuleLiteralAudit.lean.txt\"}}]")
STANDARD_PINS = (298950, "3ed3dbdaa60c313d25c44331f1cb4bb492d0053ae7ec79406fa106b2e7bae124")
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_REF = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIMITS = {"memory_bytes": 8 * 1024**3, "cpu_seconds": 600,
          "wall_seconds": 600, "stack_bytes": 64 * 1024**2,
          "output_file_bytes": 64 * 1024**2,
          "tooling_file_bytes": 512 * 1024**2, "cpu_count": 1}
RUNNER_BUDGET_NS = 750 * 10**9
FINAL_RESERVE_NS = 30 * 10**9
CHUNK = 1024 * 1024

class VerificationError(RuntimeError):
    pass

class StoppedBySignal(VerificationError):
    pass

def require(ok, message):
    if not ok:
        raise VerificationError(message)

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def fingerprint(path):
    require(path.is_file() and not path.is_symlink(), "Expected regular file: " + str(path))
    before = path.stat()
    h = hashlib.sha256()
    count = 0
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(CHUNK), b""):
            h.update(chunk)
            count += len(chunk)
    after = path.stat()
    require((before.st_size, before.st_mtime_ns, before.st_ino) ==
            (after.st_size, after.st_mtime_ns, after.st_ino), "File changed during read")
    return {"bytes": count, "sha256": h.hexdigest(),
            "permissions": stat.S_IMODE(after.st_mode)}

def bind_raw(raw, pin, label):
    require(len(raw) == pin[0] and sha_bytes(raw) == pin[1], "Wrong exact bytes: " + label)

def bind_file(path, pin):
    got = fingerprint(path)
    require((got["bytes"], got["sha256"]) == pin, "Wrong file: " + str(path))
    return got

def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    temporary = path.with_name(path.name + ".partial")
    with temporary.open("wb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.replace(temporary, path)

def exact_write(path, raw, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.chmod(path, mode)

def unique_json(raw):
    def hook(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=hook)

def seconds(ns):
    return format(Decimal(ns) / Decimal(10**9), ".9f")

def safe_member(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts, "Unsafe archive member")
    return p

def git_blob_sha1(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()

def module_path(name, suffix):
    require(isinstance(name, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name),
            "Unsafe module identity")
    return Path(*name.split(".")).with_suffix(suffix)

def bind_identity(raw, pin, label):
    require(isinstance(pin, dict) and type(pin.get("bytes")) is int and pin["bytes"] > 0,
            "Invalid exact byte identity: " + label)
    bind_raw(raw, (pin["bytes"], pin["sha256"]), label)
    require(git_blob_sha1(raw) == pin["git_blob"], "Exact Git blob mismatch: " + label)
    return raw

def core_pin(pin):
    return {key: pin[key] for key in ("bytes", "sha256", "git_blob")}

def validate_closed_manifest(closure, custody):
    require(closure["repository"] == REPOSITORY and closure["provider_count"] == 127,
            "Wrong exact127 transport")
    require(closure["module"] == TARGETS[0]["module"] and len(TARGETS) == 1,
            "Changed target module")
    require(custody["accepted_provider_count"] == 127 and custody["pending_provider_count"] == 0,
            "Selected accepted-provider authority changed")
    require(custody["node_count"] == 128 and custody["standard_runtime_roots"] == ["Lean.PrivateName", "Std"],
            "Changed selected graph or standard roots")
    providers = custody["providers"]
    require(isinstance(providers, dict) and len(providers) == 127 and
            set(providers) == set(SELECTED_PROVIDERS), "Selected127 provider set changed")
    rows = closure["rows"]
    require(isinstance(rows, list) and len(rows) == 127 and
            len({r["module"] for r in rows}) == 127, "Repeated or missing provider row")
    indexed = {r["module"]: r for r in rows}
    require(set(indexed) == set(providers), "Transport broadens or omits accepted providers")
    physical = closure["physical_git_inputs"]
    require(isinstance(physical, list) and len(physical) == 99 and
            len({p["pin"]["git_blob"] for p in physical}) == 99,
            "Physical carrier aliases differ from selected99")
    physical_pins = {p["pin"]["git_blob"]: core_pin(p["pin"]) for p in physical}
    for carrier in physical:
        pin = carrier["pin"]
        require(type(pin["bytes"]) is int and 0 < pin["bytes"] <= 16 * CHUNK and
                re.fullmatch(r"[a-f0-9]{64}", pin["sha256"]) and
                re.fullmatch(r"[a-f0-9]{40}", pin["git_blob"]), "Invalid physical carrier pin")
    def carrier_pin(pin):
        require(physical_pins.get(pin["git_blob"]) == core_pin(pin),
                "Unselected physical Git carrier")
    def transport(route, pin):
        kind = route["kind"]
        if kind == "git_utf8_blob":
            carrier_pin(route["physical"])
            require(core_pin(route["physical"]) == core_pin(pin), "Wrong direct source carrier")
        elif kind == "ordinary_git_file":
            require(route["repository"] == REPOSITORY and
                    route["ref"] == "01d0d35da774b830313f7a4b0f15cb5c2c220a06",
                    "Wrong original M203 custody")
            safe_member(route["path"])
            require(route["path"].startswith("research/checkpoints/direct196-5c8c/m203-original-object-routes/"),
                    "M203 path escaped original exact subtree")
            require(core_pin(route["raw_pin"]) == core_pin(pin), "M203 raw identity changed")
        elif kind == "actions_artifact_member":
            require(route["archive"] == "original334_actions", "Unselected Actions archive")
            safe_member(route["member"])
            require(core_pin(route["raw_pin"]) == core_pin(pin), "Original334 member identity changed")
        elif kind == "accepted_zip_member":
            require(route["archive"] in ("349", "1018"), "Unselected accepted ZIP")
            safe_member(route["member"])
            require(core_pin(route["raw_pin"]) == core_pin(pin), "Accepted ZIP member identity changed")
        elif kind == "historical_encoded_object":
            require(route["codec"] in ("base64-gzip", "concat-base64-gzip",
                                      "json-zlib-base64-file", "json-zlib-base64-payload",
                                      "concat-base64"),
                    "Unsupported original encoding")
            require(isinstance(route["physical"], list) and 1 <= len(route["physical"]) <= 128,
                    "Invalid historical carrier sequence")
            for part in route["physical"]:
                carrier_pin(part)
            require(core_pin(route["raw_pin"]) == core_pin(pin), "Historical object identity changed")
        else:
            raise VerificationError("Unselected transport kind")
    for module, row in indexed.items():
        accepted = providers[module]
        require(row["selected_record"] == accepted, "Literal selected provider record changed: " + module)
        require(row["imports"] == accepted["imports"], "Provider imports changed: " + module)
        for kind, suffix in (("source", ".lean"), ("object", ".olean")):
            pin = row["raw_" + kind]
            require(core_pin(pin) == core_pin(accepted[kind]) and
                    type(pin["bytes"]) is int and 0 < pin["bytes"] <= LIMITS["output_file_bytes"],
                    "Selected provider identity changed: " + module)
            require(str(module_path(module, suffix)) in row["destination"][kind] and
                    row["destination"][kind].endswith(str(module_path(module, suffix))),
                    "Provider destination does not preserve full module path")
            transport(row[kind + "_transport"], pin)
        require(isinstance(row["original_authority"], dict) and row["original_authority"],
                "Missing retained original authority")
    require(closure["categories"] == {"original334_actions": 83, "historical_physical_carriers": 44,
            "individual_accepted_archives": 0, "m203_ordinary_git_files": 0},
            "Transport category totals changed")
    original = closure["archives"]["original334_actions"]
    require(original["repository"] == REPOSITORY and original["artifact_id"] == 17973092001 and
            original["run_id"] == 52100455722 and original["run_attempt"] == 1 and
            original["job_id"] == 161099927304 and original["bytes"] == 472674181 and
            original["sha256"] == "37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc" and
            original["archive_get_url"] == "https://api.github.com/repos/" + REPOSITORY +
            "/actions/artifacts/17973092001/zip", "Wrong original334 archive")
    require(set(closure["archives"]) == {"original334_actions"},
            "Unused or unselected accepted archive in current EarlierHead closure")
    for key in ():
        archive = closure["archives"][key]
        require(archive["archive"]["bytes"] <= 4 * CHUNK and
                1 <= len(archive["parts"]) <= 16, "Accepted ZIP exceeds exact bounds")
        for part in archive["parts"]:
            carrier_pin(part["pin"])
    graph = custody["graph"]
    target = TARGETS[0]["module"]
    require(set(graph) == set(providers) | {target} and
            graph[target] == TARGETS[0]["source_imports"], "Changed target graph")
    order = custody["topological_order"]
    require(len(order) == 128 and len(set(order)) == 128 and set(order) == set(graph),
            "Invalid selected topological order")
    positions = {name: index for index, name in enumerate(order)}
    for module, deps in graph.items():
        require(deps == (TARGETS[0]["source_imports"] if module == target else providers[module]["imports"]),
                "Graph differs from literal import record")
        require(all(dep in ("Lean.PrivateName", "Std") or (dep in positions and positions[dep] < positions[module])
                    for dep in deps), "Graph is cyclic or has an unresolved import")
    visited = set()
    def visit(module):
        if module in ("Lean.PrivateName", "Std") or module in visited:
            return
        require(module in graph, "Missing transitive dependency")
        visited.add(module)
        for dep in graph[module]:
            visit(dep)
    visit(target)
    require(visited == set(graph), "Unused or missing selected provider")
    require(closure["topological_order"] == [m for m in order if m != target],
            "Transport restoration order differs from selected graph")
    require(custody["target"]["source"]["git_blob"] == TARGETS[0]["source_git_sha1"] and
            custody["target"]["audit"]["git_blob"] == TARGETS[0]["audit_git_sha1"],
            "Selected target source or full audit changed")
    return indexed

def parse_queries(raw, expected):
    text = raw.decode("utf-8", errors="strict")
    require("\x00" not in text, "NUL in Lean output")
    require(not re.search(r"(?m)^.*\b(?:error|warning):", text),
            "Unexpected Lean diagnostic in successful query stage")
    expected = [tuple(item) for item in expected]
    aliases = {}
    for _, full in expected:
        for alias in (full, full.rsplit(".", 1)[-1]):
            require(alias not in aliases or aliases[alias] == full, "Ambiguous expected query spelling")
            aliases[alias] = full
    def canonical(name):
        return aliases.get(name, name)
    events = []
    ax = re.compile(r"(?m)^'([A-Za-z0-9_.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$")
    for match in ax.finditer(text):
        values = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        require(set(values) <= ALLOWED_AXIOMS, "Unapproved axiom in actual output")
        events.append({"kind": "axioms", "name": canonical(match.group(1)),
                       "axioms": values, "start": match.start(), "end": match.end()})
    check_names = []
    for kind, full in expected:
        if kind == "check":
            check_names.extend((full, full.rsplit(".", 1)[-1]))
    if check_names:
        check = re.compile(r"(?m)^(" + "|".join(re.escape(x) for x in sorted(set(check_names), key=len, reverse=True)) + r")(?=\s|:|\()")
        for match in check.finditer(text):
            events.append({"kind": "check", "name": canonical(match.group(1)),
                           "start": match.start(), "end": match.end()})
    events.sort(key=lambda row: row["start"])
    observed = [(row["kind"], row["name"]) for row in events]
    require(observed == expected, "Ordered full-query output mismatch: " + repr(observed))
    for index, row in enumerate(events):
        if row["kind"] == "check":
            end = events[index + 1]["start"] if index + 1 < len(events) else len(text)
            body = text[row["start"]:end].strip()
            require(":" in body and len(body) > len(row["name"].rsplit(".", 1)[-1]),
                    "Incomplete #check output")
            row["complete_type_output"] = body
    return {"status": "PASS_ALL_ORDERED_QUERIES", "events": events,
            "expected_output_count": len(expected),
            "raw_log_bytes": len(raw), "raw_log_sha256": sha_bytes(raw)}

class Run:
    def __init__(self, root, activation, bootstrap, closure, custody):
        self.root, self.evidence = root, root / "evidence"
        self.work = root / "work"
        self.work.mkdir(exist_ok=False)
        self.start_ns = bootstrap["started_monotonic_ns"]
        require(isinstance(self.start_ns, int) and self.start_ns <= time.monotonic_ns(),
                "Invalid bootstrap monotonic origin")
        self.activation, self.closure, self.custody = activation, closure, custody
        self.expected_providers = validate_closed_manifest(closure, custody)
        self.provider_paths, self.source_paths, self.runtime_records = [], [], []
        self.active_pid = None
        self.allowed_cpus = sorted(os.sched_getaffinity(0))
        require(self.allowed_cpus, "No allowed CPU")
        self.cpu = self.allowed_cpus[0]
        self.report = {
            "schema": "p196-actual196-exact-earlier-prefix-native-result-v1", "status": "RUNNING",
            "target_order": [row["module"] for row in TARGETS],
            "modules": [{"module": row["module"], "status": "UNRUN", "accepted": False,
                         "source_query_count": len(row["source_queries"]),
                         "full_audit_query_count": len(row["audit_queries"]),
                         "full_literal_declarations": row["literal_declarations"]}
                        for row in TARGETS],
            "component_verified_prefix": [], "accepted_modules": [],
            "canonical_pool_admission": False,
            "github": {k: os.environ.get(k) for k in
                       ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF_NAME",
                        "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_ACTOR", "GITHUB_ACTOR_ID",
                        "GITHUB_TRIGGERING_ACTOR", "GITHUB_REPOSITORY_ID", "GITHUB_WORKFLOW_SHA")},
            "activation_id": activation["activation_id"], "owner_authorization": activation["owner_authorization"],
            "prior_accounting": activation["prior_accounting"],
            "closed_manifest_pin": activation["closed_manifest_pin"],
            "limits": LIMITS, "job_timeout_minutes": 14,
            "runner_budget_seconds": 750, "finalization_reserve_seconds": 30,
            "allowed_cpu_list_before": self.allowed_cpus, "selected_cpu": self.cpu,
            "stages": [], "downloads": [], "restored_accepted_objects": [],
            "provider_mode": "EXACT_ACCEPTED_SOURCE_AND_OBJECT_BYTES_ONLY",
            "provider_reconstruction_attempts": 0,
            "provider_verification_is_repeated": False,
            "provider_mathematical_credit": 0,
            "historical_engine_target": "P196.Direct196Overflow.BThreeFourTenSaturated",
            "historical_engine_original6697_status": "FAILED_PRESERVED_EMPTYLOG_TIMEOUT",
            "historical_engine_original30107_status": "UNKNOWN_NOT_REPEATED",
            "selected_target_original_status": activation["prior_accounting"]["selected_target_status"],
            "unknown_historical_remainder": "UNQUANTIFIED",
            "runner_started_unix_ns": time.time_ns()}
        self.save()

    def save(self):
        rows = self.report["stages"]
        self.report["controlled_subprocesses_started"] = sum(bool(r.get("started")) for r in rows)
        self.report["p196_verification_subprocesses_started"] = sum(
            bool(r.get("started")) and r["role"] in ("provider", "leaf") for r in rows)
        self.report["accepted_provider_stage_reruns_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" for r in rows)
        self.report["accepted_source_recompilations_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" and r["kind"] == "compile" for r in rows)
        self.report["accepted_provider_replays_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" and r["kind"] == "default_replay" for r in rows)
        self.report["process_count_scope"] = "Direct controlled subprocesses only; no historical or descendant process count inferred"
        self.report["current_runner_charge_ns"] = time.monotonic_ns() - self.start_ns
        self.report["current_runner_charge_seconds"] = seconds(self.report["current_runner_charge_ns"])
        self.report["charge_scope"] = "From bootstrap monotonic start to this observation; final JSON write and artifact upload excluded"
        prior = self.activation["prior_accounting"]
        self.report["prior_consumed_seconds"] = None
        self.report["all_research_seconds"] = None
        self.report["selected_known_lower_bound_seconds"] = format(
            Decimal(prior["selected_known_lower_bound_seconds"]) +
            Decimal(self.report["current_runner_charge_ns"]) / Decimal(10**9), "f")
        atomic_json(self.evidence / "LEAN_VERIFICATION.json", self.report)

    def remaining(self):
        return self.start_ns + RUNNER_BUDGET_NS - time.monotonic_ns()

    def check_authorization_deadline(self):
        require(int(time.time() * 1000) < self.activation["owner_authorization"]["expires_at_ms"],
                "Repository authorization expired before subprocess launch")

    def download(self, url, destination, max_bytes):
        require(url.startswith(("https://raw.githubusercontent.com/",
                                "https://github.com/leanprover/",
                                "https://codeload.github.com/leanprover/")),
                "Unexpected download origin")
        require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9, "No setup time remains")
        destination.parent.mkdir(parents=True, exist_ok=True)
        begin, wall = time.monotonic_ns(), time.time_ns()
        row = {"url": url, "destination": str(destination),
               "started_unix_ns": wall, "status": "INCOMPLETE",
               "open_attempts": []}
        self.report["downloads"].append(row)
        budget = self.report.setdefault("transport_rate_limit", {
            "policy": "HTTP429_RETRY_AFTER_BOUNDED_SAME_ORIGIN_V1",
            "maximum_retries": 2, "maximum_reserved_wait_ns": 90 * 10**9,
            "retries_started": 0, "reserved_wait_ns": 0, "actual_wait_ns": 0})
        try:
            while True:
                self.check_authorization_deadline()
                require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9,
                        "No setup time remains before download")
                timeout = max(1, min(60, int((self.remaining() - FINAL_RESERVE_NS) / 10**9)))
                request = urllib.request.Request(url, headers={"User-Agent": "P196-pinned-public-verification"})
                attempt = {"ordinal": len(row["open_attempts"]) + 1,
                           "started_unix_ns": time.time_ns(), "status": "OPENING"}
                row["open_attempts"].append(attempt)
                self.save()
                try:
                    response = urllib.request.urlopen(request, timeout=timeout)
                except urllib.error.HTTPError as error:
                    attempt.update({"status": "HTTP_ERROR", "http_status": error.code,
                                    "ended_unix_ns": time.time_ns()})
                    retry_after = error.headers.get("Retry-After") if error.headers is not None else None
                    attempt["retry_after"] = retry_after
                    error.close()
                    if error.code != 429 or budget["retries_started"] >= budget["maximum_retries"]:
                        raise
                    delay_seconds = 30 * (2 ** budget["retries_started"])
                    if retry_after is not None:
                        if re.fullmatch(r"[0-9]+", retry_after.strip()):
                            delay_seconds = max(delay_seconds, int(retry_after.strip()))
                            attempt["retry_after_parse"] = "DELTA_SECONDS"
                        else:
                            try:
                                date = email.utils.parsedate_to_datetime(retry_after)
                                if date.tzinfo is None:
                                    raise ValueError("Retry-After HTTP date lacks a timezone")
                                delay_seconds = max(delay_seconds, int(max(0.0, date.timestamp() - time.time())) + 1)
                                attempt["retry_after_parse"] = "HTTP_DATE_ROUNDED_UP"
                            except (TypeError, ValueError, OverflowError):
                                attempt["retry_after_parse"] = "INVALID_HEADER_FALLBACK_BACKOFF"
                    delay_ns = delay_seconds * 10**9
                    if (budget["reserved_wait_ns"] + delay_ns > budget["maximum_reserved_wait_ns"] or
                            self.remaining() <= FINAL_RESERVE_NS + delay_ns + 5 * 10**9):
                        attempt["retry_disposition"] = "NO_RETRY_INSUFFICIENT_CUMULATIVE_BUDGET"
                        raise
                    budget["retries_started"] += 1
                    budget["reserved_wait_ns"] += delay_ns
                    attempt["retry_disposition"] = "WAIT_THEN_SAME_URL_SAME_HEADERS"
                    attempt["reserved_delay_ns"] = delay_ns
                    wait_begin = time.monotonic_ns()
                    self.save()
                    try:
                        while time.monotonic_ns() - wait_begin < delay_ns:
                            self.check_authorization_deadline()
                            require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9,
                                    "Setup deadline reached while respecting Retry-After")
                            remaining_wait = delay_ns - (time.monotonic_ns() - wait_begin)
                            if remaining_wait > 0:
                                time.sleep(min(1.0, remaining_wait / 10**9))
                    finally:
                        actual_wait = time.monotonic_ns() - wait_begin
                        attempt["actual_wait_ns"] = actual_wait
                        budget["actual_wait_ns"] += actual_wait
                        self.save()
                    continue
                attempt.update({"status": "OPENED", "ended_unix_ns": time.time_ns()})
                break
            h, count = hashlib.sha256(), 0
            with response, destination.open("xb") as out:
                row["resolved_url"] = response.geturl()
                while True:
                    require(self.remaining() > FINAL_RESERVE_NS, "Setup cumulative deadline reached")
                    chunk = response.read(CHUNK)
                    if not chunk:
                        break
                    count += len(chunk)
                    require(count <= max_bytes, "Download exceeds declared size envelope")
                    out.write(chunk)
                    h.update(chunk)
                out.flush()
                os.fsync(out.fileno())
            row.update({"status": "COMPLETE", "bytes": count, "sha256": h.hexdigest()})
        finally:
            row["ended_unix_ns"] = time.time_ns()
            row["elapsed_ns"] = time.monotonic_ns() - begin
            self.save()
        return destination.read_bytes() if max_bytes <= 2 * CHUNK else None

    def native_environment(self, toolchain, objects):
        env = {key: os.environ[key] for key in ("HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")
               if key in os.environ}
        env.update({"PATH": str(toolchain / "bin") + ":/usr/bin:/bin",
                    "LEAN_PATH": str(objects) + ":" + str(toolchain / "lib/lean"),
                    "LEAN_SYSROOT": str(toolchain),
                    "LD_LIBRARY_PATH": str(toolchain / "lib/lean"),
                    "LEAN_NUM_THREADS": "1", "NO_COLOR": "1", "TERM": "dumb",
                    "MAKEFLAGS": "-j1", "CMAKE_BUILD_PARALLEL_LEVEL": "1"})
        return env

    def stop_group(self, pid, sig):
        try:
            os.killpg(pid, sig)
            return True
        except ProcessLookupError:
            return False

    def stage(self, label, role, kind, command, cwd, env, queries=None, protected=None):
        self.check_authorization_deadline()
        available = self.remaining() - FINAL_RESERVE_NS
        require(available >= 2 * 10**9, "Insufficient cumulative budget for another subprocess")
        wall_ns = min(LIMITS["wall_seconds"] * 10**9, available)
        before = {str(p): fingerprint(p) for p in (protected or [])}
        row = {
            "label": label, "role": role, "kind": kind, "command": command,
            "cwd": str(cwd), "environment": {k: env.get(k) for k in
                ("PATH", "LEAN_PATH", "LEAN_SYSROOT", "LD_LIBRARY_PATH", "LEAN_NUM_THREADS",
                 "NO_COLOR", "TERM", "MAKEFLAGS", "CMAKE_BUILD_PARALLEL_LEVEL")},
            "effective_limits": {**LIMITS, "wall_seconds": seconds(wall_ns)},
            "selected_cpu": self.cpu, "started": False, "status": "INCOMPLETE",
            "protected_before": before, "returncode": None, "timed_out": False,
            "measured_wall_overrun": False, "output_limit_exceeded": False,
            "query_status": "NOT_EVALUATED",
            "effective_file_limit_bytes": (LIMITS["tooling_file_bytes"] if role == "tooling"
                                           else LIMITS["output_file_bytes"])}
        self.report["stages"].append(row)
        log = self.evidence / "logs" / (label + ".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        begin, unix = time.monotonic_ns(), time.time_ns()
        row["launch_unix_ns"], row["launch_monotonic_ns"] = unix, begin
        self.save()
        def limits():
            os.setsid()
            os.sched_setaffinity(0, {self.cpu})
            resource.setrlimit(resource.RLIMIT_AS, (LIMITS["memory_bytes"], LIMITS["memory_bytes"]))
            resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
            resource.setrlimit(resource.RLIMIT_STACK, (LIMITS["stack_bytes"], LIMITS["stack_bytes"]))
            resource.setrlimit(resource.RLIMIT_FSIZE,
                               (row["effective_file_limit_bytes"], row["effective_file_limit_bytes"]))
        proc, usage, status = None, None, None
        cleanup = []
        try:
            with log.open("xb") as output:
                proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                                        stderr=subprocess.STDOUT, preexec_fn=limits)
                self.active_pid = proc.pid
                row["started"], row["pid"] = True, proc.pid
                self.save()
                deadline = begin + wall_ns
                while True:
                    pid, observed, measured = os.wait4(proc.pid, os.WNOHANG)
                    if pid:
                        status, usage = observed, measured
                        break
                    output_overrun = log.stat().st_size > LIMITS["output_file_bytes"]
                    if time.monotonic_ns() >= deadline or output_overrun:
                        row["timed_out"] = time.monotonic_ns() >= deadline
                        row["output_limit_exceeded"] = output_overrun
                        cleanup.append({"signal": "SIGTERM", "unix_ns": time.time_ns(),
                                        "sent": self.stop_group(proc.pid, signal.SIGTERM)})
                        grace = time.monotonic_ns() + 2 * 10**9
                        while time.monotonic_ns() < grace:
                            pid, observed, measured = os.wait4(proc.pid, os.WNOHANG)
                            if pid:
                                status, usage = observed, measured
                                break
                            time.sleep(0.02)
                        if status is None:
                            cleanup.append({"signal": "SIGKILL", "unix_ns": time.time_ns(),
                                            "sent": self.stop_group(proc.pid, signal.SIGKILL)})
                            _, status, usage = os.wait4(proc.pid, 0)
                        break
                    time.sleep(0.02)
                proc.returncode = os.waitstatus_to_exitcode(status)
                row["returncode"] = proc.returncode
                row["process_end_monotonic_ns"] = time.monotonic_ns()
                row["process_end_unix_ns"] = time.time_ns()
                row["wait_elapsed_ns"] = row["process_end_monotonic_ns"] - begin
                row["wait_elapsed_seconds"] = seconds(row["wait_elapsed_ns"])
                row["measured_wall_overrun"] = row["wait_elapsed_ns"] > wall_ns
                row["child_user_seconds"] = usage.ru_utime
                row["child_system_seconds"] = usage.ru_stime
                row["child_maxrss_kib"] = usage.ru_maxrss
                row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > 600
                output.flush()
                os.fsync(output.fileno())
        except BaseException as error:
            row["status"] = "FAILED_SUBPROCESS_EXCEPTION"
            row["exception_type"], row["exception"] = type(error).__name__, str(error)
            if proc is not None and proc.returncode is None:
                cleanup.append({"signal": "SIGKILL", "unix_ns": time.time_ns(),
                                "sent": self.stop_group(proc.pid, signal.SIGKILL)})
                try:
                    _, status, usage = os.wait4(proc.pid, 0)
                    proc.returncode = os.waitstatus_to_exitcode(status)
                    row["returncode"] = proc.returncode
                except ChildProcessError:
                    row["wait_recovery"] = "No waitable child; result not inferred"
            raise
        finally:
            if proc is not None:
                cleanup.append({"signal": "SIGKILL_REMAINING_GROUP", "unix_ns": time.time_ns(),
                                "sent": self.stop_group(proc.pid, signal.SIGKILL)})
            self.active_pid = None
            row["cleanup"] = cleanup
            row["terminal_observed_unix_ns"] = time.time_ns()
            row["stage_elapsed_ns"] = time.monotonic_ns() - begin
            row["stage_elapsed_seconds"] = seconds(row["stage_elapsed_ns"])
            if log.exists():
                row["log"] = {"path": str(log.relative_to(self.evidence)), **fingerprint(log)}
            row["protected_after"] = {str(p): fingerprint(p) for p in (protected or [])}
            row["protected_unchanged"] = row["protected_after"] == before
            atomic_json(self.evidence / "resources" / (label + ".json"), row)
            self.save()
        row["output_limit_exceeded"] = (row["output_limit_exceeded"] or
                                        log.stat().st_size > LIMITS["output_file_bytes"])
        rejection = []
        if row["returncode"] != 0:
            rejection.append("actual_nonzero_returncode")
        for key in ("timed_out", "measured_wall_overrun", "measured_cpu_overrun", "output_limit_exceeded"):
            if row[key]:
                rejection.append(key)
        if not row["protected_unchanged"]:
            rejection.append("protected_input_changed")
        if rejection:
            row["status"], row["rejection_reasons"] = "FAILED_ACTUAL_STAGE", rejection
            atomic_json(self.evidence / "resources" / (label + ".json"), row)
            self.save()
            raise VerificationError("Subprocess rejected; actual process result retained: " + label)
        if queries is not None:
            try:
                result = parse_queries(log.read_bytes(), queries)
            except BaseException as error:
                row["status"], row["query_status"] = "FAILED_QUERY_VALIDATION", "FAILED"
                row["query_error"] = str(error)
                atomic_json(self.evidence / "resources" / (label + ".json"), row)
                self.save()
                raise
            atomic_json(self.evidence / "queries" / (label + ".json"), result)
            row["query_status"] = result["status"]
            row["query_outputs"] = len(result["events"])
        row["status"] = "PASS"
        atomic_json(self.evidence / "resources" / (label + ".json"), row)
        self.save()
        return row

    def fetch_source(self, ref, path, destination, pin):
        require(re.fullmatch(r"[0-9a-f]{40}", ref), "Unpinned source commit")
        require(re.fullmatch(r"[A-Za-z0-9_./-]+", path) and ".." not in path,
                "Invalid source path")
        raw = self.download("https://raw.githubusercontent.com/" + REPOSITORY + "/" +
                            ref + "/" + path, destination, max(2 * CHUNK, pin[0]))
        if raw is None:
            raw = destination.read_bytes()
        bind_raw(raw, pin, path)
        return raw

    def physical_carrier(self, pin):
        key = pin["git_blob"]
        if not hasattr(self, "carrier_cache"):
            self.carrier_cache = {}
        if key not in self.carrier_cache:
            exact = {p["pin"]["git_blob"]: p["pin"] for p in self.closure["physical_git_inputs"]}
            require(key in exact and core_pin(exact[key]) == core_pin(pin),
                    "Unselected physical carrier")
            destination = self.work / "carriers" / (key + ".bin")
            origin = ROOT_ADMITTED_INPUTS.get(key)
            if origin is None:
                ref = os.environ["GITHUB_SHA"]
                path = PROVIDER_PACKET + "/carriers/git/" + key + ".bin"
            else:
                ref, path = origin["commit"], origin["path"]
            raw = self.fetch_source(ref, path, destination,
                    (pin["bytes"], pin["sha256"]))
            bind_identity(raw, pin, "unchanged physical Git carrier")
            self.carrier_cache[key] = raw
        return self.carrier_cache[key]

    def original_actions_archive(self):
        if hasattr(self, "original_archive_path"):
            return self.original_archive_path
        spec = self.closure["archives"]["original334_actions"]
        self.check_authorization_deadline()
        require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9, "No archive setup time remains")
        token = os.environ.get("B3410_ACTIONS_TOKEN")
        require(isinstance(token, str) and bool(token), "Normal Actions-read token unavailable")
        destination = self.work / "original334-actions.zip"
        row = {"kind": "EXACT_ORIGINAL334_ACTIONS_ARCHIVE",
               "url": spec["archive_get_url"], "artifact_id": spec["artifact_id"],
               "destination": str(destination), "status": "INCOMPLETE",
               "started_unix_ns": time.time_ns(), "redirect_url_recorded": False,
               "authorization_forwarded": False}
        self.report["downloads"].append(row)
        begin = time.monotonic_ns()
        self.save()
        class NoRedirect(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, request, response, code, message, headers, newurl):
                return None
        opener = urllib.request.build_opener(NoRedirect())
        response = None
        try:
            request = urllib.request.Request(spec["archive_get_url"], headers={
                "User-Agent": "P196-exact-original-artifact-reader",
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
                "Authorization": "Bearer " + token})
            timeout = max(1, min(60, int((self.remaining() - FINAL_RESERVE_NS) / 10**9)))
            try:
                response = opener.open(request, timeout=timeout)
            except urllib.error.HTTPError as error:
                if error.code not in (301, 302, 303, 307, 308):
                    row["http_status"] = error.code
                    error.close()
                    raise VerificationError("Original artifact API refused the exact read") from None
                location = error.headers.get("Location")
                error.close()
                require(isinstance(location, str), "Missing original artifact redirect")
                parsed = urllib.parse.urlsplit(location)
                require(parsed.scheme == "https" and parsed.username is None and parsed.password is None and
                        parsed.port in (None, 443) and isinstance(parsed.hostname, str) and
                        parsed.hostname.endswith(".blob.core.windows.net"),
                        "Unexpected original artifact storage origin")
                storage_request = urllib.request.Request(location, headers={
                    "User-Agent": "P196-exact-original-artifact-reader"})
                response = opener.open(storage_request, timeout=timeout)
                row["redirect_followed_without_credentials"] = True
            require(response is not None and response.status == 200, "Original artifact did not return bytes")
            count, digest = 0, hashlib.sha256()
            with response, destination.open("xb") as out:
                while True:
                    self.check_authorization_deadline()
                    require(self.remaining() > FINAL_RESERVE_NS, "Original archive cumulative deadline")
                    chunk = response.read(CHUNK)
                    if not chunk:
                        break
                    count += len(chunk)
                    require(count <= spec["bytes"] <= LIMITS["tooling_file_bytes"],
                            "Original archive exceeds exact declared size")
                    digest.update(chunk)
                    out.write(chunk)
                out.flush()
                os.fsync(out.fileno())
            require(count == spec["bytes"] and digest.hexdigest() == spec["sha256"],
                    "Original archive byte identity differs")
            row.update({"status": "COMPLETE", "bytes": count, "sha256": digest.hexdigest()})
            self.original_archive_path = destination
            return destination
        except BaseException as error:
            row["status"] = "FAILED_EXACT_ARTIFACT_TRANSPORT"
            row["failure_type"] = type(error).__name__
            raise VerificationError("Exact original artifact transport failed: " + type(error).__name__) from None
        finally:
            row["ended_unix_ns"] = time.time_ns()
            row["elapsed_ns"] = time.monotonic_ns() - begin
            self.save()

    def zip_member(self, archive, name, pin):
        safe_member(name)
        with zipfile.ZipFile(archive, "r") as handle:
            matches = [entry for entry in handle.infolist() if entry.filename == name]
            require(len(matches) == 1, "Missing or duplicate exact ZIP member")
            entry = matches[0]
            require(not entry.is_dir() and not (entry.flag_bits & 1) and
                    not stat.S_ISLNK(entry.external_attr >> 16) and
                    entry.file_size == pin["bytes"] <= LIMITS["output_file_bytes"],
                    "Unsafe or incorrectly sized selected ZIP member")
            with handle.open(entry, "r") as inp:
                raw = inp.read(pin["bytes"] + 1)
        return bind_identity(raw, pin, "exact selected ZIP member")

    def accepted_zip(self, key):
        if not hasattr(self, "accepted_zip_cache"):
            self.accepted_zip_cache = {}
        if key not in self.accepted_zip_cache:
            spec = self.closure["archives"][key]
            parts = [self.physical_carrier(part["pin"]) for part in spec["parts"]]
            encoded = re.sub(rb"[ \t\r\n\f\v]", b"", b"".join(parts))
            raw = base64.b64decode(encoded, validate=True)
            bind_identity(raw, spec["archive"], "retained accepted ZIP")
            self.accepted_zip_cache[key] = raw
        return io.BytesIO(self.accepted_zip_cache[key])

    def decode_historical(self, row):
        route = row["object_transport"]
        parts = [self.physical_carrier(pin) for pin in route["physical"]]
        codec = route["codec"]
        observed = row["observed_member_receipt"].get("object", {})
        if codec in ("base64-gzip", "concat-base64-gzip", "concat-base64"):
            encoded = re.sub(rb"[ \t\r\n\f\v]", b"", b"".join(parts))
        elif codec == "json-zlib-base64-file":
            require(len(parts) == 1, "Historical JSON file carrier count changed")
            document = unique_json(parts[0])
            expected_schema = "p196.hosted-registry-recovery.complete-prefix-capture.v1"
            if row["module"] == "P196.Actual196BSecondNongrowingRootOneGrowingRestriction":
                require(route["physical"][0]["git_blob"] == "dbba8e0108c57c74a437e8898d70497c091f048a",
                        "Original growing-pair carrier identity differs")
                expected_schema = "P196_CORE11_ORIGINAL_GROWING_PAIR_OPAQUE_ENCODED_COPY_V1"
            elif row["module"] == "P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness":
                require(route["physical"][0]["git_blob"] == "9553654c349ff78db17d57e9d4faa1a5a0806240",
                        "Original nongrowing carrier identity differs")
                expected_schema = "p196.core12.unchanged-original-record-copy.v1"
            require(document["schema"] == expected_schema,
                    "Original JSON file-carrier schema differs")
            entry = document["files"][route["member"]]
            require(entry["encoding"] == "zlib+base64" and entry["bytes"] == row["raw_object"]["bytes"] and
                    entry["sha256"] == row["raw_object"]["sha256"], "Original JSON raw identity differs")
            value = entry["data"]
            require(isinstance(value, str), "Original JSON file data is not text")
            encoded = value.encode("ascii", errors="strict")
        elif codec == "json-zlib-base64-payload":
            require(len(parts) == 1, "Historical JSON payload carrier count changed")
            document = unique_json(parts[0])
            for key, expected_value in (("module", row["module"]), ("role", "object"),
                                        ("compression", "zlib"), ("encoding", "base64")):
                require(key not in document or document[key] == expected_value,
                        "Declared original JSON transport header differs")
            if row["module"] == "P196.Actual196TwoFourteenPZeroAOneObstruction":
                require(document["schema"] == "p196.native-olean-transport.v1",
                        "Known original transport schema differs")
            for key, expected_pin in (("source", row["raw_source"]), ("raw", row["raw_object"]),
                                      ("encoded", route.get("encoded") or observed.get("observed_encoded")),
                                      ("compressed", route.get("compressed") or observed.get("observed_compressed"))):
                if key not in document:
                    continue
                require(isinstance(expected_pin, dict), "Missing selected pin for embedded metadata")
                expected_fields = document[key]
                require(expected_fields["bytes"] == expected_pin["bytes"] and
                        expected_fields["sha256"] == expected_pin["sha256"], "Original embedded pin differs")
                embedded_git = expected_fields.get("git_blob", expected_fields.get("git_blob_sha1"))
                require(embedded_git is None or embedded_git == expected_pin["git_blob"],
                        "Original embedded Git identity differs")
            value = document["payload"]
            require(isinstance(value, str), "Original JSON payload is not text")
            encoded = value.encode("ascii", errors="strict")
        else:
            raise VerificationError("Unselected historical codec")
        require(isinstance(encoded, bytes) and len(encoded) <= 16 * CHUNK,
                "Invalid bounded encoded historical object")
        encoded_pin = route.get("encoded") or observed.get("observed_encoded")
        if encoded_pin is not None:
            bind_identity(encoded, encoded_pin, "retained encoded object")
        if route.get("encoded_sha256") is not None:
            require(sha_bytes(encoded) == route["encoded_sha256"], "Original encoded hash differs")
        compressed = base64.b64decode(encoded, validate=True)
        if codec == "concat-base64":
            require(row["module"] in (
                "P196.Actual196TwoFourteenOuterOneZeroCorrelation",
                "P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext",
                "P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor",
                "Actual196FiveNineEightTwoStepPredecessorCore"),
                "Unselected original uncompressed Base64 object")
            if row["module"] == "Actual196FiveNineEightTwoStepPredecessorCore":
                require((row["raw_object"]["bytes"], row["raw_object"]["sha256"],
                         row["raw_object"]["git_blob"]) == (
                            643344, "3f1800afbf74ba0990afd6cf97fac49a7bf3b42b670a427848c26bf5efdc6b59",
                            "9cb1bc62b4875aff7635a2b99e18d058feb5a6e2"),
                        "Exact admitted296 repair02 object pin changed")
            require(route.get("compressed") is None and
                    observed.get("observed_compressed") is None,
                    "Uncompressed original route has compressed metadata")
            return bind_identity(compressed, row["raw_object"],
                                 "original uncompressed accepted object")
        compressed_pin = route.get("compressed") or observed.get("observed_compressed")
        if compressed_pin is not None:
            bind_identity(compressed, compressed_pin, "retained compressed object")
        expected = row["raw_object"]["bytes"]
        decoder = zlib.decompressobj(31 if codec in ("base64-gzip", "concat-base64-gzip") else 15)
        raw = decoder.decompress(compressed, expected + 1)
        require(decoder.eof and not decoder.unconsumed_tail and not decoder.unused_data,
                "Incomplete or extended original compressed stream")
        return bind_identity(raw, row["raw_object"], "original decoded accepted object")

    def restore_m203_object_text(self, row):
        require(len(M203_FIXED_OBJECT_TEXT) == 5 and row["module"] in M203_FIXED_OBJECT_TEXT,
                "Unselected fixed M203 object text transport")
        fixed = M203_FIXED_OBJECT_TEXT[row["module"]]
        route, pin = row["object_transport"], row["raw_object"]
        require(route["kind"] == "ordinary_git_file" and
                route["repository"] == fixed["original_repository"] == REPOSITORY and
                route["ref"] == fixed["original_ref"] and route["path"] == fixed["original_path"] and
                core_pin(route["raw_pin"]) == core_pin(pin) == fixed["raw_pin"],
                "Fixed M203 original object route or identity changed")
        parts, encoded_pin = fixed["parts"], fixed["canonical_text_pin"]
        require(1 <= len(parts) <= 9 and
                encoded_pin["bytes"] == 4 * ((pin["bytes"] + 2) // 3),
                "Fixed M203 canonical text extent changed")
        chunks, total = [], 0
        for index, part in enumerate(parts, 1):
            self.check_authorization_deadline()
            require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9,
                    "No fixed M203 object transport time remains")
            expected_path = (PROVIDER_PACKET + "/carriers/m203/" + pin["git_blob"] +
                             ".part-" + str(index).zfill(4) + ".b64.txt")
            require(part["order"] == index and part["path"] == expected_path and
                    type(part["bytes"]) is int and 0 < part["bytes"] <= 262144 and
                    part["bytes"] % 4 == 0, "Fixed M203 ordered text part changed")
            destination = self.work / "m203-text" / (pin["git_blob"] + "-" + str(index) + ".b64.txt")
            text = self.fetch_source(os.environ["GITHUB_SHA"], part["path"], destination,
                                     (part["bytes"], part["sha256"]))
            bind_identity(text, part, "fixed M203 canonical text part")
            total += len(text)
            require(total <= encoded_pin["bytes"], "Fixed M203 text total exceeded")
            chunks.append(text)
        encoded = b"".join(chunks)
        bind_identity(encoded, encoded_pin, "fixed M203 complete canonical text")
        raw = base64.b64decode(encoded, validate=True)
        require(base64.b64encode(raw) == encoded, "Fixed M203 noncanonical Base64")
        bind_identity(raw, pin, "fixed M203 original admitted object")
        self.check_authorization_deadline()
        require(self.remaining() > FINAL_RESERVE_NS, "Fixed M203 transport consumed final reserve")
        self.report.setdefault("m203_object_text_restorations", []).append({
            "module": row["module"], "original_repository": route["repository"],
            "original_ref": route["ref"], "original_path": route["path"],
            "original_raw_pin": core_pin(pin), "capture_manifest_pin": M203_CANONICAL_CAPTURE_PIN,
            "transport": "CURRENT_HEAD_FIXED_CANONICAL_BASE64_TEXT_PARTS",
            "current_head": os.environ["GITHUB_SHA"], "canonical_text_pin": encoded_pin,
            "parts": parts, "restored_bytes_verified": True, "provider_executed": False})
        self.save()
        return raw

    def restore_m203_source_text(self, row):
        require(len(M203_FIXED_SOURCE_TEXT) == 5 and row["module"] in M203_FIXED_SOURCE_TEXT,
                "Unselected fixed M203 source text transport")
        fixed = M203_FIXED_SOURCE_TEXT[row["module"]]
        route, pin = row["source_transport"], row["raw_source"]
        require(route["kind"] == "ordinary_git_file" and route["encoding"] == "utf-8" and
                route["repository"] == fixed["original_repository"] == REPOSITORY and
                route["ref"] == fixed["original_ref"] and route["path"] == fixed["original_path"] and
                core_pin(route["raw_pin"]) == core_pin(pin) == fixed["raw_pin"],
                "Fixed M203 original source route or identity changed")
        expected_path = PROVIDER_PACKET + "/carriers/m203/sources/" + row["module"].replace(".", "/") + ".lean.txt"
        require(fixed["current_path"] == expected_path, "Fixed M203 source alias path changed")
        self.check_authorization_deadline()
        require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9,
                "No fixed M203 source transport time remains")
        destination = self.work / "m203-source-text" / (pin["git_blob"] + ".lean.txt")
        raw = self.fetch_source(os.environ["GITHUB_SHA"], fixed["current_path"], destination,
                                (pin["bytes"], pin["sha256"]))
        bind_identity(raw, pin, "fixed M203 original admitted source")
        require(raw.decode("utf-8").encode("utf-8") == raw, "Fixed M203 source UTF-8 roundtrip changed")
        self.check_authorization_deadline()
        require(self.remaining() > FINAL_RESERVE_NS, "Fixed M203 source transport consumed final reserve")
        self.report.setdefault("m203_source_text_restorations", []).append({
            "module": row["module"], "original_repository": route["repository"],
            "original_ref": route["ref"], "original_path": route["path"],
            "original_raw_pin": core_pin(pin), "capture_manifest_pin": M203_SOURCE_CAPTURE_PIN,
            "transport": "CURRENT_HEAD_FIXED_UTF8_SOURCE_ALIAS",
            "current_head": os.environ["GITHUB_SHA"], "current_path": fixed["current_path"],
            "restored_bytes_verified": True, "provider_executed": False})
        self.save()
        return raw

    def restore_one(self, row, kind):
        route, pin = row[kind + "_transport"], row["raw_" + kind]
        mode = route["kind"]
        if mode == "git_utf8_blob":
            raw = self.physical_carrier(route["physical"])
        elif mode == "ordinary_git_file" and kind == "object":
            raw = self.restore_m203_object_text(row)
        elif mode == "ordinary_git_file" and kind == "source":
            raw = self.restore_m203_source_text(row)
        elif mode == "ordinary_git_file":
            destination = self.work / "m203" / (pin["git_blob"] + ".bin")
            raw = self.fetch_source(route["ref"], route["path"], destination,
                                    (pin["bytes"], pin["sha256"]))
            # Raw GitHub returns file bytes; the API encoding annotation
            # in the historical route is not a second Base64 layer.
        elif mode == "actions_artifact_member":
            raw = self.zip_member(self.original_actions_archive(), route["member"], pin)
        elif mode == "accepted_zip_member":
            raw = self.zip_member(self.accepted_zip(route["archive"]), route["member"], pin)
        elif mode == "historical_encoded_object" and kind == "object":
            raw = self.decode_historical(row)
        else:
            raise VerificationError("Unselected source/object restoration mode")
        return bind_identity(raw, pin, "accepted " + row["module"] + " " + kind)

    def restore_providers(self, objects):
        provider_sources = self.work / "accepted_sources"
        for module in self.closure["topological_order"]:
            row = self.expected_providers[module]
            raw_source = self.restore_one(row, "source")
            raw_object = self.restore_one(row, "object")
            source = provider_sources / module_path(module, ".lean")
            target = objects / module_path(module, ".olean")
            exact_write(source, raw_source, 0o444)
            exact_write(target, raw_object, 0o444)
            self.provider_paths.extend([source, target])
            record = {"module": module, "source_path": str(source), "object_path": str(target),
                      **fingerprint(target), "source_identity": fingerprint(source),
                      "source_git_blob": row["raw_source"]["git_blob"],
                      "object_git_blob": row["raw_object"]["git_blob"],
                      "selected_record": row["selected_record"],
                      "original_authority": row["original_authority"],
                      "source_transport_kind": row["source_transport"]["kind"],
                      "object_transport_kind": row["object_transport"]["kind"],
                      "restored_bytes_verified": True, "provider_executed": False}
            self.report["restored_accepted_objects"].append(record)
            self.save()
        require(len(self.report["restored_accepted_objects"]) == 127,
                "Not all exact127 source/object pairs were restored")
        require(sum(row["source_identity"]["bytes"] for row in self.report["restored_accepted_objects"]) == 1582360 and
                sum(row["bytes"] for row in self.report["restored_accepted_objects"]) == 104131872,
                "Complete accepted byte totals changed")

    def execute(self):
        commit = os.environ["GITHUB_SHA"]
        source_root = self.work / "source"
        objects = self.work / "objects"
        source_root.mkdir()
        objects.mkdir()
        for spec in TARGETS:
            for kind in ("source", "audit"):
                relative = safe_member(spec[kind + "_path"])
                destination = source_root / relative
                raw = self.fetch_source(commit, PACKET + "/source/" + str(relative) + ".txt",
                                        destination, tuple(spec[kind + "_pin"]))
                require(git_blob_sha1(raw) == spec[kind + "_git_sha1"], "Source Git pin changed")
                text = raw.decode("utf-8", errors="strict")
                require([line for line in text.splitlines() if line.lstrip().startswith("#")] ==
                        spec[kind + "_commands"], "Changed exact query-command inventory")
                require(re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$", text) ==
                        spec[kind + "_imports"], "Changed source or literal-audit imports")
                if kind == "audit":
                    require(len(re.findall(r"(?m)^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?", text)) ==
                            spec["literal_declarations"], "Changed full literal declaration count")
                os.chmod(destination, 0o444)
                exact_write(self.evidence / "source" / relative, raw)
                self.source_paths.append(destination)
        pins_path = self.work / "STANDARD_LIBRARY_PINS.json"
        pins_raw = self.fetch_source(commit, PACKET + "/STANDARD_LIBRARY_PINS.json",
                                    pins_path, STANDARD_PINS)
        exact_write(self.evidence / "source/STANDARD_LIBRARY_PINS.json", pins_raw)
        self.restore_providers(objects)
        toolchain, checker_root = self.work / "toolchain", self.work / "checker"
        toolchain.mkdir()
        checker_root.mkdir()
        lean_archive = self.work / "lean-4.19.0-linux.tar.zst"
        self.download("https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
                      lean_archive, 700 * CHUNK)
        env = self.native_environment(toolchain, objects)
        self.stage("setup01_unpack_lean", "tooling", "unpack",
                   ["/usr/bin/tar", "--zstd", "-xf", str(lean_archive),
                    "--strip-components=1", "-C", str(toolchain)],
                   self.work, env)
        lean = toolchain / "bin/lean"
        require(fingerprint(lean)["sha256"] == LEAN_SHA, "Pinned Lean executable mismatch")
        for library, size, sha in [
            ("libleanshared.so", 153918616, "2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d"),
            ("libleanshared_1.so", 6120, "44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098"),
            ("libInit_shared.so", 6120, "44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098")]:
            bind_file(toolchain / "lib/lean" / library, (size, sha))
        checker_archive = self.work / "lean4checker.tar.gz"
        self.download("https://codeload.github.com/leanprover/lean4checker/tar.gz/" + CHECKER_REF,
                      checker_archive, 64 * CHUNK)
        with tarfile.open(checker_archive, "r:gz") as tar:
            for member in tar:
                parts = safe_member(member.name).parts
                require(parts and parts[0] == "lean4checker-" + CHECKER_REF,
                        "Checker source archive prefix differs from pinned commit")
                require(not member.issym() and not member.islnk() and
                        (member.isdir() or member.isfile()), "Unexpected checker source member")
                if len(parts) == 1:
                    continue
                dst = checker_root.joinpath(*parts[1:])
                if member.isdir():
                    dst.mkdir(parents=True, exist_ok=True)
                else:
                    inp = tar.extractfile(member)
                    require(inp is not None, "Missing checker source bytes")
                    with inp:
                        exact_write(dst, inp.read(), member.mode & 0o777)
        require((checker_root / "lean-toolchain").read_text().strip() ==
                "leanprover/lean4:v4.19.0", "Checker toolchain mismatch")
        self.stage("setup02_build_official_checker", "tooling", "build_checker",
                   [str(toolchain / "bin/lake"), "build", "Lean4Checker", "lean4checker"],
                   checker_root, env)
        checker = checker_root / ".lake/build/bin/lean4checker"
        require(checker.is_file(), "Official checker did not build")
        standard_pins = unique_json(pins_raw)["files"]
        require(len(standard_pins) == 1471, "Wrong standard-library inventory size")
        observed_runtime = []
        for row in standard_pins:
            safe_member(row["path"])
            path = toolchain / row["path"]
            got = bind_file(path, (row["bytes"], row["sha256"]))
            require(got["permissions"] == row["permissions"], "Standard input permissions changed")
            observed_runtime.append({"path": str(path), **got})
        require(len({row["path"] for row in observed_runtime}) == 1471,
                "Duplicate standard input")
        for path in (lean, checker, toolchain / "lib/lean/libleanshared.so",
                     toolchain / "lib/lean/libleanshared_1.so", toolchain / "lib/lean/libInit_shared.so"):
            observed_runtime.append({"path": str(path), **fingerprint(path)})
        atomic_json(self.evidence / "RUNTIME_BINDINGS.json", {
            "toolchain": "leanprover/lean4:v4.19.0", "checker_source_commit": CHECKER_REF,
            "checker_build_status": "PASS_OFFICIAL_SOURCE_BUILD",
            "historical_checker_binary_equality_required": False,
            "records": observed_runtime})
        self.report["runtime_inputs"] = len(observed_runtime)
        self.report["checker_object"] = fingerprint(checker)
        self.runtime_records = observed_runtime
        common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]
        strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]
        native_paths = [lean, checker, toolchain / "lib/lean/libleanshared.so",
                        toolchain / "lib/lean/libleanshared_1.so",
                        toolchain / "lib/lean/libInit_shared.so"]
        verified_paths = []
        for index, spec in enumerate(TARGETS):
            module = spec["module"]
            component = self.report["modules"][index]
            component["status"] = "RUNNING"
            component["stage_offset"] = len(self.report["stages"])
            target = objects / module_path(module, ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            base = f"{index + 1:02d}_" + module
            protected = [*self.source_paths, *self.provider_paths, *native_paths, *verified_paths]
            self.save()
            try:
                self.stage(base + "_compile", "leaf", "compile",
                           [*strict, "-o", str(target), spec["source_path"]] ,
                           source_root, env, spec["source_queries"], protected)
                require(target.is_file() and not target.is_symlink(),
                        "New target compilation produced no regular object")
                pin = fingerprint(target)
                component["compiled_object"] = pin
                self.stage(base + "_default_same_object_replay", "leaf", "default_replay",
                           [str(checker), module], source_root, env,
                           protected=[*protected, target])
                require(fingerprint(target) == pin, "New object changed after default replay")
                self.stage(base + "_full_literal_audit", "leaf", "full_literal_audit",
                           [*strict, spec["audit_path"]], source_root, env,
                           spec["audit_queries"], [*protected, target])
                require(fingerprint(target) == pin, "New object changed after full literal audit")
                component["status"] = "THREEPASS_PENDING_FINAL_INPUT_BINDINGS"
                component["source_query_outputs"] = len(spec["source_queries"])
                component["audit_query_outputs"] = len(spec["audit_queries"])
                self.report["component_verified_prefix"].append(module)
                verified_paths.append(target)
                exact_write(self.evidence / "objects" / module_path(module, ".olean"),
                            target.read_bytes(), pin["permissions"])
                self.save()
            except BaseException as error:
                component["status"] = "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED"
                component["failure_type"], component["failure"] = type(error).__name__, str(error)
                self.save()
                raise
        self.report["status"] = "CORE_VERIFIED_PENDING_FINAL_BINDINGS"
        self.save()

    def finalize(self):
        integrity_errors = []
        try:
            if self.runtime_records:
                for row in self.runtime_records:
                    got = fingerprint(Path(row["path"]))
                    if got != {key: row[key] for key in ("bytes", "sha256", "permissions")}:
                        integrity_errors.append("runtime_changed:" + row["path"])
                self.report["runtime_inputs_unchanged"] = not integrity_errors
            else:
                self.report["runtime_inputs_unchanged"] = None
            for row in self.report["restored_accepted_objects"]:
                got = fingerprint(Path(row["object_path"]))
                if got != {key: row[key] for key in ("bytes", "sha256", "permissions")}:
                    integrity_errors.append("provider_changed:" + row["module"])
                source_got = fingerprint(Path(row["source_path"]))
                if source_got != row["source_identity"]:
                    integrity_errors.append("provider_source_changed:" + row["module"])
            for spec in TARGETS:
                for kind in ("source", "audit"):
                    got = bind_file(self.work / "source" / safe_member(spec[kind + "_path"]),
                                    tuple(spec[kind + "_pin"]))
                    if got["permissions"] != 0o444:
                        integrity_errors.append("source_mode_changed:" + spec[kind + "_path"])
            generated = []
            for spec in TARGETS:
                module = spec["module"]
                source = self.work / "objects" / module_path(module, ".olean")
                if source.exists():
                    target = self.evidence / "objects" / module_path(module, ".olean")
                    pin = fingerprint(source)
                    if target.exists():
                        if fingerprint(target) != pin:
                            integrity_errors.append("archived_new_object_changed:" + module)
                    else:
                        exact_write(target, source.read_bytes(), pin["permissions"])
                    generated.append({"module": module, "path": str(target.relative_to(self.evidence)),
                                      **fingerprint(target)})
            self.report["generated_objects_preserved"] = generated
        except BaseException as error:
            integrity_errors.append(type(error).__name__ + ":" + str(error))
        self.report["final_input_integrity_errors"] = integrity_errors
        prefix = self.report["component_verified_prefix"]
        final_ok = (not integrity_errors and self.report["runtime_inputs_unchanged"] is True and
                    len(self.report["restored_accepted_objects"]) == 127)
        self.report["accepted_modules"] = list(prefix) if final_ok else []
        admitted = set(self.report["accepted_modules"])
        for component in self.report["modules"]:
            component["accepted"] = component["module"] in admitted
            if component["accepted"]:
                component["status"] = "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT"
            elif component["module"] in prefix:
                component["status"] = "THREEPASS_REJECTED_FINAL_INPUT_BINDINGS"
        for record in self.report.get("generated_objects_preserved", []):
            record["component_accepted"] = record["module"] in admitted
        self.report["status"] = ("PASS_ACTUAL196_EXACT_EARLIER_PREFIX_THREE_GATES" if len(admitted) == 1 else
                                 "FAILED_PARTIAL_" + str(len(admitted)) + "_ADMITTED")
        self.report["canonical_pool_admission"] = False
        self.report["terminal_observed_unix_ns"] = time.time_ns()
        self.save()
        return len(admitted) == 1

def validate_owner_authorization(activation, script_path):
    require("task" not in activation and "approved_task_id" not in activation,
            "Repository authority cannot accept a substituted Serotine task")
    require(os.environ.get("GITHUB_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_ACTOR_ID") == "128518157" and
            os.environ.get("GITHUB_TRIGGERING_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_REPOSITORY_ID") == "1417407400" and
            os.environ.get("GITHUB_WORKFLOW_SHA") == os.environ["GITHUB_SHA"] and
            os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY +
            "/.github/workflows/p196-owner-actual196-five-nine-eight-exact-earlier-prefix.yml@refs/heads/main" and
            os.environ.get("GITHUB_JOB") == "verify" and
            os.environ.get("GITHUB_REF") == "refs/heads/main",
            "Wrong authenticated publishing account or workflow context")
    owner = activation["owner_authorization"]
    require(isinstance(owner, dict) and owner["kind"] ==
            "AUTHENTICATED_GITHUB_WRITER_SINGLE_SOURCE_ATTEMPT" and
            owner["writer"] == {"login": "sodium-qed", "id": 128518157},
            "Missing explicit repository publishing authority")
    now = int(time.time() * 1000)
    require(type(owner["issued_at_ms"]) is int and type(owner["expires_at_ms"]) is int and
            owner["issued_at_ms"] <= now + 60000 and
            750000 <= owner["expires_at_ms"] - owner["issued_at_ms"] <= 3600000 and
            now + 750000 < owner["expires_at_ms"],
            "Authorization is stale or cannot cover the bounded runner")
    target = TARGETS[0]
    source_key = target["source_pin"][1]
    claim_path = "research/checkpoints/owner-native-verification/claims/" + source_key + ".json"
    act_path = PACKET + "/activations/" + source_key + ".json"
    require(owner["claim_path"] == claim_path and "claim_pin" not in owner,
            "Wrong canonical consumption key or circular binding")
    event_path = Path(os.environ["GITHUB_EVENT_PATH"])
    require(event_path.is_file() and event_path.stat().st_size <= 8 * CHUNK,
            "Missing bounded actual push event")
    event_raw = event_path.read_bytes()
    event = unique_json(event_raw)
    head = os.environ["GITHUB_SHA"]
    prep = activation["approved_preparation_commit"]
    require(event["ref"] == "refs/heads/main" and event["before"] == prep and
            event["after"] == head and event["forced"] is False and
            event["deleted"] is False and event["created"] is False,
            "Actual push does not extend the reviewed preparation")
    require(event["repository"]["full_name"] == REPOSITORY and
            event["repository"]["id"] == 1417407400 and
            event["sender"]["login"] == "sodium-qed" and event["sender"]["id"] == 128518157,
            "Actual push sender or repository mismatch")
    commits = event["commits"]
    require(len(commits) == 1 and commits[0]["id"] == head and
            event["head_commit"]["id"] == head, "Activation push must contain one exact commit")
    requests = []
    authority_deadline = time.monotonic() + 80
    def fetch_authority(url, maximum, absent=False):
        api_read = url.startswith("https://api.github.com/repos/" + REPOSITORY + "/")
        require(api_read or url.startswith("https://raw.githubusercontent.com/" + REPOSITORY + "/"),
                "Authority read escaped the fixed repository origins")
        headers = {"User-Agent": "p196-owner-native-verification",
                   "Accept": "application/vnd.github+json"}
        if api_read:
            token = os.environ.get("P196_AUTHORITY_TOKEN")
            require(isinstance(token, str) and bool(token),
                    "Read-only GitHub authority token is unavailable")
            headers["Authorization"] = "Bearer " + token
            headers["X-GitHub-Api-Version"] = "2022-11-28"
        class NoAuthorityRedirect(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, request, response, code, message, response_headers, newurl):
                return None
        opener = urllib.request.build_opener(NoAuthorityRedirect())
        for attempt in range(3):
            remaining = authority_deadline - time.monotonic()
            require(remaining > 0 and int(time.time() * 1000) < owner["expires_at_ms"],
                    "Bounded authority-read deadline exceeded")
            request = urllib.request.Request(url, headers=headers, method="GET")
            try:
                with opener.open(request, timeout=min(20, remaining)) as response:
                    require(response.status == 200 and not response.headers.get("Link"),
                            "Unexpected or paginated authority response")
                    raw = response.read(maximum + 1)
                require(len(raw) <= maximum and time.monotonic() < authority_deadline,
                        "Authority response exceeds byte or time bound")
                requests.append({"url": url, "status": 200, "bytes": len(raw),
                                 "sha256": sha_bytes(raw), "attempt": attempt + 1,
                                 "authenticated_api_read": api_read})
                return raw
            except urllib.error.HTTPError as error:
                code = error.code
                if absent and code == 404:
                    error.close()
                    requests.append({"url": url, "status": 404, "required_absence": True,
                                     "attempt": attempt + 1})
                    return None
                retry_after = error.headers.get("Retry-After")
                remaining_header = error.headers.get("X-RateLimit-Remaining")
                reset_header = error.headers.get("X-RateLimit-Reset")
                rate_message = ""
                if code == 403 and retry_after is None and remaining_header != "0":
                    rate_message = error.read(4097)[:4096].decode("utf-8", errors="replace").lower()
                error.close()
                rate_limited = code == 429 or (code == 403 and
                    (retry_after is not None or remaining_header == "0" or
                     "rate limit" in rate_message or "secondary rate" in rate_message))
                requests.append({"url": url, "status": code, "attempt": attempt + 1,
                                 "authenticated_api_read": api_read,
                                 "rate_limited": rate_limited})
                require(rate_limited and attempt < 2,
                        "Authority HTTP read failed closed: " + str(code))
                delay = 0.0
                directed_wait = False
                if retry_after is not None:
                    value = retry_after.strip()
                    if re.fullmatch(r"[0-9]+", value):
                        delay = float(int(value))
                    else:
                        parsed = email.utils.parsedate_to_datetime(value)
                        require(parsed.tzinfo is not None, "Retry-After date lacks timezone")
                        delay = max(0.0, parsed.timestamp() - time.time())
                    directed_wait = True
                if remaining_header == "0":
                    require(isinstance(reset_header, str) and
                            re.fullmatch(r"[0-9]+", reset_header.strip()),
                            "Primary authority rate limit lacks an exact reset")
                    delay = max(delay, int(reset_header.strip()) - time.time())
                    directed_wait = True
                if not directed_wait:
                    delay = 60.0 * (2 ** attempt)
                delay = max(1.0, delay)
                remaining = authority_deadline - time.monotonic()
                require(delay + 1.0 < remaining and
                        int((time.time() + delay) * 1000) < owner["expires_at_ms"],
                        "Required authority rate-limit wait exceeds the original deadline")
                requests[-1]["wait_seconds"] = delay
                until = time.monotonic() + delay
                while time.monotonic() < until:
                    require(time.monotonic() < authority_deadline and
                            int(time.time() * 1000) < owner["expires_at_ms"],
                            "Authority expired during rate-limit wait")
                    time.sleep(min(1.0, max(0.0, until - time.monotonic())))
        raise VerificationError("Bounded authority retries exhausted")
    api = "https://api.github.com/repos/" + REPOSITORY
    commit_raw = fetch_authority(api + "/commits/" + head + "?per_page=100", CHUNK)
    commit = unique_json(commit_raw)
    require(commit["sha"] == head and len(commit["parents"]) == 1 and
            commit["parents"][0]["sha"] == prep, "Actual commit has the wrong preparation parent")
    files = commit["files"]
    require(len(files) == 2 and {row["filename"] for row in files} == {act_path, claim_path} and
            all(row["status"] == "added" and "previous_filename" not in row for row in files),
            "Commit API must show exactly the two permitted additions")
    raw_base = "https://raw.githubusercontent.com/" + REPOSITORY + "/"
    claim_raw = fetch_authority(raw_base + head + "/" + claim_path, 65536)
    require(fetch_authority(raw_base + prep + "/" + claim_path, 65536, absent=True) is None,
            "The selected source already has a consumed attempt at preparation")
    history = unique_json(fetch_authority(api + "/commits?sha=" + head +
                                         "&path=" + claim_path + "&per_page=2", 2 * CHUNK))
    require(isinstance(history, list) and len(history) == 1 and history[0]["sha"] == head,
            "Consumption history contains an earlier attempt or deletion/recreation")
    claim = unique_json(claim_raw)
    activation_raw = (script_path.parent / "ACTIVATION.json").read_bytes()
    require(claim["activation"] == {"bytes": len(activation_raw),
                                    "sha256": sha_bytes(activation_raw),
                                    "git_blob_sha1": git_blob_sha1(activation_raw)},
            "Consumed record does not pin the complete actual ACT")
    contract = {
        "module": target["module"], "source_pin": target["source_pin"],
        "source_git_sha1": target["source_git_sha1"],
        "audit_pin": target["audit_pin"], "audit_git_sha1": target["audit_git_sha1"],
        "source_review_blob": target["source_review_blob"],
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "target_order": activation["target_order"],
        "maximum_new_targets": activation["maximum_new_targets"],
        "limits": activation["limits"],
        "runner_budget_seconds": activation["runner_budget_seconds"],
        "required_leaf_actions": target.get("required_leaf_stage_order",
                                           ["compile", "default_replay", "full_literal_audit"])
    }
    if "imported_axiom_pin" in target:
        contract["imported_axiom_pin"] = target["imported_axiom_pin"]
        contract["imported_axiom_git_sha1"] = target["imported_axiom_git_sha1"]
    require(claim["schema"] == "p196-github-owner-consumed-source-attempt-v1" and
            claim["status"] == "CONSUMED_FOR_ONE_NATIVE_ATTEMPT" and
            claim["activation_id"] == activation["activation_id"] and
            claim["preparation_commit"] == prep and claim["writer"] == owner["writer"] and
            claim["issued_at_ms"] == owner["issued_at_ms"] and
            claim["expires_at_ms"] == owner["expires_at_ms"] and claim["contract"] == contract,
            "Consumed record does not bind this exact reviewed proof attempt")
    require(claim["serotine_identity_or_fence_claimed"] is False and
            claim["existing_serotine_workflows_modified"] is False and
            claim["bootstrap_failure_refunds_attempt"] is False,
            "Repository authority cannot impersonate Serotine or refund an attempt")
    require(activation["legacy_preflight"]["same_source_active_runs"] == [] and
            activation["legacy_preflight"]["same_source_admission_observed"] is False,
            "Missing explicit legacy-route exclusion")
    exact_write(script_path.parent / "OWNER_AUTHORITY.json",
                (json.dumps({"status": "PASS_ACTUAL_OWNER_PUSH_AND_DURABLE_NEW_CLAIM",
                             "actual_head": head, "preparation": prep,
                             "event_bytes": len(event_raw), "event_sha256": sha_bytes(event_raw),
                             "claim": claim, "claim_bytes": len(claim_raw),
                             "claim_sha256": sha_bytes(claim_raw),
                             "requests": requests, "checked_unix_ns": time.time_ns()},
                            indent=2) + "\n").encode())

def validate_activation(activation, script_path):
    require(activation["enabled"] is True and activation["status"] ==
            "OWNER_APPROVED_ACTUAL196_EXACT_EARLIER_PREFIX_THREE_GATES", "Activation is disabled")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_REF_NAME") == BRANCH == activation["expected_branch"],
            "Wrong existing custody branch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the reviewed push route is allowed")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Automatic reruns are not authorized")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ["GITHUB_SHA"]), "No actual commit identity")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{7,100}", activation["activation_id"]),
            "Invalid unique activation identifier")
    require(re.fullmatch(r"[0-9a-f]{40}", activation["approved_preparation_commit"]),
            "Missing already-existing reviewed preparation commit")
    require(activation["approved_runner_sha256"] == fingerprint(script_path)["sha256"],
            "Current runner is not the approved runner")
    require(activation["target_order"] == [row["module"] for row in TARGETS] and
            activation["maximum_new_targets"] == 1, "Broadened native scope")
    require(activation["physical_custody_sha256"] == PHYSICAL_CUSTODY[1] and
            activation["standard_pins_sha256"] == STANDARD_PINS[1],
            "Wrong accepted-provider or runtime pins")
    require(activation["limits"] == LIMITS and activation["runner_budget_seconds"] == 750,
            "Resource envelope differs from reviewed proposal")
    require(activation["provider_restoration"] == {
        "mode": "EXACT_ACCEPTED_SOURCE_AND_OBJECT_BYTES_ONLY", "accepted_modules": 127,
        "provider_compile_count": 0, "provider_replay_count": 0,
        "new_provider_mathematical_credit": 0}, "Provider rebuilding or replay requested")
    require(activation["required_leaf_actions"] == [
        "compile", "default_replay", "full_literal_audit"],
        "Changed exact three-action target scope")
    for key in ("closed_manifest_pin", "current_control_review_pin", "current_source_review_pin"):
        pin = activation[key]
        require(isinstance(pin, list) and len(pin) == 2 and type(pin[0]) is int and
                0 < pin[0] <= 2 * CHUNK and isinstance(pin[1], str) and
                re.fullmatch(r"[0-9a-f]{64}", pin[1]), "Missing complete current review binding")
    validate_owner_authorization(activation, script_path)
    dedup = activation["deduplication"]
    require(dedup["selected_target_scope_checked"] is True and
            dedup["no_other_selected_target_launch_active"] is True and
            dedup["no_observed_selected_target_acceptance"] is True and
            dedup["original6697_preserved"] is True and
            dedup["original30107_unknown_not_repeated"] is True,
            "Native ownership or interrupted history has not been preserved")
    prior = activation["prior_accounting"]
    require(isinstance(prior, dict) and prior["prior_consumed_seconds"] is None and
            prior["all_research_seconds"] is None and
            prior["original6697_status"] == "FAILED_PRESERVED_EMPTYLOG_TIMEOUT" and
            prior["original30107_status"] == "UNKNOWN_NOT_REPEATED" and
            prior["unknown_historical_remainder"] == "UNQUANTIFIED" and
            prior["historical_engine_target"] == "P196.Direct196Overflow.BThreeFourTenSaturated" and
            prior["selected_target_status"] == "UNENTERED_COMPLETE29_PROOF_REPAIR01_NATIVE_PENDING" and
            prior["selected_target_module"] == TARGETS[0]["module"] and
            prior["selected_target_source_sha256"] == TARGETS[0]["source_pin"][1],
            "Historical unknown cost replaced by an invented exact total")
    known = prior["selected_known_lower_bound_seconds"]
    require(isinstance(known, str) and re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", known) and
            Decimal(known).is_finite() and Decimal(known) == Decimal("0"),
            "Only the new consolidated source is unentered; both prior EarlierHead durations stay unknown and both source claims spent")
    require(prior.get("donor_296_history") == json.loads("{\"kind\":\"ACTUAL296REPAIR02_DONOR_HISTORY_RETAINED_NO_NEW_TARGET_CHARGE\",\"module\":\"Actual196FiveNineEightTwoStepPredecessorCore\",\"original_failure\":{\"run_id\":52838265803,\"job_id\":163565020006,\"head\":\"2543cd9035304bf8cfabef3e3152636864f5788e\",\"attempt\":1,\"source_git_blob_sha1\":\"6ac5f91ae8ec8332890b8020238643ffab15f597\",\"source_sha256\":\"0e32feda83c468cddf43ac4d6574b5cd89bd44be1aeaa2cb9954a078f59be88c\",\"consumed_activation_git_blob_sha1\":\"9a2838af0fb87f3a235b38a60caee5e35a0fac96\",\"receipt_pin\":{\"bytes\":732900,\"sha256\":\"698342d47a6666738771ef2f378646d8d6855aa1e553166e97a7eac352dc3862\",\"git_blob_sha1\":\"5d9278002bbfb0f6a21373e1c794d043775679cb\"},\"original_artifact_id\":18276033299,\"original_artifact_bytes\":2940353,\"original_artifact_sha256\":\"4e24caafd7756c5e8a8c63bb46d6824bfe6d9383bf9da356ebf36988b4ed262b\",\"full_compiler_log\":{\"bytes\":7566,\"sha256\":\"ef1da9afa7e423ef0b98f54338ac4ca1417de99cbb86098a22459b34b30b3b62\",\"git_blob_sha1\":\"dee0da86c79c19493a64325bb44b6d630e3c147c\"},\"whole_seconds\":\"53.106683204\",\"status\":\"FAILED_NATIVE_COMPLETE_RECEIPT_RECOVERED\",\"charged_once\":true,\"accepted_targets\":[],\"original_claim_permanently_consumed\":true,\"refund\":false},\"repair01_failure\":{\"run_id\":52844145413,\"job_id\":163585032093,\"head\":\"8b00deabf1468985cb8cdf98f5d4c0ed8b4a8990\",\"attempt\":1,\"source_git_blob_sha1\":\"33bac943bc586d7205fb0f461ac1badcc153dbcb\",\"source_sha256\":\"e886decfbf581a5d28eacea98e83b77781aa4fddeedeecbcf46cf1a77ec5b3fc\",\"consumed_activation\":{\"bytes\":30191,\"sha256\":\"8ebae5b23e87919ca1ebaf82c056d079a49dc55dcae53778be53b17fd8f20031\",\"git_blob_sha1\":\"5d4ae2e25ffa9a388a7bbbb1c4d55ac411a8acf1\",\"mode\":\"100644\"},\"receipt_pin\":{\"bytes\":737485,\"sha256\":\"953027bed02ea5f2757bd46ca80b6c70a4113a1be08449b56366b90a8d075a57\",\"git_blob_sha1\":\"786f79e0fa8393918555dc6704138e47d40eff93\",\"mode\":\"100644\"},\"compiler_log\":{\"bytes\":1933,\"sha256\":\"33d941225935f85a16391cfed3b4c3cb3d858e9650a6bc0ec9692609ff1f1336\",\"git_blob_sha1\":\"436664b43ba71b186addb1ec9d4ea5d41b1578de\",\"mode\":\"100644\"},\"whole_seconds\":\"77.041241792\",\"compile_seconds_included\":\"5.869359451\",\"status\":\"FAILED_REPAIR01_STRICT_LINTER_ZERO_ADMISSION\",\"claimed_source_permanently_consumed\":true,\"charged_once\":true,\"refunded\":false,\"preservation\":{\"commit\":\"303b712bf30f4210d66a7e7dea771c698ea73da5\",\"path\":\"research/checkpoints/actual196-five-nine-eight-two-step-predecessor-native-repair01-failed/ROOT_FAILURE_PRESERVATION.json\",\"bytes\":3296,\"sha256\":\"66e96a2caa86289bdf99aefee2f6c0e209a1945984b93857f73a1593efffebf8\",\"git_blob_sha1\":\"bd347c04c1909b8d3386000721f4b7fdc49e0d43\",\"mode\":\"100644\"},\"counted_once_ledger\":{\"commit\":\"303b712bf30f4210d66a7e7dea771c698ea73da5\",\"path\":\"research/checkpoints/actual196-five-nine-eight-two-step-predecessor-native-repair01-failed/CURRENT_ROOT_LEDGER.json\",\"bytes\":6648,\"sha256\":\"602bf02399801c528c711ad8fcf010feaa3d4385ca2104bb3fd954e0affeb89f\",\"git_blob_sha1\":\"604566122965f4f5aefebd66019e3f096495d95e\",\"mode\":\"100644\"}},\"accepted_repair02\":{\"admission\":{\"commit\":\"15f332966f85a2f1bb9b21af292f4bfe4612af58\",\"path\":\"research/checkpoints/actual196-five-nine-eight-two-step-predecessor-native-repair02-admitted/ROOT_COMPONENT_ADMISSION.json\",\"bytes\":16432,\"sha256\":\"d2b4b460cbbf02cef76d23f2fa4e65c1e8d18d6c9aadd5bd0f03ccb379408be1\",\"git_blob_sha1\":\"5fe8a975bb6c78ba63e1e2dbf72891b184de2e3a\",\"mode\":\"100644\"},\"head\":\"ab83d39ee96da493ea579a3a722552f35a25a8c4\",\"run_id\":52847562347,\"job_id\":163596707918,\"whole_seconds\":\"72.929366028\",\"charged_once\":true,\"source_claim_permanently_consumed\":true},\"known_donor_whole_seconds\":\"203.077291024\",\"charged_to_current_target\":false,\"refunded\":false,\"all_time_exact_total\":null}"),
            "Both failed296 attempts and the actually admitted repair02 donor remain charged once")
    require(prior.get("earlier_head_original_pre_native_failure") == json.loads("{\"kind\":\"EXACT_PREVIOUS_EARLIER_HEAD_PRE_NATIVE_FAILURE_RETAINED\",\"run_id\":52852304701,\"job_id\":163612735040,\"head\":\"1120232008ddb863b0d3d71ef9725ffcbda1b635\",\"attempt\":1,\"source\":{\"bytes\":8408,\"sha256\":\"d252c059887e84ef2691b952ca49b0a9d1ab7107339ec51929cdc3fd82f75771\",\"git_blob_sha1\":\"611930cada50e5043c4b93d3ea5b7e3ab5da2921\",\"mode\":\"100644\"},\"full_literal_audit\":{\"bytes\":3784,\"sha256\":\"0320e63d8ee6fbe9e0ee12f6878a555eed72a91dec71e41b67bc6e1c5827258c\",\"git_blob_sha1\":\"e8747d85146f3ecb6fe199720e93ec9403899e24\",\"mode\":\"100644\"},\"consumed_activation\":{\"bytes\":34280,\"sha256\":\"7976982941860a06c98909a25424cdcb41b78b8228f5fa374b2c0bc201ab51f8\",\"git_blob_sha1\":\"82b46339e33a0fdd353300be590a4287481333d1\",\"mode\":\"100644\"},\"permanent_source_claim\":\"research/checkpoints/owner-native-verification/claims/d252c059887e84ef2691b952ca49b0a9d1ab7107339ec51929cdc3fd82f75771.json\",\"source_claim_spent\":true,\"original_source_retry_authorized\":false,\"status\":\"FAILED_MISSING_RUNTIME_PIN_ALIAS_NO_MATHEMATICAL_ADMISSION\",\"failure_record\":{\"bytes\":2493,\"sha256\":\"7e8373ea47b5211a9efc7a4c80a5ace59789c11d3a29b845a5646b20cb0d4f1d\",\"git_blob_sha1\":\"24f147a359494efb483b1e7657f3ff22d35995b7\",\"mode\":\"100644\"},\"original_runner\":{\"bytes\":147283,\"sha256\":\"259dfbb3239522e23aa1393455323ce16a5116e3e5a63fcab1eddb95ee8c0580\",\"git_blob_sha1\":\"e72c4939e346370e3e476557e7ef3513df7d11b9\",\"mode\":\"100644\"},\"original_workflow\":{\"bytes\":7251,\"sha256\":\"c1690f28312b7da061590fcff606e4b2af69fc5ef637d7cbad73434d861bb9ba\",\"git_blob_sha1\":\"7c4a4d975e0d82098410667891ae8b7a6f537fb0\",\"mode\":\"100644\"},\"original_installation\":{\"bytes\":19442,\"sha256\":\"92fe197f326227cf21845ad74eebfc8a63dde0feeca247f5dc66a3ba8139adcf\",\"git_blob_sha1\":\"004a471559932713461f2c9eb99fc9dee4b0491e\",\"mode\":\"100644\"},\"original_artifact\":{\"id\":18283355904,\"bytes\":1386392,\"sha256\":\"5dba0d25e5e049ec711695159d0e567431139c50f4069b33a18c7866b86ceb09\",\"files\":14},\"whole_control_seconds\":null,\"unknown_duration\":\"UNQUANTIFIED_PENDING_COMPLETE_ORIGINAL_ARTIFACT_RECEIPT\",\"native_proof_started\":false,\"refunded\":false,\"new_source_charge_in_this_preparation\":false}"),
            "The original EarlierHead claim stays spent; its unknown duration cannot be zeroed or refunded")
    require(prior.get("exact_prefix_provider_transport_failure") == json.loads("{\"kind\":\"EXACT_PREVIOUS_PREFIX_PROVIDER_TRANSPORT_FAILURE_RETAINED\",\"preservation\":{\"publication\":\"c2e5088f7f8be1db4d30540c56fb56516301a464\",\"root\":\"research/checkpoints/actual196-five-nine-eight-exact-earlier-prefix-provider-transport-failed\",\"pin\":{\"bytes\":3832,\"sha256\":\"74b46b92148416e18fbb0367d764efd082b48638b5dd7c6037ed855ae9349f0f\",\"git_blob_sha1\":\"7290a7d97956235bfc499a969df064540a6c0265\",\"mode\":\"100644\"}},\"original_record\":{\"schema\":\"p196-exact-pre-native-failure-preservation-v1\",\"status\":\"FAILED_SELECTED_PROVIDER_TRANSPORT_BEFORE_LEAN_ZERO_ADMISSION\",\"source\":{\"bytes\":14372,\"sha256\":\"8c203720f29e1305669f1f26f496f5129d86ddafb9f394cec4cb4baa76a73cb0\",\"git_blob_sha1\":\"2e16089134cac44fca303684c51f9f5f43542d33\",\"mode\":\"100644\"},\"full_literal_audit\":{\"bytes\":6973,\"sha256\":\"b3820aa94f96e93f4f539c8548fb6a84dd50db77bad96381ea86b6b62de175ab\",\"git_blob_sha1\":\"6cf94be77a68cb173db5e27213dfb91e78b6c75a\",\"mode\":\"100644\"},\"head\":\"aed8315d1868a0c28449baa105eac25c4f2ac03c\",\"preparation\":\"c5e19cb9cf7171708f812dee8867106c412bc808\",\"run_id\":52861400134,\"job_id\":163643568549,\"attempt\":1,\"activation\":{\"bytes\":46059,\"sha256\":\"bfcdbb37abbafe547111ea8c88380e8f388506ed6f88ab3fca6a765c1f8b7b56\",\"git_blob_sha1\":\"425926bfbb9b7ff4d7cdee6d0430490d983b6f17\",\"mode\":\"100644\"},\"claim\":{\"bytes\":2420,\"sha256\":\"0bf6f709c08b4dc264797d8b56475f4d835d4d02709da7df58c186d108413022\",\"git_blob_sha1\":\"9ce14b1be60c529e47012ba6a857aa682e3ced21\",\"mode\":\"100644\"},\"complete_job_log\":{\"path\":\"research/checkpoints/actual196-five-nine-eight-exact-earlier-prefix-provider-transport-failed/COMPLETE_JOB.log\",\"bytes\":16958,\"sha256\":\"39b2be12f2ebaebbe0d2bf09fb7243f4a5f01c3abd6ba2db9835d8c19afba62e\",\"git_blob_sha1\":\"739ff9275da2fd5746d8bc0218f1cd7f4df83b15\",\"mode\":\"100644\"},\"artifact\":{\"id\":18285084256,\"name\":\"p196-owner-actual196-exact-earlier-prefix-native-52861400134-1\",\"size_in_bytes\":2274222,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/18285084256\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/18285084256/zip\",\"expired\":false,\"created_at\":\"2026-12-30T23:24:13Z\",\"expires_at\":\"2027-03-30T23:23:22Z\",\"updated_at\":\"2026-12-30T23:24:13Z\",\"digest\":\"sha256:2acdc49d102538d1faeb0f4aa86a34393e6619d08683965381d4608ae8bd0d8d\",\"workflow_run\":{\"id\":52861400134,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"main\",\"head_sha\":\"aed8315d1868a0c28449baa105eac25c4f2ac03c\"}},\"actual_error\":\"Unselected original uncompressed Base64 object\",\"error_site\":{\"runner\":{\"bytes\":150715,\"sha256\":\"8b58a7b8416aaee94e4aa3d453d773f7b7cc963981a5e06f366769834c988320\",\"git_blob_sha1\":\"770dfcc80388a9fc73771da4c4568a86f15e8c70\",\"mode\":\"100644\"},\"method\":\"decode_historical\",\"codec\":\"concat-base64\",\"allowlist\":[\"P196.Actual196TwoFourteenOuterOneZeroCorrelation\",\"P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext\",\"P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor\"]},\"missing_selected_admitted_donor\":\"Actual196FiveNineEightTwoStepPredecessorCore\",\"diagnostic_basis\":\"The exact selected127-provider plan includes the admitted296r2 donor as concat-base64; decode_historical omitted it from the explicit allowlist. The actual exception stack enters restore_providers before any Lean toolchain download, unpack, checker build or leaf compilation in execute.\",\"known_leaf_execution_started\":false,\"whole_control_seconds\":null,\"complete_public_receipt\":\"NOT_EXPORTED; OPTIONAL_EXPORT_NOT_COMPLETED\",\"no_mathematical_admission\":true,\"permanent_source_claim_spent\":true,\"automatic_retry_or_refund\":false,\"continuation\":\"Consolidate genuinely new a=1 and high-eleven ancestry results with the retained exact-prefix declarations, and explicitly pin the already admitted donor transport in the successor controller.\",\"full_conjecture\":\"UNRESOLVED\"},\"permanent_source_claim\":\"research/checkpoints/owner-native-verification/claims/8c203720f29e1305669f1f26f496f5129d86ddafb9f394cec4cb4baa76a73cb0.json\",\"whole_control_seconds\":null,\"source_claim_spent\":true,\"refunded\":false,\"charge_in_this_preparation\":false}"),
            "The failed exact-prefix source claim stays spent; its unknown transport duration cannot be zeroed or refunded")
    require(isinstance(prior.get("historical_evidence"), list) and prior["historical_evidence"],
            "Missing historical receipt locators")
    require(activation["artifact_transport"] == {
        "repository": REPOSITORY, "artifact_id": 17973092001,
        "permission": "actions:read", "token_forwarded_on_redirect": False,
        "signed_redirect_urls_logged": False}, "Artifact transport control changed")

def emit_leaf_failure_excerpt(report, evidence):
    """Best-effort Actions visibility only; original full logs remain mandatory."""
    try:
        statuses = {"FAILED_ACTUAL_STAGE", "FAILED_QUERY_VALIDATION",
                    "FAILED_SUBPROCESS_EXCEPTION"}
        for row in report.get("stages", []):
            label, status = row.get("label"), row.get("status")
            if row.get("role") != "leaf" or status not in statuses:
                continue
            if not isinstance(label, str) or not re.fullmatch(r"[A-Za-z0-9_.-]{1,200}", label):
                continue
            code = row.get("returncode")
            if not isinstance(code, int) or isinstance(code, bool):
                code = None
            ns = row.get("stage_elapsed_ns")
            if not isinstance(ns, int) or isinstance(ns, bool) or ns < 0:
                ns = None
            charge = row.get("stage_elapsed_seconds")
            if not isinstance(charge, str) or not re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", charge):
                charge = None
            log = evidence / "logs" / (label + ".log")
            try:
                with log.open("rb") as stream:
                    raw = stream.read(16 * 1024)
                text = raw.decode("utf-8", errors="replace")
            except OSError:
                raw, text = b"", "[LEAF_LOG_UNAVAILABLE]"
            safe_lines = []
            for line in text.splitlines():
                if re.search(r"(?i)(authorization|bearer|BEGIN .*PRIVATE KEY|"
                             r"(?:password|passwd|credentials?|secret|token|cookie|"
                             r"access[_ -]?key|private[_ -]?key)\s*[:=]|"
                             r"gh[pousr]_[A-Za-z0-9]|github_pat_|AKIA[0-9A-Z]{16})", line):
                    safe_lines.append("[REDACTED_SENSITIVE_LINE]")
                else:
                    safe_lines.append(re.sub(r"(?i)[a-z][a-z0-9+.-]*://\S+",
                                             "[REDACTED_URL]", line))
            safe_text = "\n".join(safe_lines)
            total = row.get("log", {}).get("bytes")
            if not isinstance(total, int) or isinstance(total, bool) or total < 0:
                total = None
            summary = {"status": status, "label": label, "returncode": code,
                       "charge_scope": "closed_leaf_stage",
                       "stage_elapsed_ns": ns, "stage_elapsed_seconds": charge,
                       "source_log_bytes_read": len(raw), "source_log_bytes_total": total}
            def rendered(count):
                item = {**summary, "log_excerpt": safe_text[:count],
                        "excerpt_truncated": count < len(safe_text) or
                        (total is not None and total > len(raw))}
                return "P196_LEAF_FAILURE " + json.dumps(
                    item, ensure_ascii=True, sort_keys=True).replace("::", "\\u003a\\u003a")
            low, high = 0, len(safe_text)
            while low < high:
                middle = (low + high + 1) // 2
                if len(rendered(middle).encode("ascii")) + 1 <= 16 * 1024:
                    low = middle
                else:
                    high = middle - 1
            message = rendered(low)
            if len(message.encode("ascii")) + 1 <= 16 * 1024:
                print(message, flush=True)
            return
    except Exception:
        # Visibility cannot change gate results, cleanup, original logs or admission.
        return

def emit_public_admitted_evidence(evidence, targets, provider_modules):
    """Read-only, optional transport after finalization; no gate or receipt edits."""
    import base64 as b64
    import hashlib as hh
    import json as jj
    import os as oo
    import re as rr
    import select as ss
    import stat as st
    import time as tt
    from urllib.parse import parse_qsl, urlsplit, urlunsplit

    PREFIX = b"P196_PUBLIC_EVIDENCE_V1 "
    MAX_BUNDLE, MAX_RECORD, RAW_CHUNK = 16 * 1024 * 1024, 600000, 32768
    deadline = tt.monotonic() + 10.0
    root_fd = output_fd = old_blocking = bundle_id = None
    secret_pattern = rr.compile(
        rb"(?i)(?:-----BEGIN [A-Z ]*PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{12,}|"
        rb"gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|"
        rb"(?:authorization|proxy-authorization)\s*[:=]\s*(?:bearer|basic)\s+\S+|"
        rb"(?:password|passwd|client_secret|access_token|private_key)"
        rb"\s*[:=]\s*[\"']?[A-Za-z0-9_+/=-]{8,})")
    secret_keys = {"authorization", "proxy-authorization", "password", "passwd",
                   "secret", "token", "cookie", "access_token", "client_secret",
                   "private_key", "credentials"}

    def need(ok):
        if not ok:
            raise ValueError("PUBLIC_EXPORT_REJECTED")

    def remaining():
        seconds_left = deadline - tt.monotonic()
        need(seconds_left > 0)
        return seconds_left

    def pin(raw, mode=None):
        value = {"bytes": len(raw), "sha256": hh.sha256(raw).hexdigest(),
                 "git_blob_sha1": hh.sha1(
                     b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}
        if mode is not None:
            value["permissions"] = mode
        return value

    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result)
            result[key] = value
        return result

    def line(value):
        raw = PREFIX + jj.dumps(value, ensure_ascii=True, sort_keys=True,
                                separators=(",", ":")).encode("ascii") + b"\n"
        need(len(raw) <= MAX_RECORD)
        return raw

    def open_root():
        path = oo.fspath(evidence)
        need(isinstance(path, str) and path.startswith("/") and len(path) <= 4096)
        parts = path.split("/")
        need(all(part not in (".", "..") for part in parts))
        flags = oo.O_RDONLY | oo.O_DIRECTORY | oo.O_NOFOLLOW | oo.O_CLOEXEC
        fd = oo.open("/", flags)
        try:
            for part in parts:
                if part:
                    nxt = oo.open(part, flags, dir_fd=fd)
                    oo.close(fd)
                    fd = nxt
            return fd
        except BaseException:
            oo.close(fd)
            raise

    def read_fixed(parts):
        need(parts and all(isinstance(p, str) and p not in ("", ".", "..") and
                           "/" not in p and "\0" not in p for p in parts))
        fd = oo.dup(root_fd)
        try:
            for part in parts[:-1]:
                nxt = oo.open(part, oo.O_RDONLY | oo.O_DIRECTORY |
                              oo.O_NOFOLLOW | oo.O_CLOEXEC, dir_fd=fd)
                oo.close(fd)
                fd = nxt
            leaf = oo.open(parts[-1], oo.O_RDONLY | oo.O_NOFOLLOW |
                           oo.O_CLOEXEC | oo.O_NONBLOCK, dir_fd=fd)
            try:
                before = oo.fstat(leaf)
                need(st.S_ISREG(before.st_mode) and 0 <= before.st_size <= MAX_BUNDLE)
                chunks, size = [], 0
                while True:
                    remaining()
                    chunk = oo.read(leaf, min(1024 * 1024, MAX_BUNDLE + 1 - size))
                    if not chunk:
                        break
                    chunks.append(chunk)
                    size += len(chunk)
                    need(size <= MAX_BUNDLE)
                after = oo.fstat(leaf)
                fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_mode")
                need(all(getattr(before, k) == getattr(after, k) for k in fields)
                     and size == before.st_size)
                return b"".join(chunks), st.S_IMODE(before.st_mode)
            finally:
                oo.close(leaf)
        finally:
            oo.close(fd)

    def is_signed(value):
        need(len(value) <= 32768)
        parsed = urlsplit(value)
        if parsed.scheme.lower() not in ("http", "https"):
            return False
        need(parsed.username is None and parsed.password is None)
        keys = [key.casefold() for key, _ in parse_qsl(parsed.query, keep_blank_values=True)]
        keys += [key.casefold() for key, _ in parse_qsl(parsed.fragment, keep_blank_values=True)]
        return any(key in {"sig", "signature", "token", "access_token", "jwt"} or
                   key.startswith(("x-amz-", "x-goog-")) for key in keys)

    def reject_credentials(raw):
        need(secret_pattern.search(raw) is None)
        for match in rr.finditer(rb"https?://[^\s\"'<>\\\x00-\x20]+", raw):
            need(not is_signed(match.group().decode("ascii", errors="strict")))

    def sanitize_receipt(original):
        text = original.decode("utf-8", errors="strict")
        receipt = jj.loads(text, object_pairs_hook=unique)
        replacements, changes = [], []
        for token in rr.finditer(r'"(?:[^"\\]|\\.)*"', text):
            value = jj.loads(token.group())
            if value.startswith(("http://", "https://")) and is_signed(value):
                parsed = urlsplit(value)
                public = urlunsplit((parsed.scheme, parsed.netloc, parsed.path, "", ""))
                changes.append({
                    "original_url_sha256": hh.sha256(value.encode("utf-8")).hexdigest(),
                    "original_url_bytes": len(value.encode("utf-8")),
                    "public_url": public,
                    "public_url_sha256": hh.sha256(public.encode("utf-8")).hexdigest(),
                    "removed_components": [key for key, present in
                                           (("query", parsed.query), ("fragment", parsed.fragment))
                                           if present],
                    "original_json_character_span": [token.start(), token.end()]})
                replacements.append((token.start(), token.end(), jj.dumps(public, ensure_ascii=True)))
        public_text = text
        for start, end, replacement in reversed(replacements):
            public_text = public_text[:start] + replacement + public_text[end:]
        raw = public_text.encode("utf-8")
        stack = [jj.loads(public_text, object_pairs_hook=unique)]
        while stack:
            value = stack.pop()
            if isinstance(value, dict):
                for key, item in value.items():
                    if key.casefold() in secret_keys:
                        need(item in (None, False, "", "[REDACTED]"))
                    stack.append(item)
            elif isinstance(value, list):
                stack.extend(value)
            elif isinstance(value, str):
                reject_credentials(value.encode("utf-8"))
        reject_credentials(raw)
        return receipt, raw, changes

    def check_pin(raw, mode, expected):
        actual = pin(raw, mode)
        need(all(actual[key] == expected[key] for key in ("bytes", "sha256", "permissions")))
        return actual

    def write_all(raw):
        view = memoryview(raw)
        while view:
            _, ready, _ = ss.select([], [output_fd], [], remaining())
            need(bool(ready))
            try:
                count = oo.write(output_fd, view)
            except BlockingIOError:
                continue
            need(count > 0)
            view = view[count:]

    try:
        need(isinstance(targets, list) and 1 <= len(targets) <= 8)
        names = [spec["module"] for spec in targets]
        need(len(set(names)) == len(names) and all(
            isinstance(name, str) and len(name) <= 200 and
            rr.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name)
            for name in names))
        need(not (set(names) & set(provider_modules)))
        root_fd = open_root()
        original, receipt_mode = read_fixed(("LEAN_VERIFICATION.json",))
        receipt, public, redactions = sanitize_receipt(original)
        need(receipt["target_order"] == names and
             receipt["final_input_integrity_errors"] == [] and
             receipt["runtime_inputs_unchanged"] is True and
             type(receipt["terminal_observed_unix_ns"]) is int and
             receipt["terminal_observed_unix_ns"] > 0 and
             receipt["provider_reconstruction_attempts"] == 0 and
             receipt["accepted_provider_stage_reruns_started"] == 0 and
             receipt["accepted_provider_replays_started"] == 0 and
             receipt["accepted_source_recompilations_started"] == 0 and
             receipt["provider_verification_is_repeated"] is False)
        admitted = receipt["accepted_modules"]
        need(isinstance(admitted, list) and
             admitted == receipt["component_verified_prefix"] and
             admitted == names[:len(admitted)])
        # This DATA-only successor also transports the finalized receipt when no target was admitted.
        components = receipt["modules"]
        need([row["module"] for row in components] == names)
        files = [{"path": "public/LEAN_VERIFICATION.redacted.json",
                  "role": "complete_public_receipt", "module": None,
                  "data": public, "identity": pin(public, receipt_mode)}]
        total_raw = len(public)
        for index, spec in enumerate(targets):
            module = spec["module"]
            if module not in admitted:
                component = components[index]
                need(component["accepted"] is False)
                base = str(index + 1).zfill(2) + "_" + module
                # DATA-only logs from completed attempts; never export an unadmitted object.
                for suffix, kind in (
                    ("compile", "compile"),
                    ("default_same_object_replay", "default_replay"),
                    ("full_literal_audit", "full_literal_audit")
                ):
                    label = base + "_" + suffix
                    stages = [row for row in receipt["stages"] if row["label"] == label]
                    need(len(stages) <= 1)
                    if not stages:
                        continue
                    stage = stages[0]
                    need(stage["role"] == "leaf" and stage["kind"] == kind and
                         stage["status"] in ("PASS", "FAILED_ACTUAL_STAGE",
                                             "FAILED_QUERY_VALIDATION",
                                             "FAILED_SUBPROCESS_EXCEPTION") and
                         type(stage["terminal_observed_unix_ns"]) is int and
                         stage["terminal_observed_unix_ns"] > 0)
                    path = "logs/" + label + ".log"
                    need(stage["log"]["path"] == path)
                    raw, mode = read_fixed(("logs", label + ".log"))
                    got = check_pin(raw, mode, stage["log"])
                    reject_credentials(raw)
                    files.append({"path": path, "role": "unadmitted_" + kind + "_log",
                                  "module": module, "data": raw, "identity": got})
                    total_raw += len(raw)
                    need(total_raw <= MAX_BUNDLE)
                continue
            component = components[index]
            need(component["accepted"] is True and
                 component["status"] == "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT" and
                 component["source_query_count"] == len(spec["source_queries"]) and
                 component["full_audit_query_count"] == len(spec["audit_queries"]) and
                 component["source_query_outputs"] == len(spec["source_queries"]) and
                 component["audit_query_outputs"] == len(spec["audit_queries"]) and
                 component["full_literal_declarations"] == spec["literal_declarations"])
            base = str(index + 1).zfill(2) + "_" + module
            for suffix, kind, query_status in (
                ("compile", "compile", "PASS_ALL_ORDERED_QUERIES"),
                ("default_same_object_replay", "default_replay", "NOT_EVALUATED"),
                ("full_literal_audit", "full_literal_audit", "PASS_ALL_ORDERED_QUERIES")
            ):
                label = base + "_" + suffix
                stages = [row for row in receipt["stages"] if row["label"] == label]
                need(len(stages) == 1)
                stage = stages[0]
                need(stage["role"] == "leaf" and stage["kind"] == kind and
                     stage["status"] == "PASS" and type(stage["returncode"]) is int and
                     stage["returncode"] == 0 and stage["query_status"] == query_status and
                     stage["timed_out"] is False and stage["measured_cpu_overrun"] is False and
                     stage["measured_wall_overrun"] is False and
                     stage["output_limit_exceeded"] is False and
                     stage["protected_unchanged"] is True)
                path = "logs/" + label + ".log"
                need(stage["log"]["path"] == path)
                raw, mode = read_fixed(("logs", label + ".log"))
                got = check_pin(raw, mode, stage["log"])
                reject_credentials(raw)
                files.append({"path": path, "role": kind + "_log", "module": module,
                              "data": raw, "identity": got})
                total_raw += len(raw)
                need(total_raw <= MAX_BUNDLE)
            parts = module.split(".")
            path = "objects/" + "/".join(parts) + ".olean"
            objects = [row for row in receipt["generated_objects_preserved"]
                       if row["module"] == module]
            need(len(objects) == 1 and objects[0]["component_accepted"] is True and
                 objects[0]["path"] == path)
            raw, mode = read_fixed(tuple(["objects"] + parts[:-1] + [parts[-1] + ".olean"]))
            got = check_pin(raw, mode, objects[0])
            check_pin(raw, mode, component["compiled_object"])
            reject_credentials(raw)
            files.append({"path": path, "role": "admitted_leaf_object", "module": module,
                          "data": raw, "identity": got})
            total_raw += len(raw)
            need(total_raw <= MAX_BUNDLE)
        inventory = []
        for index, item in enumerate(files):
            count = max(1, (len(item["data"]) + RAW_CHUNK - 1) // RAW_CHUNK)
            inventory.append({"file_index": index, "path": item["path"],
                              "role": item["role"], "module": item["module"],
                              "chunk_count": count, **item["identity"]})
        manifest = {
            "schema": "p196-public-admitted-evidence-v1",
            "admitted_modules": admitted, "target_order": names,
            "original_receipt": pin(original, receipt_mode),
            "public_receipt": pin(public, receipt_mode),
            "receipt_redactions": redactions, "files": inventory,
            "file_count": len(files), "total_raw_bytes": total_raw,
            "total_chunks": sum(row["chunk_count"] for row in inventory),
            "maximum_wire_bundle_bytes": MAX_BUNDLE,
            "maximum_record_bytes": MAX_RECORD, "raw_chunk_bytes": RAW_CHUNK,
            "charge_scope": "Optional post-finalization transport; original receipt and charge scope unchanged.",
            "provider_file_exports": 0}
        manifest_raw = jj.dumps(manifest, ensure_ascii=True, sort_keys=True,
                                separators=(",", ":")).encode("ascii")
        bundle_id = hh.sha256(manifest_raw).hexdigest()
        lines = [line({"event": "BEGIN", "bundle_id": bundle_id, "manifest": manifest})]
        for index, item in enumerate(files):
            raw = item["data"]
            for chunk_index in range(inventory[index]["chunk_count"]):
                chunk = raw[chunk_index * RAW_CHUNK:(chunk_index + 1) * RAW_CHUNK]
                lines.append(line({
                    "event": "CHUNK", "bundle_id": bundle_id, "file_index": index,
                    "chunk_index": chunk_index, "chunk_count": inventory[index]["chunk_count"],
                    "file_bytes": len(raw), "file_sha256": item["identity"]["sha256"],
                    "file_git_blob_sha1": item["identity"]["git_blob_sha1"],
                    "raw_bytes": len(chunk), "raw_sha256": hh.sha256(chunk).hexdigest(),
                    "base64": b64.b64encode(chunk).decode("ascii")}))
        wire_before_end = sum(map(len, lines))
        stream_hash = hh.sha256()
        for record in lines:
            stream_hash.update(record)
        lines.append(line({
            "event": "END", "bundle_id": bundle_id, "manifest_sha256": bundle_id,
            "files": len(files), "chunks": manifest["total_chunks"],
            "wire_bytes_before_end": wire_before_end,
            "stream_sha256_before_end": stream_hash.hexdigest()}))
        need(sum(map(len, lines)) <= MAX_BUNDLE)
        remaining()
        output_fd = oo.dup(1)
        old_blocking = oo.get_blocking(output_fd)
        oo.set_blocking(output_fd, False)
        for record in lines:
            write_all(record)
    except Exception as error:
        # Preserve the runner's existing external cancellation signal semantics.
        if type(error).__name__ == "StoppedBySignal":
            raise
        # No exception text, private URL, receipt fragment or source bytes are printed.
        try:
            if output_fd is None:
                output_fd = oo.dup(1)
                old_blocking = oo.get_blocking(output_fd)
                oo.set_blocking(output_fd, False)
            write_all(line({"event": "FAILED", "bundle_id": bundle_id,
                            "reason": "OPTIONAL_EXPORT_NOT_COMPLETED"}))
        except Exception as fallback_error:
            if type(fallback_error).__name__ == "StoppedBySignal":
                raise
    finally:
        if output_fd is not None:
            try:
                try:
                    if old_blocking is not None:
                        oo.set_blocking(output_fd, old_blocking)
                finally:
                    oo.close(output_fd)
            except OSError:
                pass
        if root_fd is not None:
            try:
                oo.close(root_fd)
            except OSError:
                pass

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    evidence = root / "evidence"
    run = None
    try:
        activation_raw = (evidence / "control/ACTIVATION.json").read_bytes()
        bootstrap_raw = (evidence / "control/BOOTSTRAP.json").read_bytes()
        activation, bootstrap = unique_json(activation_raw), unique_json(bootstrap_raw)
        validate_activation(activation, Path(__file__).resolve())
        closure_raw = (evidence / "control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json").read_bytes()
        custody_raw = (evidence / "control/SELECTED127_DEPENDENCY_PLAN.json").read_bytes()
        review_raw = (evidence / "control/CURRENT_CONTROL_REVIEW.json").read_bytes()
        bind_raw(closure_raw, tuple(activation["closed_manifest_pin"]), "Closed accepted-object manifest")
        bind_raw(custody_raw, PHYSICAL_CUSTODY, "Pinned literal selected127 accepted dependency plan")
        require(git_blob_sha1(custody_raw) == PHYSICAL_CUSTODY_GIT, "Physical custody Git pin changed")
        bind_raw(review_raw, tuple(activation["current_control_review_pin"]), "Current genuine control review")
        source_review_raw = (evidence / "control/CURRENT_SOURCE_REVIEW.json").read_bytes()
        bind_raw(source_review_raw, tuple(activation["current_source_review_pin"]), "Current exact EarlierHead source review")
        closure, custody = unique_json(closure_raw), unique_json(custody_raw)
        validate_closed_manifest(closure, custody)
        exact_write(evidence / "control/ACTIVATION_CONSUMED.json",
                    (json.dumps({"activation_id": activation["activation_id"],
                                 "actual_commit": os.environ["GITHUB_SHA"],
                                 "run_id": os.environ["GITHUB_RUN_ID"],
                                 "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                                 "consumed_unix_ns": time.time_ns(),
                                 "activation_sha256": sha_bytes(activation_raw)},
                                indent=2) + "\n").encode())
        run = Run(root, activation, bootstrap, closure, custody)
        def interrupted(signum, _frame):
            if run.active_pid is not None:
                run.stop_group(run.active_pid, signal.SIGKILL)
            raise StoppedBySignal("Parent received signal " + str(signum))
        signal.signal(signal.SIGTERM, interrupted)
        signal.signal(signal.SIGINT, interrupted)
        run.execute()
    except BaseException as error:
        failure = {"status": "FAILED_ATTEMPT_PREFIX_REQUIRES_FINAL_BINDINGS",
                   "error_type": type(error).__name__, "error": str(error),
                   "traceback": traceback.format_exc(), "observed_unix_ns": time.time_ns()}
        atomic_json(evidence / "FAILURE.json", failure)
        if run is not None:
            run.report["failure"] = failure
            run.save()
        else:
            failure["status"] = "FAILED_PREACTIVATION_NO_NATIVE"
            atomic_json(evidence / "PREACTIVATION_FAILURE.json", failure)
        raise
    finally:
        if run is not None:
            emit_leaf_failure_excerpt(run.report, evidence)
            complete = run.finalize()
            try:
                emit_public_admitted_evidence(
                    evidence, TARGETS,
                    [row["module"] for row in run.closure["rows"]])
            except Exception as export_error:
                if type(export_error).__name__ == "StoppedBySignal":
                    raise
            if not complete and "failure" not in run.report:
                raise VerificationError("Final input binding rejected complete component admission")

if __name__ == "__main__":
    main()
