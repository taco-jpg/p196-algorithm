#!/usr/bin/env python3
"""Fifty-eight new Std-only clock-five-cell sources, with original output retention."""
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
BRANCH = "ci/494839-clock-five-cell-std58-source-verification"
WORKFLOW = ".github/workflows/p196_clock_five_cell_std58_source_verification.yml"
GATE = "research/checkpoints/494839-clock-five-cell-std58-source-verification"
SUBJECTS = [
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFiniteDefs",
        "c416d86a5afe87d0039bbc913cb738dd92f6370f"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree",
        "1e7f979bfb623bf4c0bc5c56f1e4a32d330af290"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart00",
        "1ad0fa65b192e22cfdaa6f135b78d903a946a6bb"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart01",
        "849260e850ee655ac4ecc2d709187314ecaae557"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart02",
        "966d31ef4da968391395add060eb0353504b7765"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart03",
        "226a752f550589bbba42908797b185356421a3dc"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart04",
        "daab1dcf399206afac4dff8260633886dc98be04"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart05",
        "e22affba8101f6cdfdb7e929c4b2facdba1b0bdf"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart06",
        "d640697ca09437f4d2162905e80d829623ea9cf5"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart07",
        "c06efc93ead9daac09212afe12987496c58c0dd9"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart08",
        "c970e6ed711c4da26facaf81c5674ea4aeab2313"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart09",
        "e8dd03db73f87a70dd6653daa16e473cd2b471ec"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart10",
        "30921e3ae81d9538f198765a82b4f801bcc9b1bc"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart11",
        "adad5ddfffffeab7e706d7cf682135f749376258"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart12",
        "3ef806c8f2f8879c92df3147d691fd30ca9f1c15"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart13",
        "991ee167959b89f5b2595f3c7bd33b242988a6c0"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart14",
        "2c932b89e837e77f8622c3f88998fd04a9db6f3c"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart15",
        "f4a2c25cc1ace0c8b7aacc019c48d583a1adb08b"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart16",
        "60f990fd23dbdcf5a84a85201804ba8c7c3a9fab"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart17",
        "54d2d15296b36b22594cbd44962c31d689b2c6c7"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart18",
        "1ba577b34c7b027db569b66188a80d8f1d53e637"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart19",
        "9eb69a3b022f6f49c489f6ea1be1b365c125c15f"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart20",
        "7133acf1e06db73a411e0b56c05055ffd5aaf32d"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart21",
        "4e2fe60bcdd0e3b66967fade1b071b305e2ac4d6"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart22",
        "717110459105f9f33f6f0abf6b5a3d3e4ac29e98"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart23",
        "1c88bf01b36eb46564935fc52ac04c8228204ae0"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart24",
        "3413c8e4474ed8bc785c009e160f3b4bfb5a7f75"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart25",
        "9c3b3dd9519c9f98a1d16a077414c96c9194ae67"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart26",
        "f23824ec9323fb490c4b84f32892ffda77d53c2d"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart27",
        "cb1e80a2a9472452472ce3483c62657af66f955c"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart28",
        "d6635287bd7cd011055b4da4c9b335478b5ff209"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart29",
        "246c379afcf31436d2b03f5b39a669809d0b59d5"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart30",
        "bbb7bb11407faf7e84e739dacfd52546eccf5c87"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart31",
        "9e89b78434d93cb4fa0701907a86d50ec452e0a6"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart32",
        "2b165b8c1ce40e45fe3703d01c0cbd1d4fc43efb"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart33",
        "36b4b697fe8324504258ad39d2188d6d543fcd74"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart34",
        "33e3a551252c51aec26b030fc2daba45a6b2041b"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart35",
        "f1224c95d7eec46acfcde17e44b643f1664f4c59"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart36",
        "5a98b036f27a1942d8499066c0c178468f32e7ec"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart37",
        "7ba5e125913ade322cbd55646accc6719e757e1b"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart38",
        "f993dd2da5777edfaa22cd31bfb6e1a3a39af1a4"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart39",
        "9ff7bf1a21137a7309a494145d05b86d14657569"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart40",
        "6b162ac311f2582726fd8485cfbd81cb00730bdc"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart41",
        "f70145cb37055c9c31647d80fb277899b5b4be60"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart42",
        "557d785ed02aa89a911b71d885a1fbdab47c28ac"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart43",
        "920a39870398e788687df2660fa626e4d8f30c00"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart44",
        "142b12b5af61d1f80139e4bcbe8e5bf0fd80e596"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart45",
        "300ecb946c5bd57561ca92b1eafcaae0cb53920d"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart46",
        "319a8eab8c3e55b9570eede94b383cc7d994478c"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart47",
        "cd265e6081e9659b69ba5821885baa3e65fa8d81"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart48",
        "a346135163899f7981b0b01619ed15919a90cbfa"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart49",
        "b54759c34eae7f330179d5313735a4af23c6f3e1"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart50",
        "af5cc0b12f99b9c41520bbc7b7452abfb1495e10"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart51",
        "c0de33f82ab285a5d5595cbca96c619ce9388924"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart52",
        "602c4b6b94875a5af0997974525b8c4e89aaf961"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart53",
        "df9c5b46bd3985e436b1e6e5922ca5a255afbbfb"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart54",
        "5f6c067461bcd4b543dd3a9253b0dad175960e59"
    ],
    [
        "P196.W20ScalarT240.ClockZeroFiveRowSelectedCellFinite",
        "a83fedd7fa22f5dbaa6d44489a3b125c8c4125fc"
    ]
]
PREVIOUS_SOURCE_PINS = {
    "P196.W20ScalarT240.ClockZeroFiveRowCellFiniteDefs": "c416d86a5afe87d0039bbc913cb738dd92f6370f",
    "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree": "1e7f979bfb623bf4c0bc5c56f1e4a32d330af290",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart00": "eabf179973c08d96131ea223a5fa485cc138c436",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart01": "fe11476a9dc001341ca0d345703c469c62922c17",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart02": "d685c31808d36b051ff12a95565921a133d03659",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart03": "5bf4be364be5dae5c8eae4697f2646a8b4549624",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart04": "6ba12e1d2026446702178a2b2110c932301fa3dc",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart05": "58701a821b7eef18002b097a9d1bf198a0a4760c",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart06": "0c706aafb49d036748dc6163abadd22c1637da11",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart07": "93788600f74d0c8c9aa0e05852eeb93a3f8bb462",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart08": "566752cb9ef2c551984877f770f9fdbbcd32e851",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart09": "6b79ae179607b382e3b9b79e3d0e3fa21d411a0a",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart10": "f5849d0a8b0877f7828828f22daf74e2874ec60a",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart11": "1faf7b84161899dce563b85ff6ab11730ae0a7f6",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart12": "9027a00f2e20dff89ec8d59fc935da4fe1cc3839",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart13": "4eab9d2d7f7042543510b4a6c0e62474bb18a1f2",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart14": "03fa9f02e39f054d36dda33eaffb77ab55b1a831",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart15": "e60f561dd4237d980e58adf95ca7bbf71669f196",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart16": "21440b57245e2f856fc7bd836001f35fc66e7057",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart17": "a5ac9b0aa50d0f93c064ce9a83518bb6693b325d",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart18": "fd02caf25afef437b41cdf632144b943277bc66e",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart19": "235d10dedc1208a1e9f51cef729b65b337782ff0",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart20": "8c6a557a636fd6d0e56e557fb102ac3538961d2d",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart21": "575a8582563515c3139ae5435c96b4031814d8f1",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart22": "f87e478ec8b91f258a41f26776966a1dde121171",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart23": "6a14e0e6dd62577ed4ffc8e3f5a307f4e76199f1",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart24": "f4141fe9ea9e8637366ac6578761393adc29fb18",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart25": "592e151046173ac0144aacae8dd4f3c9a2543c09",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart26": "1ef9cae512afeb69c89b3cfb02d9f40c128142fc",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart27": "d6223f13aa94b0f75a0818d2ce56ae251759bae8",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart28": "bcf6d118195f61e5d0fdc8df04e3d1ad2eb48dba",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart29": "f0c330a5f1769bc271080bf2f943115f4c531a9a",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart30": "e8f4c0ec2d798895d37d0be09cfb6c6372fbc7af",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart31": "4714bdac26251ee5f2c95481956f1f8de681a207",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart32": "26b49e23f2b5a60efe8394e8ff82457301269081",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart33": "bcf54e3ea7d56d95f7cf49fc7bedd6897658d41f",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart34": "2a94217552d9571bf15c8156f5fe4e782704c3fe",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart35": "caccba803a7093584a5802566d8f51606cd5114c",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart36": "bc1fcd9eb5493deab3a26794f0388700b634618c",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart37": "7eece7c45004e644ff408757cbc031fd3f3028f8",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart38": "2a9bb8dcca098366b89eada8f115edd2fe1bda2d",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart39": "1c2433f2aa78d58592b477a6b8de3155c0b3ad88",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart40": "16a953eebd0370fbb0de508732675904d930b167",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart41": "150c8274aded8f1bc79dbcd2952e0a4e4619c915",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart42": "8a44c52cc9fff89ddc22a6a8b932f149be112596",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart43": "f4bdff869c5f3a436e0abdea69d21017aac2d817",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart44": "5d14d3505713735ce26b8ffd9397571051f7ced1",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart45": "d5da814d23b9592da49d31f7e032bb8351a24761",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart46": "2953e465ab512dddae2c80f9679d02437b752396",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart47": "a314bb3e715aabdec643f58c4cbb9fbd2e879970",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart48": "4adddc631cdad219b131299c702293fc51b7277e",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart49": "effa5fc8eb71aa8a09e9b46748437fb98ef71f70",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart50": "d776b60158eee7bef26015b32d85f9448ebae085",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart51": "754a740f448a19cc48fc06b79a9b5cb2c3e64bc9",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart52": "d3b1301f66d453b7c8071e50a48bdfec7f3739cb",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart53": "a8449b4caa1771d2f1b7ce430a6b67e5d403430a",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart54": "1ac3ad2f7d5971c1f40f67d942230bcb4b18f0ea",
    "P196.W20ScalarT240.ClockZeroFiveRowSelectedCellFinite": "a83fedd7fa22f5dbaa6d44489a3b125c8c4125fc"
}
EXPECTED_IMPORTS = {
    "P196.W20ScalarT240.ClockZeroFiveRowCellFiniteDefs": [
        "Std"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFiniteDefs"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart00": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart01": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart02": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart03": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart04": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart05": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart06": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart07": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart08": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart09": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart10": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart11": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart12": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart13": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart14": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart15": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart16": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart17": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart18": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart19": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart20": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart21": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart22": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart23": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart24": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart25": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart26": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart27": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart28": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart29": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart30": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart31": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart32": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart33": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart34": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart35": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart36": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart37": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart38": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart39": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart40": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart41": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart42": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart43": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart44": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart45": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart46": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart47": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart48": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart49": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart50": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart51": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart52": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart53": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart54": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowSelectedCellFinite": [
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart00",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart01",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart02",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart03",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart04",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart05",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart06",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart07",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart08",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart09",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart10",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart11",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart12",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart13",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart14",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart15",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart16",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart17",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart18",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart19",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart20",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart21",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart22",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart23",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart24",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart25",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart26",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart27",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart28",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart29",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart30",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart31",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart32",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart33",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart34",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart35",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart36",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart37",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart38",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart39",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart40",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart41",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart42",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart43",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart44",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart45",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart46",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart47",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart48",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart49",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart50",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart51",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart52",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart53",
        "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart54"
    ]
}
EXPECTED_AXIOM_COMMANDS = {
    "P196.W20ScalarT240.ClockZeroFiveRowCellFiniteDefs": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.closed_impossible"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.CaseTree.membership_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart00": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part00.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart01": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part01.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart02": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part02.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart03": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part03.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart04": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part04.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart05": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part05.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart06": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part06.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart07": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part07.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart08": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part08.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart09": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part09.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart10": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part10.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart11": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part11.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart12": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part12.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart13": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part13.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart14": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part14.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart15": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part15.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart16": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part16.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart17": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part17.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart18": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part18.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart19": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part19.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart20": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part20.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart21": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part21.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart22": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part22.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart23": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part23.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart24": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part24.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart25": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part25.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart26": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part26.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart27": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part27.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart28": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part28.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart29": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part29.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart30": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part30.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart31": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part31.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart32": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part32.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart33": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part33.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart34": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part34.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart35": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part35.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart36": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part36.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart37": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part37.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart38": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part38.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart39": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part39.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart40": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part40.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart41": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part41.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart42": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part42.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart43": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part43.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart44": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part44.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart45": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part45.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart46": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part46.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart47": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part47.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart48": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part48.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart49": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part49.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart50": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part50.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart51": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part51.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart52": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part52.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart53": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part53.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart54": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.Part54.tree_closed"
    ],
    "P196.W20ScalarT240.ClockZeroFiveRowSelectedCellFinite": [
        "W20ScalarT240.ClockZeroFiveRowCellFinite.selected_tree_closed",
        "W20ScalarT240.ClockZeroFiveRowCellFinite.selected_cell_impossible"
    ]
}
SOURCE_REVIEW = {
    "git_blob": "0462762bd5334a486ca92211eb71576f408f710e",
    "bytes": 3880,
    "sha256": "c11157925994c486e14eede53c5c38b918b41eb6cd29bb076a96d042d8944ce3"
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
    require(spec["archive_sha256"] == "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
            "pinned official archive digest")
    require(sha.hexdigest() == spec["archive_sha256"], "official archive exact digest")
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

def audit_axioms(text, module, commands):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         re.MULTILINE)
    records = []
    for match in pattern.finditer(text):
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        require(set(axioms) <= ALLOWED_AXIOMS, "unapproved axiom")
        records.append({"declaration": match.group(1), "axioms": axioms})
    require(len(records) == len(commands), "axiom-print count")
    require(module in EXPECTED_AXIOM_COMMANDS and commands == EXPECTED_AXIOM_COMMANDS[module],
            "source-bound fully qualified axiom commands")
    for record, expected in zip(records, commands):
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
    header = {"schema": "p196-clock-five-cell-std58-retained-text-parts-v1", "kind": kind, "module": module,
              "whole": whole, "parts": count, "part_byte_limit": 262144}
    def emit(marker, value):
        raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        print(marker + base64.b64encode(raw).decode(), flush=True)
    emit("P196_CLOCK_FIVE_CELL_STD58_RETAINED_BEGIN_BASE64=", header)
    parts = []
    for index in range(count):
        chunk = data[index * 262144:(index + 1) * 262144]
        part = {"index": index, **pin_bytes(chunk)}
        emit("P196_CLOCK_FIVE_CELL_STD58_RETAINED_PART_BASE64=",
             {**header, "part": part, "content_base64": base64.b64encode(chunk).decode()})
        parts.append(part)
    complete = {**header, "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "part_pins": parts, "log_emitted": True}
    emit("P196_CLOCK_FIVE_CELL_STD58_RETAINED_END_BASE64=", complete)
    return complete

def validate_scope(manifest):
    require(manifest["schema"] == "p196-clock-five-cell-std58-source-inventory-v1", "source inventory schema")
    require(manifest["ready"] is False, "source inventory remains nonoperational")
    expected_scope = {
        "subjects": 58, "original_research_dependencies": 0, "total_repository_modules": 58,
        "new_source_axiom_commands": 59, "old_source_compiles": 0, "old_proof_replays": 0,
        "original_actions_artifact_downloads": 0, "canonical_acceptance": False,
        "ledger_adoption": False,
    }
    require(manifest["scope"] == expected_scope, "exact fifty-eight-source no-research-restoration scope")
    require(manifest["external"] == ["Std"], "only official Std dependency")
    require(manifest["original_objects"] == [] and manifest["foundation_bundle"] is None,
            "no existing research payload selected")
    require(re.fullmatch(r"[0-9a-f]{40}", manifest["source_checkpoint"]) is not None,
            "immutable source checkpoint")
    require([(x["module"], x["source"]["git_blob"]) for x in manifest["subjects"]] ==
            [(m, s) for m, s in SUBJECTS], "exact ordered subjects and source identities")
    require(manifest["imports"] == EXPECTED_IMPORTS, "exact source-bound import graph")
    available = {"Std"}
    for row in manifest["subjects"]:
        module = row["module"]
        require(row["prior_status"] == "NOT_INVOKED", "new subject status")
        require(row["imports"] == EXPECTED_IMPORTS[module] and
                set(row["imports"]) <= available, "exact topological Std-only source imports")
        require(row["stored_source"] == "source/" + module_file(module, ".lean.txt").as_posix(),
                "fixed source path")
        require(set(row["source"]) == {"git_blob", "sha256", "bytes"} and
                re.fullmatch(r"[0-9a-f]{64}", row["source"]["sha256"]) is not None and
                type(row["source"]["bytes"]) is int and 0 < row["source"]["bytes"] < 65536,
                "complete bounded source identity")
        require(row["axiom_commands"] == EXPECTED_AXIOM_COMMANDS[module],
                "exact fifty-nine planned fully qualified axiom commands")
        require(row["source_review"] in manifest["source_reviews"], "source review binding")
        available.add(module)
    require(manifest["source_reviews"] == [SOURCE_REVIEW], "complete independent fifty-eight-source review")
    for review in manifest["source_reviews"]:
        require(set(review) == {"git_blob", "sha256", "bytes"} and
                re.fullmatch(r"[0-9a-f]{40}", review["git_blob"]) is not None and
                re.fullmatch(r"[0-9a-f]{64}", review["sha256"]) is not None and
                type(review["bytes"]) is int and 0 < review["bytes"] <= 1024 * 1024,
                "complete source review identity")
    return set()


def main():
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "p196-clock-five-cell-std58-source-evidence"
    require(not output.exists(), "existing run output refused")
    output.mkdir(parents=True)
    work = Path(os.environ["RUNNER_TEMP"]) / "p196-clock-five-cell-std58-source-work"
    result = {"schema": "p196-clock-five-cell-std58-source-verification-result-v1", "status": "SETUP_STARTED",
        "official_subjects": 58,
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
        require(cfg["schema"] == "p196-clock-five-cell-std58-source-verification-inputs-v1", "configuration schema")
        verify_bytes(Path(__file__).read_bytes(), cfg["controller"], "controller")
        verify_bytes((gate / "tests.py").read_bytes(), cfg["tests"], "controller fixtures")
        raw = (gate / "RESTORATION.json").read_bytes()
        verify_bytes(raw, cfg["restoration"], "restoration manifest")
        manifest = strict_json(raw)
        validate_scope(manifest)
        require(cfg["source_checkpoint"] == manifest["source_checkpoint"], "source checkpoint binding")
        stage_commit_text = git_read(["cat-file", "commit", cfg["source_stage_commit"]]).decode()
        stage_headers = stage_commit_text.split("\n\n", 1)[0].splitlines()
        require([x.removeprefix("parent ") for x in stage_headers if x.startswith("parent ")] ==
                [cfg["source_checkpoint"]], "exact source checkpoint parent")
        require(cfg["scope"] == manifest["scope"], "configuration and restoration scope")
        require(shutil.which("zstd") is not None and sys.version_info >= (3, 12),
                "Python3.12 and zstd prerequisites")
        (output / "INPUTS.original.json").write_bytes(config_raw)
        (output / "RESTORATION.original.json").write_bytes(raw)
        token = os.environ.get("GH_TOKEN", "")
        require(token, "read-only repository token missing")
        source_root, new_library = work / "src", work / "new-lib"
        source_root.mkdir()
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
            data = (gate / "source-reviews" / (review["git_blob"] + ".json")).read_bytes()
            verify_bytes(data, review, "staged independent source review")
            path = output / "source-reviews" / (review["git_blob"] + ".json")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        result["status"] = "FETCHING_PINNED_OFFICIAL_TOOLCHAIN"
        atomic_json(output / "RESULT.json", result)
        lean, toolchain = download_toolchain(cfg["toolchain"], work, output, token)
        result["restored_original_count"] = 0
        result["restored_prior_official_success_count"] = 0
        result["research_original_object_reads"] = 0
        result["toolchain"] = toolchain
        result["status"] = "VERIFYING_FIFTY_EIGHT_NEW_CLOCK_FIVE_CELL_STD_SUBJECTS"
        atomic_json(output / "RESULT.json", result)
        env = dict(os.environ)
        env.pop("GH_TOKEN", None)
        env.pop("GITHUB_TOKEN", None)
        env["LEAN_PATH"] = str(new_library)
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
        result["status"] = "FIFTY_EIGHT_NEW_CLOCK_FIVE_CELL_STD_SOURCE_OFFICIAL_VERIFICATION_PASS" if len(passed) == 58 else "SUBJECT_FAILURES_PRESERVED"
        result["successful_subjects"] = sorted(passed)
        result["verified_subjects"] = sorted(passed)
        result["native_invocations"] = sum("execution" in row for row in result["subjects"])
        exit_code = 0 if len(passed) == 58 else 1
    except BaseException as error:
        result["status"] = "STOPPED_WITH_PRESERVED_EVIDENCE"
        result["error"] = {"type": type(error).__name__, "message": str(error)}
        (output / "CONTROLLER_TRACEBACK.txt").write_text(traceback.format_exc())
    finally:
        for pid in tuple(ACTIVE):
            kill_group(pid)
        result["completed_process_records"] = sum("execution" in row for row in result["subjects"])
        result["started_without_final_process_record"] = [
            row["module"] for row in result["subjects"]
            if row["status"] == "OFFICIAL_INVOCATION_STARTED" and "execution" not in row]
        result["native_invocations"] = result["completed_process_records"]
        result["native_invocations_count_is_lower_bound"] = bool(result["started_without_final_process_record"])
        result["controller_elapsed_seconds"] = time.monotonic()-START
        result["github_metadata_or_retained_blob_requests"] = len(HTTP_CALLS)
        result["original_actions_artifact_downloads"] = 0
        result["permanent_intake_owner"] = "runtime_setup; one original outcome intake after this job"
        atomic_json(output / "HTTP_READS.json", HTTP_CALLS)
        atomic_json(output / "RESULT.json", result)
        encoded = base64.b64encode((output / "RESULT.json").read_bytes()).decode()
        require(len(encoded) <= 2 * 1024 * 1024, "result envelope limit")
        print("P196_CLOCK_FIVE_CELL_STD58_SOURCE_RESULT_BASE64=" + encoded, flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
