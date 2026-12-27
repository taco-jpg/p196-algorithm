#!/usr/bin/env python3
"""Exact remaining47 terminal53-through65 verification with eighteen preserved originals."""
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
BRANCH = "ci/494839-terminal53-65-remaining47-source-verification"
WORKFLOW = ".github/workflows/p196_terminal53_65_remaining47_source_verification.yml"
GATE = "research/checkpoints/494839-terminal53-65-remaining47-source-verification"
SUBJECTS = (
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup53_000", "dda31200b241e8177b10d0621b4e0e240fa5e547"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup54_000", "ea43762a1fe8c455a751884623266b4216a71253"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup54_001", "bfc2ad5ce20fcf8b7653f10d540c2da69c0c3d88"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup55_000", "3b8735f95d985eeef89920b7fedbfa327b1c6e2b"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup55_001", "baf48651365d5b3da50fac279c1429164c25dc16"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_000", "dbda3adf6e357684928f5c4ef96ab5f4c358d85d"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_001", "2cc5ecef48a7a72580000d4339af801e8344a204"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_002", "66c2ea78c8761ef0cad1392b3b9bfd22bb6910f1"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_003", "91fc1e2fd9879546c934d7f7dc44815aeb9f2285"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_000", "107b6795be39fdaafb05292d6839d87d2bf924b2"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_001", "d3a956b8f37dfff619d9b45dd59d9e4e403a970b"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_002", "c5f66bc212a081e7df3ab732036c5f716984fde2"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_003", "6c5ad8b61f60932cb9cdfac02e9c2bbe8b98b307"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_000", "ec68e0efd52f1388604f587b1ae7d542a74c750e"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_001", "4f098cfa832fff154453e42dc602e6ea49ab5962"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_002", "944d5b86ff5cf3d78ec83c27cc235746f464cbf5"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_003", "3c98a2ae2a1b386f3cceea30b1026922bc049113"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_000", "5ab55abc5b6ac4b02e3effccc1aa80cd3710fedd"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_001", "9d9257184d7c2f94c3d475f6bf16dd23e2f346c4"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_002", "124f0e19f7f74ce6b4803a38c69e018188ab020b"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_003", "fd84252c096f399c270a99af1398956ee9cca572"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_000", "8817bd96096c72d5d50724b74c3ac0b8aaf7fdf4"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_001", "4d4429357af70340963f400a7ed347d7c9dee9d9"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_002", "47c6f4b6f6555b902d79e77790bb7888ebad5dbb"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_003", "8440541cf35e73894d80664c5230c733bbb363de"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_004", "6f31429312f828822e279bcae957a8300567277f"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_005", "2679be84aa57001012bb06b205e25688d3219185"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup61_000", "3f6e619633ab672e0364e0eab886708e4d7ee125"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup61_001", "35ab3995df237b2dcc3edf32f67d52bdfdec6532"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup62_000", "8a02efd96eb3d67a1849b74325560a259e0979dd"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup63_000", "67b5bdd9683ab9931284d3b0da03fd4604212a4b"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup64_000", "e73fe677a0320a9895f333f5f49f395be0c9f827"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup64_001", "a8878210668387411c0c20b2b3b402457c7ca534"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep53", "ca1c0beae3accbda96a0bdbe8ab3d87639c83ab6"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep54", "b825c84f397ae1eee94ed7a70bde76f16c73d60f"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep55", "ff9a2c2f04fe9720bf1a3d6281be2d7cdd3ced27"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep56", "74da6a354ceedceb4e2a56688e2a2885bccf566b"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep57", "c89a3d1e2660020bf165e9bf656c28fd3d9d18b0"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep58", "3daf2cef0c8d7a0dfe12272bc4e20122c98619c2"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep59", "a76dbca4355d190f43d94cddc721755c5bd9dbb8"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep60", "b3883a3fdad607ba3f5652a82a393be1806a6843"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep61", "8266d7bdcd684a0fd7b66832346f62df0acd09b3"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep62", "364e21246b3c70b452540d9494597e368732f0bc"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep63", "1587322c7bf3429195722fe9e416d80351150f9b"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep64", "a6ae819ffa7aef3c28f4572e44a37fa5bb49dbf5"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutFinite", "eb762638215eb0852a49fa0de73eedbafb9c7b42"),
    ("P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual", "69ca53f63f50809a7be0f81b7fe116e26b5a51b2"),
)
PREVIOUS_SOURCE_PINS = {
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup53_000": "243dcfb4b7dd661b07faf7039d36d3ba91df77d3",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup54_000": "0162e0e347d4b6b5f4582b0756b8f0c45e757595",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup54_001": "f53db7957df0acaa010fe6228ce36e362bd65a98",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup55_000": "9e0d6c532789bb87333e64ed413291f8021829d2",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup55_001": "74f4ab422989f76d66580857e1f2913bd68d226b",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_000": "b962d46d258ba58cdc5c9ac4f2619bb64c3e8cc8",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_001": "0225208e0695b9d008cbb291bccff4df582b4f4f",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_002": "edcad78539d151016f8e229ba82a9586fbcb4d0f",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_003": "d71d4e01b7a83000fbcd339f85eab6fec0c7bf3f",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_000": "68c609402d06ebc188eb3a93fa85735e4c61cd74",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_001": "1e9375f63d286a4c77f780503ae8eef5f4393837",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_002": "bf2216bfa5d6bf08c5e1bb63402239a1bf7ddf20",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_003": "6f48caf1a44dfe5d9479911b5f80dcc143f83963",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_000": "7220573e1311c121eaf8e77ba7d4f8e2bd9df9cc",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_001": "d7b4e7b33c1ac72accf90fe1c5fc77f6a7e814d6",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_002": "a0443676659968cdd38321f0b2186c03cbf61d7f",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_003": "00d6fccdad86e450ffdadf3b9f82db2983516d6a",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_000": "73e2ec337305c9a6c23297fd07205538d7eb3e10",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_001": "9ea8c8b7a66038ef4de15ed4dac4cc4b15490895",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_002": "aa990139a11bc4f8fc7f77fa47535b213e42978a",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_003": "2935d1952017035fe3a91f8c99f03e40dc4d6cb5",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_000": "abf240ae74335bf7459b76d658b3062dc52d65f0",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_001": "16721a40086833a216a5a38f94be77eb56ca0cfa",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_002": "e160c60b8dc536687d4d069f9e088a9418618db6",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_003": "159948dd694fa2fe33d400c18c07b71ba5e3d2b9",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_004": "a223f5514c42e181d7d946a75fc26c3232d0c9e7",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_005": "ca7f1634e4f9119322088f955514ab37e4bb0885",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup61_000": "deab14f18d304423fb7ba036d4e9051a93caca58",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup61_001": "8e6b27a6ed0301604feed4981675a6370bc3b154",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup62_000": "54cae5ac33326983d99b00cb3470fdd099a95c59",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup63_000": "4b32dbfb3aa7009db4e6ac90ef4854e229214ff4",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup64_000": "573f27e6e78a9a45a5f7ad29af3df7c647c0299d",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup64_001": "1d0c94321b074a6c0cccd416814f68874e2f42aa",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep53": "ca1c0beae3accbda96a0bdbe8ab3d87639c83ab6",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep54": "b825c84f397ae1eee94ed7a70bde76f16c73d60f",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep55": "ff9a2c2f04fe9720bf1a3d6281be2d7cdd3ced27",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep56": "e91b930d75b5017f039cf3cbc78c622850e2fc27",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep57": "7f62fb8c61a3952a3143081b78b16ba872379edc",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep58": "37311deb8afaea966ee05b36ec71015c1c8e4f9d",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep59": "8782f69b076d9d6edafab88e3c338fa14b910eeb",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep60": "b0b550f4919ca311c76034547d8d6011314e437a",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep61": "8266d7bdcd684a0fd7b66832346f62df0acd09b3",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep62": "364e21246b3c70b452540d9494597e368732f0bc",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep63": "1587322c7bf3429195722fe9e416d80351150f9b",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep64": "a6ae819ffa7aef3c28f4572e44a37fa5bb49dbf5",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutFinite": "eb762638215eb0852a49fa0de73eedbafb9c7b42",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual": "69ca53f63f50809a7be0f81b7fe116e26b5a51b2"
}
SUBJECT_PRIOR_STATUS = {
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup53_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup54_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup54_001": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup55_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup55_001": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_001": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_002": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_003": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_001": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_002": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_003": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_001": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_002": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_003": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_001": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_002": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_003": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_001": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_002": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_003": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_004": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_005": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup61_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup61_001": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup62_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup63_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup64_000": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup64_001": "OFFICIAL_COMPILE_FAILED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep53": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep54": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep55": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep56": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep57": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep58": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep59": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep60": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep61": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep62": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep63": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep64": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutFinite": "BLOCKED_BY_FAILED_SUBJECT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual": "BLOCKED_BY_FAILED_SUBJECT"
}
SUBJECT_SEGMENTS = {
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup53_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup54_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup54_001": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup55_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup55_001": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_001": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_002": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_003": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_001": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_002": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_003": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_001": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_002": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_003": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_001": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_002": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_003": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_001": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_002": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_003": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_004": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_005": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup61_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup61_001": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup62_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup63_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup64_000": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup64_001": "DIAGNOSED_PROOF_ONLY_REPAIR",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep53": "UNCHANGED_BLOCKED_DEPENDENT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep54": "UNCHANGED_BLOCKED_DEPENDENT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep55": "UNCHANGED_BLOCKED_DEPENDENT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep56": "SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep57": "SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep58": "SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep59": "SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep60": "SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep61": "UNCHANGED_BLOCKED_DEPENDENT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep62": "UNCHANGED_BLOCKED_DEPENDENT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep63": "UNCHANGED_BLOCKED_DEPENDENT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep64": "UNCHANGED_BLOCKED_DEPENDENT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutFinite": "UNCHANGED_BLOCKED_DEPENDENT",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual": "UNCHANGED_BLOCKED_DEPENDENT"
}
SUBJECT_METADATA_STATUS = {
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup53_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup54_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup54_001": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup55_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup55_001": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_001": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_002": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup56_003": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_001": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_002": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup57_003": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_001": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_002": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup58_003": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_001": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_002": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup59_003": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_001": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_002": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_003": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_004": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_005": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup61_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup61_001": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup62_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup63_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup64_000": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup64_001": "DIAGNOSED_PROOF_ONLY_REPAIR_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep53": "UNCHANGED_PREVIOUSLY_BLOCKED_CURRENT_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep54": "UNCHANGED_PREVIOUSLY_BLOCKED_CURRENT_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep55": "UNCHANGED_PREVIOUSLY_BLOCKED_CURRENT_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep56": "SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep57": "SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep58": "SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep59": "SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep60": "SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep61": "UNCHANGED_PREVIOUSLY_BLOCKED_CURRENT_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep62": "UNCHANGED_PREVIOUSLY_BLOCKED_CURRENT_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep63": "UNCHANGED_PREVIOUSLY_BLOCKED_CURRENT_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutStep64": "UNCHANGED_PREVIOUSLY_BLOCKED_CURRENT_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutFinite": "UNCHANGED_PREVIOUSLY_BLOCKED_CURRENT_NOT_INVOKED",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual": "UNCHANGED_PREVIOUSLY_BLOCKED_CURRENT_NOT_INVOKED"
}
PRIOR_NATIVE103_UNKNOWN = {
    "module": "P196.W20ScalarT240.ActualPrefixLateForward",
    "source": {
        "git_blob": "cd707281daeeaa9b1d585d782b04f3d210141376",
        "bytes": 3688,
        "sha256": "8f27b5f0b8566cfa7be02c00c17a863153d329d4273f6d452a0e6008057b1570"
    },
    "original_run_id": 51946748830,
    "original_outcome": "UNKNOWN",
    "original_invocation_status": "NOT_ESTABLISHED_FROM_CUSTODY",
    "original_source_plan": {
        "git_blob": "3a15359da8cde0dc8a2fd361092941c3930c9332",
        "bytes": 493117,
        "sha256": "b496541012546d35387a4651657c848b3af8445dedd7fba8f7ce511109c4f350"
    },
    "separate_current_verification": True,
    "original_outcome_reclassified": False
}
OFFICIAL_AUTHENTICATION_BASIS = {
    "git_blob": "94bde0aed28def17d7f73a6892972297475c6bfc",
    "bytes": 367622,
    "sha256": "f0fa1798c2473d63a63b1e59805ab8f3708ca1563fb77303456c0cf1b86f5d5e"
}
SELECTED_OFFICIAL_MODULES = ()

SELECTED_NATIVE65_MODULES = [
    "P196.W20ScalarT240.ActualPrefixLateForward",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup60_006",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup62_001",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGroup63_001",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutGuards",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree53",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree54",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree55",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree56",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree57",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree58",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree59",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree60",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree61",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree62",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree63",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree64",
    "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateCutTree65"
]
NATIVE65_METADATA_BINDINGS = [
    {
        "name": "result",
        "path": "gate/PRIOR_NATIVE65_RESULT.json",
        "pin": {
            "git_blob": "bc608fbd437eb6594a107f4e58e3aab04740c947",
            "bytes": 316131,
            "sha256": "b2fda503505df3a06332076013c97a865fa00a46bdb96c697cab00a5e8663cea"
        }
    },
    {
        "name": "authentication",
        "path": "gate/PRIOR_NATIVE65_AUTHENTICATION.json",
        "pin": {
            "git_blob": "fa738cac1b26629b73f37f6740c5ce1be89afde0",
            "bytes": 66777,
            "sha256": "a36412dafa86170bc624d018db24ad3e37ec69f0eb97d71ef88c58629aeb1388"
        }
    },
    {
        "name": "restoration",
        "path": "gate/PRIOR_NATIVE65_RESTORATION.json",
        "pin": {
            "git_blob": "8f9d6378df1afb2ff9c8d014067248e120a3b7ff",
            "bytes": 387978,
            "sha256": "0e15230308f81dbc3c2f1e665e5c5c1299618928823677fab35c84eee3527604"
        }
    },
    {
        "name": "custody_manifest",
        "path": "gate/PRIOR_NATIVE65_CUSTODY_MANIFEST.json",
        "pin": {
            "git_blob": "ced574f42d7cc7a2aca08d6149671b06b5b8e821",
            "bytes": 154402,
            "sha256": "663277936b1674f4f195e114554d392c5ee2f05882f9b857c00bfd3a63d1db06"
        }
    },
    {
        "name": "object_locators",
        "path": "gate/PRIOR_NATIVE65_OBJECT_LOCATORS.json",
        "pin": {
            "git_blob": "dae72cafc92d7b61cc22d9f8963dbe34bdcd2518",
            "bytes": 92952,
            "sha256": "3dc0e4f17aa9f1d4b716c89454940e1be88114b32a8d8a1e725f12ae006a064a"
        }
    },
    {
        "name": "acquisition_history",
        "path": "gate/PRIOR_NATIVE65_ACQUISITION_HISTORY.json",
        "pin": {
            "git_blob": "14f178ce0284c2615f638bef5a98efa263f379ec",
            "bytes": 3038,
            "sha256": "5317ffc81c1af766f0a2523858bc01bc5491775001ee0cf15c1163000922691d"
        }
    },
    {
        "name": "publication",
        "path": "gate/PRIOR_NATIVE65_PUBLICATION.json",
        "pin": {
            "git_blob": "34f48af17fefb0df7acf0782a30bb19907b14652",
            "bytes": 2088,
            "sha256": "1f083ebd9480db8e119cb98294de9593c3ec5a6f69a22f014a6e9ab18487a569"
        }
    }
]
NATIVE65_METADATA_PINS = {row["name"]: row["pin"] for row in NATIVE65_METADATA_BINDINGS}
NATIVE65_PRIOR_REQUIRED = {
    "run_id": 52017555127,
    "job_id": 160834030576,
    "run_attempt": 1,
    "head_sha": "4d580d3c5ac67459fd671a013aef3b898a94fd67",
    "result": {
        "git_blob": "bc608fbd437eb6594a107f4e58e3aab04740c947",
        "bytes": 316131,
        "sha256": "b2fda503505df3a06332076013c97a865fa00a46bdb96c697cab00a5e8663cea"
    },
    "authentication": {
        "git_blob": "fa738cac1b26629b73f37f6740c5ce1be89afde0",
        "bytes": 66777,
        "sha256": "a36412dafa86170bc624d018db24ad3e37ec69f0eb97d71ef88c58629aeb1388"
    },
    "restoration": {
        "git_blob": "8f9d6378df1afb2ff9c8d014067248e120a3b7ff",
        "bytes": 387978,
        "sha256": "0e15230308f81dbc3c2f1e665e5c5c1299618928823677fab35c84eee3527604"
    },
    "custody": {
        "commit": "7e54bca156bc1468e08e70792b920c4e3a4b5219",
        "tree": "e4bd30548e245f79cf0b802e2b3a777f88c8e12b",
        "sole_parent": "676572aac35065df05c86ca5d8a3bda435e510d9",
        "owned_prefix": "research/checkpoints/494839-terminal53-65-evidence-52017555127",
        "owned_tree": "218dfb0a4cae2a9809ddc11dfb232639d1760266",
        "manifest": {
            "git_blob": "ced574f42d7cc7a2aca08d6149671b06b5b8e821",
            "bytes": 154402,
            "sha256": "663277936b1674f4f195e114554d392c5ee2f05882f9b857c00bfd3a63d1db06"
        },
        "object_locators": {
            "git_blob": "dae72cafc92d7b61cc22d9f8963dbe34bdcd2518",
            "bytes": 92952,
            "sha256": "3dc0e4f17aa9f1d4b716c89454940e1be88114b32a8d8a1e725f12ae006a064a"
        },
        "acquisition_history": {
            "git_blob": "14f178ce0284c2615f638bef5a98efa263f379ec",
            "bytes": 3038,
            "sha256": "5317ffc81c1af766f0a2523858bc01bc5491775001ee0cf15c1163000922691d"
        },
        "publication": {
            "git_blob": "34f48af17fefb0df7acf0782a30bb19907b14652",
            "bytes": 2088,
            "sha256": "1f083ebd9480db8e119cb98294de9593c3ec5a6f69a22f014a6e9ab18487a569"
        },
        "index": {
            "git_blob": "770f7b112b4298e79bedefe2679e1915fb4ec070",
            "bytes": 140238,
            "sha256": "e07bc5ec70a59d59a7334d9b54f4177721240c58471ae8b1231341f582b38e12"
        },
        "handoff": {
            "git_blob": "0f972369f593c7be1d8927505944a76424cb6986",
            "bytes": 4386,
            "sha256": "c46b192eb6501c74bea752f424cce6cfc8cc0c03cf52e10a1770402af2114420"
        },
        "boundary": {
            "git_blob": "a15b4875829216cc59e33bd61a70f754ba117e9d",
            "bytes": 185538,
            "sha256": "357ab0e7d702f825d3a2c95f59cbd5ff20e98394f1f12f328d61de9be2494e02"
        }
    }
}
NATIVE65_ORIGINAL_AUTH_COUNTS = {
    "passed": 18,
    "failed": 33,
    "blocked": 14,
    "invocations": 51,
    "raw_object_bytes": 34431944,
    "printed_axioms": 10
}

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
    require(manifest["schema"] == "p196-native65-remaining47-restoration-v1", "restoration schema")
    require(manifest["status"] == "COMPLETE_ORIGINAL_RESTORATION_47_SUBJECTS_NOT_INVOKED",
            "restoration status")
    subjects = manifest["subjects"]
    require([(x["module"], x["source"]["git_blob"]) for x in subjects] == list(SUBJECTS),
            "exact 47 remaining terminal53-through65 source identities")
    require(sum(len(x["axiom_commands"]) for x in subjects) == 313, "313 source axiom commands")
    require(all(x["prior_status"] == SUBJECT_PRIOR_STATUS[x["module"]] for x in subjects),
            "33 diagnosed original failures and14 original blocked dependents")
    require(all(x["segment"] == SUBJECT_SEGMENTS[x["module"]] and
                x["status"] == SUBJECT_METADATA_STATUS[x["module"]] and
                x["source_changed"] is (x["source"]["git_blob"] != PREVIOUS_SOURCE_PINS[x["module"]])
                for x in subjects), "exact diagnosed, source-inferred and unchanged blocked segments")
    require(manifest["selected_native65_modules"] == list(SELECTED_NATIVE65_MODULES) and
            not set(SELECTED_NATIVE65_MODULES).intersection(dict(SUBJECTS)),
            "all18 original successes are imports, never current subjects")
    require(manifest["prior_native103_unknown"] == PRIOR_NATIVE103_UNKNOWN,
            "original Native103 UNKNOWN remains separate from the current verification")
    require(manifest["official_success_authentication_basis"] == OFFICIAL_AUTHENTICATION_BASIS and
            manifest["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES),
            "exact authentication basis and empty selected original modules")
    originals = manifest["original_objects"]
    foundation = manifest["foundation_bundle"]["selected"]
    require(len(originals) == 23 and len(foundation) == 50, "exact original-object partition")
    reused = {r["module"]: r for r in originals if r["module"] in ALL_REUSED_OFFICIAL_OBJECTS}
    require(set(reused) == set(SELECTED_OFFICIAL_MODULES), "no historical official original selected")
    for module in SELECTED_OFFICIAL_MODULES:
        expected, row = ALL_REUSED_OFFICIAL_OBJECTS[module], reused[module]
        require(row["source"] == expected["source"] and row["object"] == expected["object"] and
                row["transport"] == ALL_REUSED_OFFICIAL_TRANSPORTS[module],
                "immutable original-success import binding")
    restored = [x["module"] for x in originals + foundation]
    require(len(set(restored)) == 73 and not set(restored).intersection(dict(SUBJECTS)),
            "no subject preexisting object")
    reached = graph_order(manifest["imports"], list(dict(SUBJECTS)))
    require(reached == set(restored) | set(dict(SUBJECTS)) and len(reached) == 120,
            "exact transitive import closure")
    expected_scope = {"subjects": 47, "original_dependencies": 73, "accepted191_dependencies": 50,
        "other_original_dependencies": 23, "total_modules": 120, "new_source_axiom_commands": 313,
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
    return {"schema": "p196-native65-remaining47-empty-selected-official-originals-v1",
            "status": "EMPTY_SELECTED_OFFICIAL_ORIGINAL_SET_AUTHENTICATED",
            "authentication_basis": OFFICIAL_AUTHENTICATION_BASIS,
            "selected_modules": list(SELECTED_OFFICIAL_MODULES),
            "objects": selected, "historical_originals_authenticated": 4,
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}

def authenticate_native65_originals(manifest, metadata_bytes):
    require(isinstance(metadata_bytes, dict) and set(metadata_bytes) == set(NATIVE65_METADATA_PINS),
            "exact seven original Native65 metadata inputs")
    parsed = {}
    for name, expected in NATIVE65_METADATA_PINS.items():
        data = metadata_bytes[name]
        verify_bytes(data, expected, "original Native65 " + name)
        parsed[name] = strict_json(data)
    prior = manifest["prior_native65_verification"]
    require(manifest["native65_metadata_bindings"] == NATIVE65_METADATA_BINDINGS,
            "fixed Native65 metadata file paths and pins")
    for key, value in NATIVE65_PRIOR_REQUIRED.items():
        if key == "custody":
            require(all(prior["custody"].get(k) == v for k, v in value.items()),
                    "exact published Native65 custody bindings")
        else:
            require(prior.get(key) == value, "exact original Native65 run and receipt binding")
    require(type(prior["run_attempt"]) is int and prior["run_attempt"] == 1 and
            manifest["selected_native65_modules"] == list(SELECTED_NATIVE65_MODULES),
            "original Native65 attempt and exact selected18")
    original, auth, previous = parsed["result"], parsed["authentication"], parsed["restoration"]
    custody, locators = parsed["custody_manifest"], parsed["object_locators"]
    history, publication = parsed["acquisition_history"], parsed["publication"]
    require(original["schema"] == "p196-terminal53-65-source-verification-result-v1" and
            original["status"] == "SUBJECT_FAILURES_PRESERVED" and
            original["official_subjects"] == 65 and original["native_invocations"] == 51 and
            original["old_source_compiles"] == 0 and original["old_proof_replays"] == 0 and
            original["canonical_acceptance"] is False and original["ledger_changed"] is False,
            "complete original Native65 outcome and qualification")
    require(auth["schema"] == "p196-native65-original-outcome-and-object-authentication-v1" and
            auth["status"] == "18_ORIGINAL_SUCCESSES_RAW_ENVELOPE_AND_AXIOMS_REVALIDATED" and
            auth["counts"] == NATIVE65_ORIGINAL_AUTH_COUNTS and
            auth["result"] == NATIVE65_METADATA_PINS["result"] and
            auth["restoration"] == NATIVE65_METADATA_PINS["restoration"] and
            auth["canonical_acceptance"] is False and auth["ledger_changed"] is False,
            "original Native65 complete object authentication")
    require(auth["run_id"] == prior["run_id"] and auth["job_id"] == prior["job_id"] and
            auth["attempt"] == prior["run_attempt"] and auth["head_sha"] == prior["head_sha"],
            "original Native65 run identity")
    old_subjects = {row["module"]: row for row in original["subjects"]}
    old_sources = {row["module"]: row for row in previous["subjects"]}
    require(len(original["subjects"]) == 65 and len(old_subjects) == 65 and
            len(previous["subjects"]) == 65 and set(old_subjects) == set(old_sources),
            "complete original65 source and outcome rows")
    passed = {m for m, row in old_subjects.items()
              if row["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"}
    failed = {m for m, row in old_subjects.items() if row["status"] == "OFFICIAL_COMPILE_FAILED"}
    blocked = {m for m, row in old_subjects.items() if row["status"] == "BLOCKED_BY_FAILED_SUBJECT"}
    require(len(passed) == 18 and len(failed) == 33 and len(blocked) == 14 and
            passed | failed | blocked == set(old_subjects) and
            sorted(passed) == list(SELECTED_NATIVE65_MODULES) == original["successful_subjects"],
            "exact original18/33/14 partition")
    require([row["module"] for row in manifest["subjects"]] ==
            [row["module"] for row in previous["subjects"] if row["module"] not in passed],
            "only original failures and blocked dependents are current subjects")
    for row in manifest["subjects"]:
        old = old_subjects[row["module"]]
        require(row["prior_status"] == old["status"] and
                PREVIOUS_SOURCE_PINS[row["module"]] == old_sources[row["module"]]["source"]["git_blob"] and
                row["axiom_commands"] == old_sources[row["module"]]["axiom_commands"],
                "complete prior outcomes, source identities and axiom names")
    require(previous["prior_official"] == manifest["prior_official"] and
            previous["official_success_authentication_basis"] == manifest["official_success_authentication_basis"] and
            previous["limits"] == manifest["limits"] and
            previous["foundation_bundle"] == manifest["foundation_bundle"],
            "unchanged old history, foundation carrier and limits")
    require(original["prior_native103_unknown"] == previous["prior_native103_unknown"] and
            auth["prior_native103_unknown_preserved"] == previous["prior_native103_unknown"],
            "earlier Native103 UNKNOWN remains unchanged")
    require(prior["original_counts"] == {"subjects": 65, "successful": 18,
                "failed": 33, "blocked": 14, "actual_invocations": 51} and
            prior["complete_original_subject_results"] == original["subjects"] and
            prior["complete_original_authentication"] == auth and
            prior["complete_original_subject_plan"] == previous["subjects"],
            "complete original outcomes, authentication and source plan preserved")
    require(original["activation"]["commit"] == prior["head_sha"] and
            original["activation"]["run_id"] == str(prior["run_id"]) and
            original["activation"]["run_attempt"] == 1 and
            original["restored_original_count"] == 55 and
            original["shared_import_root"]["original_imports"] == 55 and
            original["shared_import_root"]["new_subject_destinations"] == 65 and
            len(original["shared_import_root"]["links"]) == 120,
            "original activation and complete restored import scope")
    for field, expected in (("toolchain", auth["official_toolchain"]),
                            ("foundation", auth["foundation"])):
        verify_bytes((json.dumps(original[field], indent=2, sort_keys=True) + "\n").encode(),
                     expected, "original Native65 global " + field)
    require(original["toolchain"]["asset_id"] == 250981932 and
            original["toolchain"]["bytes"] == 343842845 and
            original["toolchain"]["observed_archive_sha256"] ==
                "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" and
            original["toolchain"]["version_process"]["returncode"] == 0 and
            original["toolchain"]["historical_research_dependencies_reauthenticated_as_compiled"] is False,
            "original official compiler receipt and unchanged historical qualification")
    old_rows = {row["module"]: row for row in previous["original_objects"]}
    retained_rows = {row["module"]: row for row in manifest["original_objects"]
                     if row["module"] not in passed}
    require(retained_rows == old_rows and
            auth["original_55_import_qualifications_preserved"] is True and
            locators["original_55_import_qualifications_preserved"] is True,
            "all old55 import qualifications remain exact")
    require(history["first_log_outcome"] == "UNKNOWN_TRANSPORT_CLOSED_NO_CONTENT" and
            history["original_job_log_requests"] == 1 and
            history["original_GitHub_artifact_acquisitions"] == 1 and
            history["file_reference_materialization_requests"] == 2 and
            history["raw_verification"] == NATIVE65_METADATA_PINS["authentication"] and
            history["original_native_counts"] == NATIVE65_ORIGINAL_AUTH_COUNTS and
            history["prior_native103_unknown_preserved"] is True,
            "complete original acquisition qualification")
    require(publication["status"] == "EXACT_REVIEWED_CUSTODY_PUBLISHED" and
            all(publication[k] == prior["custody"][k] for k in
                ("commit", "tree", "sole_parent", "owned_prefix", "owned_tree")) and
            publication["owned_leaves"] == 459 and
            publication["first_log_outcome"] == history["first_log_outcome"] and
            publication["original_GitHub_artifact_acquisitions"] == 1 and
            publication["file_reference_materialization_requests"] == 2 and
            publication["canonical_acceptance"] is False and
            publication["ledger_adoption"] is False,
            "exact published original custody without promotion")
    require(custody["original_result"] == NATIVE65_METADATA_PINS["result"] and
            custody["authentication"] == NATIVE65_METADATA_PINS["authentication"] and
            custody["object_locators"] == NATIVE65_METADATA_PINS["object_locators"] and
            custody["acquisition_history"] == NATIVE65_METADATA_PINS["acquisition_history"] and
            custody["owned_prefix"] == prior["custody"]["owned_prefix"] and
            custody["canonical_acceptance"] is False and custody["ledger_adoption"] is False,
            "complete original custody joins")
    require(locators["result"] == NATIVE65_METADATA_PINS["result"] and
            locators["authentication"] == NATIVE65_METADATA_PINS["authentication"] and
            locators["original_counts"] == NATIVE65_ORIGINAL_AUTH_COUNTS and
            locators["new_native_invocations"] == 0 and
            locators["canonical_acceptance"] is False and locators["ledger_adoption"] is False,
            "original locator qualification")
    authenticated = {row["module"]: row for row in auth["successful_originals"]}
    located = {row["module"]: row for row in locators["objects"]}
    selected = {row["module"]: row for row in manifest["original_objects"]
                if row["module"] in passed}
    require(len(auth["successful_originals"]) == len(locators["objects"]) == 18 and
            set(authenticated) == set(located) == set(selected) == passed and
            not passed.intersection(row["module"] for row in manifest["subjects"]),
            "exact18 originals and no rebuild overlap")
    objects = []
    for module in SELECTED_NATIVE65_MODULES:
        old, source = old_subjects[module], old_sources[module]
        record, locator, row = authenticated[module], located[module], selected[module]
        require(all(locator.get(k) == v for k, v in record.items()) and
                row["native65_authentication_record"] == record and
                row["native65_original_locator"] == locator,
                "complete original authentication and locator records")
        require(old["source"] == source["source"] == record["source"] == row["source"] and
                old["source_git_blob"] == source["source"]["git_blob"] and
                old["object"] == old["retained_original_object"] ==
                    record["raw_object"] == row["object"] and
                old["execution"] == record["execution"] == row["execution"] and
                old["axioms"] == record["axioms"] == row["axioms"] and
                old["prior_status"] == record["prior_status"] == row["prior_status"],
                "exact original source, raw object, costs, outputs, axioms and prior status")
        execution = old["execution"]
        require(execution["returncode"] == 0 and execution["termination"] is None and
                execution["wall_limit_seconds"] == 1200 and
                execution["address_space_limit_bytes"] == 6442450944 and
                "-j1" in execution["command"] and
                execution["command"][-1] == module_file(module, ".lean").as_posix(),
                "original successful bounded process")
        require(record["original_status"] == row["original_status"] ==
                    row["qualification"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                record["expected_commands"] == source["axiom_commands"] and
                len(record["axioms"]) == len(source["axiom_commands"]) and
                record["bounded_gzip_raw_identity"] == "PASS",
                "original successful audit scope")
        for audit, command in zip(record["axioms"], source["axiom_commands"]):
            require((audit["declaration"] == command or
                     audit["declaration"].endswith("." + command)) and
                    set(audit["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"},
                    "exact original printed declaration and permitted axioms")
        require(set(record["new_subject_dependencies"]) <= passed and
                row["transport"]["kind"] == "gzip" and
                row["transport"]["pin"] == record["compressed"] and
                row["transport"]["retained_commit"] == prior["custody"]["commit"] and
                row["transport"]["retained_path"] ==
                    prior["custody"]["owned_prefix"] + "/" + locator["transport"]["path"] and
                row["canonical_acceptance"] is False and row["ledger_adoption"] is False,
                "exact original gzip locator and qualification")
        objects.append({"module": module, "source": row["source"], "object": row["object"],
                        "transport": row["transport"], "original_execution": execution,
                        "printed_axioms": old["axioms"], "original_subject_result": old,
                        "authentication_record": record, "original_locator": locator,
                        "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
                        "new_compile_requested": False, "proof_replay_requested": False})
    return {"schema": "p196-native65-eighteen-successful-originals-reuse-v1",
            "status": "EXACT_18_NATIVE65_ORIGINALS_AUTHENTICATED",
            "metadata_bindings": NATIVE65_METADATA_BINDINGS,
            "run_id": prior["run_id"], "job_id": prior["job_id"],
            "run_attempt": prior["run_attempt"], "head_sha": prior["head_sha"],
            "source_result": NATIVE65_METADATA_PINS["result"],
            "authentication": NATIVE65_METADATA_PINS["authentication"],
            "published_custody": prior["custody"],
            "selected_modules": list(SELECTED_NATIVE65_MODULES), "objects": objects,
            "original_counts": prior["original_counts"],
            "complete_original_subject_results": original["subjects"],
            "complete_original_subject_plan": previous["subjects"],
            "original_toolchain": original["toolchain"],
            "original_foundation": original["foundation"],
            "original_shared_import_root": original["shared_import_root"],
            "original_old_import_qualifications": {
                "foundation": previous["foundation_bundle"]["selected"],
                "other_originals": previous["original_objects"]},
            "original_acquisition_history": history,
            "prior_native103_unknown": previous["prior_native103_unknown"],
            "all_old_qualifications_preserved": True,
            "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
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
    header = {"schema": "p196-native65-remaining47-retained-text-parts-v1", "kind": kind, "module": module,
              "whole": whole, "parts": count, "part_byte_limit": 262144}
    def emit(marker, value):
        raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        print(marker + base64.b64encode(raw).decode(), flush=True)
    emit("P196_NATIVE65_REMAINING47_RETAINED_BEGIN_BASE64=", header)
    parts = []
    for index in range(count):
        chunk = data[index * 262144:(index + 1) * 262144]
        part = {"index": index, **pin_bytes(chunk)}
        emit("P196_NATIVE65_REMAINING47_RETAINED_PART_BASE64=",
             {**header, "part": part, "content_base64": base64.b64encode(chunk).decode()})
        parts.append(part)
    complete = {**header, "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "part_pins": parts, "log_emitted": True}
    emit("P196_NATIVE65_REMAINING47_RETAINED_END_BASE64=", complete)
    return complete

def main():
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "p196-native65-remaining47-source-evidence"
    require(not output.exists(), "existing run output refused")
    output.mkdir(parents=True)
    work = Path(os.environ["RUNNER_TEMP"]) / "p196-native65-remaining47-source-work"
    result = {"schema": "p196-native65-remaining47-source-verification-result-v1", "status": "SETUP_STARTED",
        "original_labeled_local_outcome": "UNKNOWN", "official_subjects": 47,
        "prior_native103_unknown": PRIOR_NATIVE103_UNKNOWN,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "canonical_acceptance": False, "ledger_changed": False,
        "subjects": [{"module": m, "source_git_blob": s, "prior_status": SUBJECT_PRIOR_STATUS[m],
                      "source_segment": SUBJECT_SEGMENTS[m], "status": "NOT_INVOKED"} for m, s in SUBJECTS]}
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
        require(cfg["schema"] == "p196-native65-remaining47-source-verification-inputs-v1", "configuration schema")
        require(cfg["source_checkpoint"] == "e2900cde9233b1c87aa42364cf7a8f4d7ac17874",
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
        native65_metadata = {}
        for binding in NATIVE65_METADATA_BINDINGS:
            data = (root / GATE / binding["path"]).read_bytes()
            verify_bytes(data, binding["pin"], "staged original Native65 " + binding["name"])
            native65_metadata[binding["name"]] = data
            (output / Path(binding["path"]).name).write_bytes(data)
        native65_reuse = authenticate_native65_originals(manifest, native65_metadata)
        atomic_json(output / "NATIVE65_ORIGINAL_REUSE.json", native65_reuse)
        result["native65_original_reuse"] = {
            "schema": native65_reuse["schema"], "status": native65_reuse["status"],
            "complete_receipt": pin_file(output / "NATIVE65_ORIGINAL_REUSE.json"),
            "complete_receipt_path": "NATIVE65_ORIGINAL_REUSE.json",
            "run_id": native65_reuse["run_id"], "job_id": native65_reuse["job_id"],
            "run_attempt": native65_reuse["run_attempt"], "head_sha": native65_reuse["head_sha"],
            "source_result": native65_reuse["source_result"],
            "authentication": native65_reuse["authentication"],
            "selected_modules": native65_reuse["selected_modules"],
            "original_counts": native65_reuse["original_counts"],
            "all_old_qualifications_preserved": True,
            "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}
        atomic_json(output / "RESULT.json", result)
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
            copy_original(original, old_library / module_file(row["module"], ".olean"), row["object"])
            original_records.append({"module": row["module"], "source": row["source"],
                "object": row["object"], "transport": row["transport"]["pin"],
                "qualification": row["qualification"], "new_compile": False,
                "reused_native65_original": row["module"] in SELECTED_NATIVE65_MODULES,
                "raw_identity_verified_before_install": True})
            atomic_json(output / "RESEARCH_RESTORATION.json",
                        {"status": "IN_PROGRESS", "restored": original_records})
        actual_files = {p.relative_to(old_library).as_posix() for p in old_library.rglob("*") if p.is_file()}
        require(actual_files == {module_file(m, ".olean").as_posix() for m in restored_modules},
                "exact 73 restored import files")
        for path in old_library.rglob("*"):
            if path.is_dir():
                path.chmod(0o555)
        old_library.chmod(0o555)
        atomic_json(output / "RESEARCH_RESTORATION.json",
                    {"status": "EXACT_23_ORIGINALS_RESTORED", "restored": original_records,
                     "source_compiles": 0, "proof_replays": 0, "canonical_acceptance": False})
        result["restored_original_count"] = 73
        result["restored_prior_official_success_count"] = 0
        result["restored_native65_success_count"] = 18
        native65_restored = [row for row in original_records if row["reused_native65_original"]]
        require(len(native65_restored) == 18 and
                sorted(row["module"] for row in native65_restored) == list(SELECTED_NATIVE65_MODULES),
                "all18 authenticated originals passed bounded raw identity before installation")
        atomic_json(output / "NATIVE65_ORIGINAL_RAW_RESTORATION.json", {
            "schema": "p196-native65-original-raw-restoration-v1",
            "status": "EXACT_18_RAW_IDENTITIES_VERIFIED_BEFORE_INSTALL",
            "metadata_authentication": result["native65_original_reuse"]["complete_receipt"],
            "restored": native65_restored, "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False})
        result["native65_original_reuse"]["raw_decode_and_identity_verification"] = (
            "EXACT_18_RAW_IDENTITIES_VERIFIED_BEFORE_INSTALL")
        result["native65_original_reuse"]["raw_restoration_receipt"] = pin_file(
            output / "NATIVE65_ORIGINAL_RAW_RESTORATION.json")
        import_library = work / "import-lib"
        result["shared_import_root"] = prepare_shared_import_root(
            old_library, new_library, import_library, restored_modules, set(dict(SUBJECTS)))
        atomic_json(output / "IMPORT_ROOT.json", result["shared_import_root"])
        lean, toolchain = download_toolchain(cfg["toolchain"], work, output, token)
        result["toolchain"] = toolchain
        result["status"] = "VERIFYING_47_REMAINING_NATIVE65_SUBJECTS"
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
        result["status"] = "NATIVE65_REMAINING47_NEW_SOURCE_OFFICIAL_VERIFICATION_PASS" if len(passed) == 47 else "SUBJECT_FAILURES_PRESERVED"
        result["successful_subjects"] = sorted(passed)
        result["verified_original_cohort"] = sorted(passed | set(SELECTED_OFFICIAL_MODULES) | set(SELECTED_NATIVE65_MODULES))
        result["native_invocations"] = sum("execution" in row for row in result["subjects"])
        exit_code = 0 if len(passed) == 47 else 1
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
        print("P196_NATIVE65_REMAINING47_SOURCE_RESULT_BASE64=" + encoded, flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
