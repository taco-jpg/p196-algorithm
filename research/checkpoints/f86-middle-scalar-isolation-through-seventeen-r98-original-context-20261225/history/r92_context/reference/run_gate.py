#!/usr/bin/env python3
"""Inactive six-target continuation; exact admitted63 restoration and eighteen sequential native stages."""
import base64,gzip,hashlib,importlib.util,io,json,os,re,shutil,signal,stat,subprocess,sys,time,zipfile,zlib
from pathlib import Path

sys.dont_write_bytecode = True
SCHEMA = 'p196-r64-middle-eleven-twelve-through-seventeen-native-v1'
TASK = 'p196-r64-middle-through-seventeen-r92-native-63-6-6'
NATIVE_FENCE = 1
BRANCH = 'research/f86-middle-eleven-twelve-through-seventeen-r92-custody-native-20261225'
WORKFLOW_PATH = '.github/workflows/research-f86-middle-eleven-twelve-through-seventeen-r92-custody-native-20261225.yml'
SCOPE = {'accepted_inputs': 63, 'new_modules': 6, 'new_endpoints': 6, 'native_stages': 18}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
CODE = ('run_gate.py', 'runtime_helpers.py', 'restore_imports.py', 'consumer_runtime_hydrate.py')
EXACT_HELPERS = {'runtime_helpers.py': '9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429', 'restore_imports.py': '0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802', 'consumer_runtime_hydrate.py': '801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'}
EXACT_TARGETS = [{'label': 'MiddleSupport', 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport', 'source_file': 'targets/middle/Source.lean.txt', 'source_bytes': 104128, 'source_sha256': '27bcbd5c81fe44432e60f8e20a8321a3874e595d0cafbb5c22a23a3b94846e57', 'audit_file': 'targets/middle/FullTypeAudit.lean.txt', 'audit_bytes': 17716, 'audit_sha256': '6f125b4523b6457808e21db8f24a49143b29d14d08dcd0f40c4fc2ea39c9f103', 'source_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion'], 'audit_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport'], 'endpoints': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_middle_support'], 'audit_print_names': {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_middle_support': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_middle_support'}, 'source_print_names': ['actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_middle_support']}, {'label': 'ElevenTwelveForward', 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward', 'source_file': 'targets/forward/Source.lean.txt', 'source_bytes': 38796, 'source_sha256': '867f148d966fafc7b6ff994626fea1710eb9412b999c77640d3ec0ca1691209d', 'audit_file': 'targets/forward/FullTypeAudit.lean.txt', 'audit_bytes': 20618, 'audit_sha256': '796f364c02d4d918949b940887131d237ef345b91a8e5b8e9a8263d1860b8b6e', 'source_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport'], 'audit_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward'], 'endpoints': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_forward'], 'audit_print_names': {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_forward': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_forward'}, 'source_print_names': ['actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_forward']}, {'label': 'ElevenTwelveRefined', 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined', 'source_file': 'targets/refined/Source.lean.txt', 'source_bytes': 101039, 'source_sha256': 'c007db0480bf4842fa03e7ef9b2c0c8046dcfc1fed8d96f4888bca1b94a44252', 'audit_file': 'targets/refined/FullTypeAudit.lean.txt', 'audit_bytes': 22737, 'audit_sha256': 'a7a117fa3dc57e68e9f9958f7b42ced0186fc99e51c916672492adedeb7be89e', 'source_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward'], 'audit_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined'], 'endpoints': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_refined'], 'audit_print_names': {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_refined': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_refined'}, 'source_print_names': ['actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_refined']}, {'label': 'TenMirror', 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror', 'source_file': 'targets/mirror/Source.lean.txt', 'source_bytes': 42002, 'source_sha256': 'd6b80dad471fa7d1603c36a732da2a744d8b33e172d4d2038039ddca3a0447c5', 'audit_file': 'targets/mirror/FullTypeAudit.lean.txt', 'audit_bytes': 25077, 'audit_sha256': '0dd02cb05a057c4eae1b9f5f641bd1426619a138fc4dc64cb9dc276464140bf0', 'source_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined'], 'audit_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror'], 'endpoints': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror'], 'audit_print_names': {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror'}, 'source_print_names': ['actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror']}, {'label': 'TenMirrorFifteenExclusion', 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion', 'source_file': 'targets/fifteen/Source.lean.txt', 'source_bytes': 37086, 'source_sha256': '87917384edcf7c5bc9bad9135d13346a26dd5e647f59b3ef42a7da83b1d49c51', 'audit_file': 'targets/fifteen/FullTypeAudit.lean.txt', 'audit_bytes': 26901, 'audit_sha256': '608ab80afc52588ce5e5629a05a715da5ad4353099cb2a40a966027c3e9722a1', 'source_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror'], 'audit_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion'], 'endpoints': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror_fifteen_exclusion'], 'audit_print_names': {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror_fifteen_exclusion': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror_fifteen_exclusion'}, 'source_print_names': ['actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror_fifteen_exclusion']}, {'label': 'TenSeventeenColumn24Exclusion', 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenColumn24Exclusion', 'source_file': 'targets/column24/Source.lean.txt', 'source_bytes': 65126, 'source_sha256': 'd5bcd3de9b81b065cadc87b8b18d47abbe71d841ed63448a09e43393506b53b2', 'audit_file': 'targets/column24/FullTypeAudit.lean.txt', 'audit_bytes': 27391, 'audit_sha256': '916d4f33e706192e4e958f75c003f55500da8d2f145abbec865bf5b110fc0d20', 'source_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion'], 'audit_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenColumn24Exclusion'], 'endpoints': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenColumn24Exclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_column24_exclusion'], 'audit_print_names': {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenColumn24Exclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_column24_exclusion': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenColumn24Exclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_column24_exclusion'}, 'source_print_names': ['actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_column24_exclusion']}]
EXACT_AUTHORITIES = [{'slug': 'middle', 'candidate': {'commit': 'db6e4467fc313230eab2f78f0a9ac14e44dce26e', 'root': 'research/checkpoints/f86-fourteen-three-nine-seven-twentieth-middle-source-20261225', 'packet_tree': '683328b86629fa7030a9906b7f51cc8397f4dbbb', 'whole_tree': '8e050fd24bf08d4281286cab8c6c5aadc0e4f334'}, 'source': {'bytes': 104128, 'file': 'draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean.txt', 'git_blob_sha1': '30cff57f159a7ac11fee93a88fd0c55ad6f4a69f', 'mode': '100644', 'sha256': '27bcbd5c81fe44432e60f8e20a8321a3874e595d0cafbb5c22a23a3b94846e57'}, 'audit': {'bytes': 17716, 'file': 'draft/FullTypeAudit.lean.txt', 'git_blob_sha1': 'bb5a62c4b3d047901a17986928a3252b367c1013', 'mode': '100644', 'sha256': '6f125b4523b6457808e21db8f24a49143b29d14d08dcd0f40c4fc2ea39c9f103'}, 'genuine_review': {'commit': '5ca8430c7e05d8880f62ad3323c59c6d09580fc6', 'file': 'authority/middle/INDEPENDENT_SOURCE_REVIEW.json', 'bytes': 62107, 'sha256': 'a78c2be1f1595b0e6962c2bf3c084dde4798faa8784d65f75ecd71fd8b146b4b', 'git_blob_sha1': 'd45748ae0b093d6515765f5d90149df4fa6ae5d9', 'mode': '100644'}, 'status': 'PASS_UNCOMPILED', 'compiled': False, 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport', 'expected_native_acceptance': None, 'public_telescope': {'text': '\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)', 'original_binders': 17, 'original_premises': 14, 'original_conclusion_implications': 5}, 'review_endpoint': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_middle_support', 'review_source_scope': {'new_modules': 1, 'endpoints': 1}}, {'slug': 'forward', 'candidate': {'commit': '33a40f0d6e29e30468052e870c3408e3ef05fc3d', 'tree': 'fe29f2a4482d1be027122fea74934798d1e6e9c5', 'root': 'research/checkpoints/f86-fourteen-three-nine-seven-middle-eleven-twelve-forward-source-20261225', 'packet_tree': '4c5a0fcdce05cc8d6a9610df7645cfc87e8c5417'}, 'source': {'file': 'draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward.lean.txt', 'bytes': 38796, 'sha256': '867f148d966fafc7b6ff994626fea1710eb9412b999c77640d3ec0ca1691209d', 'git_blob_sha1': '7fd86d358416107e00f0108a4edad752d3285594', 'mode': '100644'}, 'audit': {'file': 'draft/FullTypeAudit.lean.txt', 'bytes': 20618, 'sha256': '796f364c02d4d918949b940887131d237ef345b91a8e5b8e9a8263d1860b8b6e', 'git_blob_sha1': 'cb5254ae7a00cd7091de94b0084e2f5243c53467', 'mode': '100644'}, 'genuine_review': {'commit': '6e9fdf03a8e6d7920454705f9f4f535f3723c0aa', 'file': 'authority/forward/INDEPENDENT_SOURCE_REVIEW.json', 'bytes': 65692, 'sha256': '8ce623397ea86aae53a5cb1e33baa3e6ac1c61c3ada9d9c731d04daf16d74a9e', 'git_blob_sha1': '1609161f60add5c72a77a26d6a54836763b5bc25', 'mode': '100644'}, 'status': 'PASS_UNCOMPILED', 'compiled': False, 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward', 'expected_native_acceptance': False, 'public_telescope': '\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)', 'review_endpoint': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_forward', 'review_source_scope': {'new_modules': 1, 'endpoints': 1}}, {'slug': 'refined', 'candidate': {'commit': '0a7fbb03d12a0de3b2aa21ae953acfefb518f766', 'tree': '3db9d61433bc156cfb06b6d52866f3bd83c36f4b', 'root': 'research/checkpoints/f86-fourteen-three-nine-seven-middle-eleven-twelve-refined-source-20261225', 'packet_tree': 'b74a0c86ecb385233e597d11beb0d33a1f59471f'}, 'source': {'file': 'draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined.lean.txt', 'bytes': 101039, 'sha256': 'c007db0480bf4842fa03e7ef9b2c0c8046dcfc1fed8d96f4888bca1b94a44252', 'git_blob_sha1': '0e4b8ebc88ca8b6e1b77811272b39f1ef6b88447', 'mode': '100644'}, 'audit': {'file': 'draft/FullTypeAudit.lean.txt', 'bytes': 22737, 'sha256': 'a7a117fa3dc57e68e9f9958f7b42ced0186fc99e51c916672492adedeb7be89e', 'git_blob_sha1': '0e14bddfc53ca898f2fed07233be24464ad82cc6', 'mode': '100644'}, 'genuine_review': {'commit': '17997313f7f2710b96eaec4a47cecf5fce35f9b0', 'file': 'authority/refined/INDEPENDENT_SOURCE_REVIEW.json', 'bytes': 74394, 'sha256': '52f031396916932bced5a97b1b5cf8f5557c0589e4166b0031178deb3512c6f5', 'git_blob_sha1': 'd52154b7dfae3f02422fb5bce3252a4d1ac8f54e', 'mode': '100644'}, 'status': 'PASS_UNCOMPILED', 'compiled': False, 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined', 'expected_native_acceptance': False, 'public_telescope': '\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)', 'review_endpoint': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_refined', 'review_source_scope': {'new_modules': 1, 'endpoints': 1}}, {'slug': 'mirror', 'candidate': {'commit': '2c8c25630d2917e10804a59fbc71ec21cd864eef', 'tree': '65a5670f16a8adabc20ca639d6f9516363950be2', 'root': 'research/checkpoints/f86-fourteen-three-nine-seven-middle-eleven-twelve-ten-mirror-source-20261225', 'packet_tree': 'b62620c0fd716f58198c571b5b1bd0c26df2bfcc'}, 'source': {'file': 'draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror.lean.txt', 'bytes': 42002, 'sha256': 'd6b80dad471fa7d1603c36a732da2a744d8b33e172d4d2038039ddca3a0447c5', 'git_blob_sha1': 'e7c12696a29a22470ef1db5980b21f34d1cc9192', 'mode': '100644'}, 'audit': {'file': 'draft/FullTypeAudit.lean.txt', 'bytes': 25077, 'sha256': '0dd02cb05a057c4eae1b9f5f641bd1426619a138fc4dc64cb9dc276464140bf0', 'git_blob_sha1': '5a9f97b3fc8c10aad8ed5a18b4ce58439055df14', 'mode': '100644'}, 'genuine_review': {'commit': 'fc2d00d40fed63ec024b4746e91560c8c8e98b04', 'file': 'authority/mirror/INDEPENDENT_SOURCE_REVIEW.json', 'bytes': 104906, 'sha256': '4517c8778c50325550acd77f0d7880d29b62261166a707547d65d84f7a86dfcc', 'git_blob_sha1': 'eb7f39eaecbe017b8229c8fdf51b39e3a896b806', 'mode': '100644'}, 'status': 'PASS_UNCOMPILED', 'compiled': False, 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror', 'expected_native_acceptance': False, 'public_telescope': '\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)', 'review_endpoint': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror', 'review_source_scope': {'new_modules': 1, 'endpoints': 1}}, {'slug': 'fifteen', 'candidate': {'commit': '822a0f972651c8160dda7b38548804953caaa597', 'tree': 'a8180b1831860cf4533b427442bf016adf8c9b11', 'packet_tree': 'a36f08c0642a3b13c76cf2786b0b8ff454db66b2', 'root': 'research/checkpoints/f86-middle-eleven-twelve-ten-fifteen-zero-normalization-source-20261225'}, 'source': {'file': 'draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion.lean.txt', 'bytes': 37086, 'sha256': '87917384edcf7c5bc9bad9135d13346a26dd5e647f59b3ef42a7da83b1d49c51', 'git_blob_sha1': 'b151e8493139b42dd0304b283f66ca1d2780fabd', 'mode': '100644'}, 'audit': {'file': 'draft/FullTypeAudit.lean.txt', 'bytes': 26901, 'sha256': '608ab80afc52588ce5e5629a05a715da5ad4353099cb2a40a966027c3e9722a1', 'git_blob_sha1': 'c00ff39d9986b6dd8bc8ed811742775796a13d04', 'mode': '100644'}, 'genuine_review': {'commit': 'ce30d9e9c5567d52bb2171e26459c701314369b7', 'file': 'authority/fifteen/INDEPENDENT_SOURCE_REVIEW.json', 'bytes': 91276, 'sha256': '6c244f1f9651b87325922c6a8c14696c04e4aa17ee7d5715ef0fc89bada74132', 'git_blob_sha1': 'ea4183e1b90972a3d08a2f86ed71b05f3a27885a', 'mode': '100644'}, 'status': 'PASS_UNCOMPILED', 'compiled': False, 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion', 'expected_native_acceptance': False, 'public_telescope': '\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)', 'review_endpoint': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror_fifteen_exclusion', 'review_source_scope': {'new_modules': 1, 'endpoints': 1}}, {'slug': 'column24', 'candidate': {'commit': '158ed1f08e025f55e781acc779c0fa05ab2b0dea', 'tree': '3a0e5e4366d1247edf40c1473ea321d1200fdada', 'root': 'research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-column24-exclusion-source-20261225', 'packet_tree': '517724d31b04df160855647a1ca0a09c79cbb7af'}, 'source': {'bytes': 65126, 'sha256': 'd5bcd3de9b81b065cadc87b8b18d47abbe71d841ed63448a09e43393506b53b2', 'git_blob_sha1': '09883c3cbaf656c67a91a3cf1b6fa914af16d4f9', 'mode': '100644'}, 'audit': {'bytes': 27391, 'sha256': '916d4f33e706192e4e958f75c003f55500da8d2f145abbec865bf5b110fc0d20', 'git_blob_sha1': 'e8c7f7d8a683efeb8ee3e9c6f65b8dc101d7a4c9', 'mode': '100644'}, 'genuine_review': {'commit': '8853e9eec4ffce3b84071c05de0af28a3d149acd', 'file': 'authority/column24/INDEPENDENT_SOURCE_REVIEW.json', 'bytes': 90124, 'sha256': '00243631627852ae7613f2c586db433358010b108e36dfbe05a722e16cadfafb', 'git_blob_sha1': 'f559a4921e4933776618de7b2cedb60c6f2fba91', 'mode': '100644'}, 'status': 'PASS_UNCOMPILED', 'compiled': False, 'module': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenColumn24Exclusion', 'expected_native_acceptance': False, 'public_telescope': '\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)', 'review_endpoint': 'actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_column24_exclusion', 'review_source_scope': {'modules': 1, 'endpoints': 1}}]
EXACT_RUNTIME = {'compiler_version': 'Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)', 'compiler_sha256': '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023', 'libleanshared_sha256': '2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d', 'checker_source_commit': 'e11f65c651edd58d68ba260015d2bfde5102cd7f', 'checker_binary_sha256': '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9', 'inventory': {'file': 'runtime_manifest.json', 'sha256': '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'}, 'inventory_codec': 'p196-runtime-export-v1-exact-fields', 'inventory_entry_count': 5145, 'inventory_regular_file_count': 4672, 'provider': {'artifact_id': 17786433755, 'source_commit': 'f4f212529c90473e67ab365a992af37a9d9d5df9', 'archive_sha256': '5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8', 'original_manifest_sha256': '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9', 'original_tar_sha256': '0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80'}, 'hydrator_parent_count': 6, 'actual_runtime_entry_count': 5151, 'runtime_root_semantics': 'The runtime directory containing checker, toolchain and system-libraries; its own root is not an inventory entry.', 'host_libraries_policy': 'preserved for provenance; no host-library substitution'}
EXACT_CLAIM = {'taskId': 'p196-r64-middle-through-seventeen-r92-native-63-6-6', 'agentNumber': 64, 'owner': 'bowen', 'fence': 1, 'expiresAt': 1798419045864, 'status': 'active', 'resultEventId': None, 'updatedAt': 1798418145864}
ADMISSION_COMMIT = '80d5d0478ead9764872842ab226d3011ac2d5867'
ADMISSION_PIN = {'bytes': 76604, 'sha256': '82f01f5ad73dde2b3113ccd426b1959d4e9448980edc02a42b88acf2c931da64', 'git_blob_sha1': '20d1890209ddae1495051e1accf23f5e0f9ca532', 'mode': '100644'}
ACCEPTED_PREFIX = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion'
REVIEW_STATUS = 'PASS_SIX_NATIVE63_MIDDLE_THROUGH_SEVENTEEN_SOURCE_CONTROL_REVIEW_INACTIVE'

def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def regular(path):
    return path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "Duplicate JSON key: " + key)
        out[key] = value
    return out


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique_object)


def relative(name):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
         "Invalid relative path")
    path = Path(name)
    need(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name,
         "Unsafe or noncanonical relative path")
    return path


def load_helper(packet, name):
    spec = importlib.util.spec_from_file_location("r64_ten_ninth_upper_repair_" + name, packet / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def blob_sha(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def exact_body(path, spec):
    need(regular(path), "Missing regular immutable body: " + str(path))
    raw = path.read_bytes()
    need(len(raw) == spec["bytes"] and hashlib.sha256(raw).hexdigest() == spec["sha256"]
         and blob_sha(raw) == spec["git_blob_sha1"], "Complete body identity differs: " + str(path))
    return raw


def validate_sources(packet, targets, helper):
    endpoints = read_json(packet / "ENDPOINTS.json")["endpoints"]
    authorities = read_json(packet / "SOURCE_CURRENT_BINDINGS.json")["source_authorities"]
    need(len(endpoints) == len(authorities) == len(targets) == 6, "Six complete source contracts required")
    for target, endpoint, authority, exact in zip(targets, endpoints, authorities, EXACT_AUTHORITIES):
        name = target["module"]
        need(authority == exact and endpoint["module"] == name
             and target["endpoints"] == [endpoint["endpoint"]]
             and target["audit_print_names"] == {endpoint["endpoint"]: endpoint["endpoint"]}
             and target["audit_imports"] == [name], "Source authority/endpoint order differs")
        source = (packet / relative(target["source_file"])).read_text()
        audit = (packet / relative(target["audit_file"])).read_text()
        for role, text in (("source", source), ("audit", audit)):
            raw = text.encode()
            need(len(raw) == target[role + "_bytes"]
                 and hashlib.sha256(raw).hexdigest() == target[role + "_sha256"]
                 and helper.imports(text) == target[role + "_imports"], "Source/audit/import mismatch")
        review = json.loads(exact_body(packet / authority["genuine_review"]["file"], authority["genuine_review"]),
                            object_pairs_hook=unique_object)
        need(review.get("schema") == 1 and review.get("status") == "PASS_UNCOMPILED"
             and review["candidate"] == authority["candidate"]
             and review["module"] == name and review["endpoint"] == authority["review_endpoint"] == endpoint["review_endpoint"]
             and endpoint["endpoint"] == name + "." + review["endpoint"].rsplit(".", 1)[-1]
             and review["exact_source_scope"] == authority["review_source_scope"]
             and authority["review_source_scope"] in ({"new_modules": 1, "endpoints": 1}, {"modules": 1, "endpoints": 1})
             and review["compiled"] is False
             and review["native_acceptance"] is authority["expected_native_acceptance"]
             and review["new_object"] is None, "Actual independent source-review schema differs")
        for role in ("source", "audit"):
            need(review[role] == authority[role], "Actual source-review product descriptor differs")
            exact_body(packet / target[role + "_file"], authority[role])
        marker = "theorem " + endpoint["endpoint"].rsplit(".", 1)[1]
        need(source.count(marker) == 1 and audit.count("\nexample\n") == 1,
             "Ambiguous complete theorem or literal audit")
        source_type = source.split(marker, 1)[1].split(" := by", 1)[0]
        audit_type = audit.split("\nexample", 1)[1].split(" :=", 1)[0]
        need(source_type == endpoint["complete_source_type"] == review["complete_source_type"] == review["full_type"]
             and audit_type == endpoint["complete_literal_audit_type"] == review["complete_literal_audit_type"] == review["full_literal_type"]
             and endpoint["public_telescope"] == authority["public_telescope"] == review["public_telescope"],
             "Complete unchanged public/source/literal types differ")
        telescope = review["public_telescope"]
        telescope_text = telescope["text"] if type(telescope) is dict else telescope
        need(source_type.startswith(telescope_text) and audit_type.startswith(telescope_text)
             and review["original_binders"] == endpoint["original_binders"] == 17
             and review["original_premises"] == endpoint["original_premises"] == 14
             and review["original_conclusion_implications"] == endpoint["original_conclusion_implications"] == 5
             and type(review["additional_public_premises"]) is int and review["additional_public_premises"] == 0
             and type(review["new_public_premises"]) is list and review["new_public_premises"] == []
             and endpoint["additional_public_premises"] == 0 and endpoint["new_public_premises"] == [],
             "Original 17/14/five boundary or no-new-premise contract differs")
        need(re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", source) == target["source_print_names"]
             and target["source_print_names"][0] in (endpoint["endpoint"], endpoint["endpoint"].rsplit(".", 1)[-1])
             and "namespace " + name + "\n" in source
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit) == target["endpoints"],
             "Exact endpoint axiom-print mapping differs")


def validate_admission(packet, manifest, restore):
    admission = json.loads(exact_body(packet / "authority/accepted63/ROOT_NATIVE_ACCEPTANCE.json", ADMISSION_PIN),
                           object_pairs_hook=unique_object)
    prior = read_json(packet / "accepted62/accepted_imports.json")
    need(prior["enabled"] is True and len(prior["imports"]) == 62
         and prior.get("pending_roots") == [] and prior.get("context_conflicts") == [],
         "Exact admitted predecessor closure is unresolved")
    old = restore.validate_graph(prior)
    old_snapshot = {restore.module_path(n, ".olean"): r["object"]["sha256"] for n, r in old.items()}
    need(admission["status"] == "ROOT_ACCEPTED_EXACT_TWENTIETH_FOURTEEN62_NORMALIZED_NATIVE_ARTIFACT"
         and admission["native_acceptance"] is True and admission["admission_owner"] == "Root64 / bowen"
         and admission["scope"] == {"accepted_inputs_before": 62, "newly_admitted_modules": 1,
             "newly_admitted_full_endpoints": 1, "admitted_source_context_after": 63, "native_stages": 3}
         and admission["original_binders"] == 17 and admission["original_premises"] == 14
         and admission["conclusion_implications"] == 5
         and type(admission["additional_public_premises"]) is int and admission["additional_public_premises"] == 0,
         "Actual Root63 admission/full-boundary schema differs")
    need(admission["accepted_previous"]["count"] == 62
         and admission["accepted_previous"]["object_snapshot"] == old_snapshot
         and admission["accepted_after"]["count"] == 63
         and admission["source_closure"] == {"nodes": 63, "project_edges": 100, "standard_edges": 5,
             "reachable_nodes": 63, "unreachable": []}, "Current admitted snapshot/closure differs")
    need([r["stage"] for r in admission["stages"]] == ["compile", "official_replay", "imported_audit"]
         and all(r["module"] == ACCEPTED_PREFIX and r["returncode"] == 0 and r["status"] == "passed"
                 and 0 <= r["seconds"] <= 1200 and r["postcheck"]["status"] == "passed"
                 and r["postcheck"]["runtime"]["status"] == "passed" for r in admission["stages"])
         and admission["endpoint_axioms"] == {"compile": ["propext", "Classical.choice", "Quot.sound"],
             "imported_audit": ["propext", "Classical.choice", "Quot.sound"]},
         "Admitted supplier actual stages or endpoint axioms differ")
    need(manifest["enabled"] is True and manifest["pending_roots"] == [] and manifest["context_conflicts"] == []
         and manifest["imports"][:-1] == prior["imports"] and len(manifest["imports"]) == 63,
         "Historical 62 records changed or new dependency is not admitted")
    modules = restore.validate_graph(manifest)
    graph = {n: row["imports"] for n, row in modules.items()}
    snapshot = {restore.module_path(n, ".olean"): row["object"]["sha256"] for n, row in modules.items()}
    objects = read_json(packet / "authority/accepted63/ACCEPTED63_OBJECTS.json")
    need(graph == admission["source_graph"] and snapshot == admission["accepted_after"]["object_snapshot"]
         and objects["count"] == 63 and objects["objects"] == snapshot,
         "Exact 63-node source graph or same-object inventory differs")
    row = modules[ACCEPTED_PREFIX]
    need(row["source"]["sha256"] == admission["source"]["sha256"]
         and row["source"]["bytes"] == admission["source"]["bytes"]
         and row["object"]["sha256"] == admission["new_object"]["sha256"]
         and row["object"]["bytes"] == admission["new_object"]["bytes"]
         and row["original_acceptance"]["commit"] == ADMISSION_COMMIT,
         "New admitted dependency source/object pair differs")
    source = exact_body(packet / "accepted63/Source.lean.txt", admission["source"])
    need(restore.lean_imports(source) == row["imports"], "Admitted source import header differs")
    encoding = read_json(packet / "accepted63/NEW_OBJECT_ENCODING.json")
    exact_body(packet / "accepted63/NEW_OBJECT_ENCODING.json", admission["new_object"]["carrier_pin"])
    need(encoding["encoding"] == "gzip+base64-split-text" and len(encoding["parts"]) == 15
         and encoding["original_bytes"] == admission["new_object"]["bytes"]
         and encoding["original_sha256"] == admission["new_object"]["sha256"]
         and encoding["original_git_blob_sha1"] == admission["new_object"]["git_blob_sha1"]
         and admission["new_object"]["original_zip_mode_raw"] == 33188
         and admission["new_object"]["original_permission_mode"] == 420,
         "Admitted segmented carrier/modes differ")
    for part in encoding["parts"]:
        exact_body(packet / "accepted63" / relative(part["path"]), part)
    legacy_raw = (packet / "accepted62/INPUTS38_HANDOFF.json").read_bytes()
    need(hashlib.sha256(legacy_raw).hexdigest() == prior["authority"]["handoff_sha256"],
         "Exact historical R92 custody handoff differs")
    legacy = json.loads(legacy_raw, object_pairs_hook=unique_object)
    original35 = legacy["original35"]
    provider = prior["providers"]["original_r92_35"]
    records = [row["original_acceptance"]["original_record"] for row in prior["imports"]
               if row["original_acceptance"].get("cohort") == "R92_ORIGINAL35"]
    need(len(records) == 35 and len({row["module"] for row in records}) == 35
         and original35["records"] == records
         and original35["archive"] == {"artifact_id": provider["artifact_id"],
             "bytes": provider["bytes"], "run_id": provider["original_run"], "sha256": provider["sha256"]}
         and original35["current24_context_review"]["sha256"] == prior["authority"]["r92_context_review_sha256"],
         "Historical R92 archive, 35 exact records or context authority differs")
    return {"original35": original35}, modules, graph


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [] and pins.get("proposed_branch") == BRANCH
         and pins.get("proposed_workflow") == WORKFLOW_PATH, "Disabled or changed native scope/resources/route")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Exact first owned push attempt required")
    files = pins["files"]
    required = set(CODE) | {"WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json", "accepted_imports.json",
        "runtime_manifest.json", "ENDPOINTS.json", "TARGETS.json", "EXACT_SOURCE_CLOSURE.json",
        "CONTROL_REVIEW_REQUIREMENTS.json", "INDEPENDENT_CONTROL_REVIEW.json", "SOURCE_CURRENT_BINDINGS.json",
        "authority/accepted63/ROOT_NATIVE_ACCEPTANCE.json", "authority/accepted63/ACCEPTED63_OBJECTS.json",
        "accepted62/accepted_imports.json", "accepted62/ACCEPTED62_HANDOFF.json", "accepted62/INPUTS38_HANDOFF.json",
        "accepted63/NEW_OBJECT_ENCODING.json", "accepted63/Source.lean.txt", "ACCEPTED63_HANDOFF.json"}
    required.update(a["genuine_review"]["file"] for a in EXACT_AUTHORITIES)
    required.update(t[k] for t in EXACT_TARGETS for k in ("source_file", "audit_file"))
    need(required.issubset(files), "Complete frozen authority/input set required")
    frozen = {str(packet / "gate_pins.json"): digest(packet / "gate_pins.json")}
    for name, expected in files.items():
        path = packet / relative(name)
        need(type(expected) is str and re.fullmatch("[0-9a-f]{64}", expected) is not None
             and regular(path) and digest(path) == expected, "Frozen payload differs: " + name)
        frozen[str(path)] = expected
    need({p.relative_to(packet).as_posix() for p in packet.rglob("*") if p.is_file()} == set(files) | {"gate_pins.json"}
         and not any(p.is_symlink() for p in packet.rglob("*")) and Path(__file__).resolve() == packet / "run_gate.py"
         and all(files[n] == h for n, h in EXACT_HELPERS.items()), "Complete packet/helper identity differs")
    review = read_json(packet / "INDEPENDENT_CONTROL_REVIEW.json")
    need(review.get("schema") == 1 and review.get("status") == REVIEW_STATUS
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {n: files[n] for n in CODE}
         and review.get("approved_immutable_input_sha256") == {n: h for n, h in files.items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED63_HANDOFF.json"],
         "Complete genuine current independent controls missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json", "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json", "sha256": files["accepted_imports.json"], "expected_import_count": 63},
         "Exact operative review/closure descriptors differ")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")
    need(claim == EXACT_CLAIM and claim["taskId"] == TASK and claim["agentNumber"] == 64
         and claim["owner"] == "bowen" and claim["status"] == "active" and claim["resultEventId"] is None
         and type(claim["fence"]) is int and claim["fence"] == NATIVE_FENCE
         and type(pins["native_task_fence"]) is int and pins["native_task_fence"] == NATIVE_FENCE,
         "Exact frozen current task/fence issuance differs")
    helper, restore = load_helper(packet, "runtime_helpers"), load_helper(packet, "restore_imports")
    need((helper.MEMORY_BYTES, helper.WALL_SECONDS, helper.STACK_BYTES) ==
         (LIMITS["memory_bytes"], LIMITS["wall_seconds"], LIMITS["stack_bytes"]), "Resource helper differs")
    targets = pins["targets"]
    need(targets == EXACT_TARGETS == read_json(packet / "TARGETS.json")["targets"] and len(targets) == 6,
         "Exact six target sequence differs")
    validate_sources(packet, targets, helper)
    manifest = read_json(packet / "accepted_imports.json")
    handoff, modules, graph = validate_admission(packet, manifest, restore)
    available = set(modules)
    for target in targets:
        need(target["module"] not in available and set(target["source_imports"]).issubset(available),
             "Target imports a later or unavailable object")
        available.add(target["module"])
    full_graph = {**graph, **{t["module"]: t["source_imports"] for t in targets}}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    reached = set()
    def visit(name):
        if name in ("Std", "Init") or name in reached:
            return
        need(name in full_graph, "Unbound source graph import")
        reached.add(name)
        for child in full_graph[name]:
            visit(child)
    visit(targets[-1]["module"])
    need(len(full_graph) == len(reached) == 69
         and sum(i in full_graph for row in full_graph.values() for i in row) == 106
         and sum(i in ("Std", "Init") for row in full_graph.values() for i in row) == 5
         and closure["graph"] == full_graph and closure["reachable_nodes"] == 69
         and pins["runtime"] == EXACT_RUNTIME, "Full sequential closure or exact runtime differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def restore_inputs63(packet, cache_root, import_root, evidence_root, handoff, manifest, modules, helper, restore, frozen):
    prior_raw = (packet / "accepted62/accepted_imports.json").read_bytes()
    prior = json.loads(prior_raw, object_pairs_hook=unique_object)
    old_modules = restore.validate_graph(prior)
    snapshot = restore._restore_products(packet, prior_raw, prior, cache_root, import_root, evidence_root)
    plan, old_intake = bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                                    handoff, prior, old_modules, helper, frozen)
    admission = read_json(packet / "authority/accepted63/ROOT_NATIVE_ACCEPTANCE.json")
    need(snapshot == admission["accepted_previous"]["object_snapshot"]
         and restore.verify_unchanged(import_root, snapshot), "Old62 restoration differs before exact promotion")
    encoding = read_json(packet / "accepted63/NEW_OBJECT_ENCODING.json")
    pieces = []
    for part in encoding["parts"]:
        raw = exact_body(packet / "accepted63" / relative(part["path"]), part)
        need(raw.endswith(b"\n") and b"\n" not in raw[:-1], "Segment final-newline convention differs")
        pieces.append(raw[:-1])
    encoded = b"".join(pieces)
    need(len(encoded) == encoding["base64_characters"], "Complete encoded length differs")
    packed = base64.b64decode(encoded, validate=True)
    need(len(packed) == encoding["compressed_bytes"]
         and hashlib.sha256(packed).hexdigest() == encoding["compressed_sha256"], "Complete gzip carrier differs")
    with gzip.GzipFile(fileobj=io.BytesIO(packed), mode="rb") as stream:
        raw = stream.read(encoding["original_bytes"] + 1)
        need(stream.read(1) == b"", "Object exceeds its exact admitted bound")
    product = admission["new_object"]
    need(len(raw) == product["bytes"] and hashlib.sha256(raw).hexdigest() == product["sha256"]
         and blob_sha(raw) == product["git_blob_sha1"] and format(zlib.crc32(raw) & 0xffffffff, "08x") == product["crc32"],
         "Complete admitted object size/SHA/Git/CRC mismatch")
    rel_obj = helper.module_path(ACCEPTED_PREFIX, ".olean").as_posix()
    obj = import_root / relative(rel_obj)
    need(not obj.exists() and not obj.is_symlink() and rel_obj not in snapshot, "New admitted object already present")
    parents = [import_root, *[import_root / p for p in reversed(relative(rel_obj).parents) if p.as_posix() != "."]]
    for directory in parents:
        need(directory.is_dir() and not directory.is_symlink(), "Expected owned import parent absent")
        directory.chmod(0o755)
    with obj.open("xb") as stream:
        stream.write(raw)
    obj.chmod(0o444)
    snapshot[rel_obj] = product["sha256"]
    restore.freeze_imports(import_root)
    need(snapshot == admission["accepted_after"]["object_snapshot"]
         and restore.verify_unchanged(import_root, snapshot), "Exact63 promotion changed a prior object")
    source = evidence_root / helper.module_path(ACCEPTED_PREFIX, ".lean")
    need(not source.exists(), "Admitted source destination already exists")
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_bytes((packet / "accepted63/Source.lean.txt").read_bytes())
    source.chmod(0o444)
    exact_body(source, admission["source"])
    frozen[str(source)] = admission["source"]["sha256"]
    plan[rel_obj] = {"target": str(obj), "object_sha256": product["sha256"]}
    prior_intake = evidence_root / "prior62-intake.json"
    prior_intake.write_bytes((evidence_root / "intake.json").read_bytes())
    frozen[str(prior_intake)] = digest(prior_intake)
    current = {**old_intake, "schema": "p196-six-native63-admitted-intake-v1", "status": "passed",
        "prior62_intake_sha256": digest(prior_intake), "object_snapshot": snapshot,
        "manifest_sha256": digest(packet / "accepted_imports.json"), "native_commands_run": 0,
        "modules": old_intake["modules"] + [{"module": ACCEPTED_PREFIX,
            "imports": modules[ACCEPTED_PREFIX]["imports"], "source_path": str(source), "object_path": str(obj),
            "source_sha256": admission["source"]["sha256"], "source_bytes": admission["source"]["bytes"],
            "object_sha256": product["sha256"], "object_bytes": product["bytes"],
            "original_acceptance": modules[ACCEPTED_PREFIX]["original_acceptance"]}],
        "exact_admitted63_promotion": {"admission_commit": ADMISSION_COMMIT,
            "carrier_sha256": admission["new_object"]["carrier_pin"]["sha256"], "part_count": 15,
            "raw_bytes": len(raw), "sha256": product["sha256"], "git_blob_sha1": blob_sha(raw),
            "crc32": product["crc32"], "original_zip_mode_raw": 33188, "original_permission_mode": 420,
            "installed_permission_mode": 292, "old_objects_unchanged": 62}}
    (evidence_root / "intake.json").write_text(json.dumps(current, indent=2) + "\n")
    frozen[str(evidence_root / "intake.json")] = digest(evidence_root / "intake.json")
    return snapshot, plan, current


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 62, "Sixty-two original inputs were not restored")
    by_name = {row["module"]: row for row in intake["modules"]}
    plan = {}
    for name, row in modules.items():
        actual = by_name[name]
        source = evidence_root / helper.module_path(name, ".lean")
        obj = import_root / helper.module_path(name, ".olean")
        need(regular(source) and regular(obj)
             and digest(source) == row["source"]["sha256"]
             and digest(obj) == row["object"]["sha256"]
             and source.stat().st_size == row["source"]["bytes"]
             and obj.stat().st_size == row["object"]["bytes"]
             and helper.imports(source.read_text()) == row["imports"]
             and actual["original_acceptance"] == row["original_acceptance"]
             and stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444,
             "Restored source/object/import/provenance/mode differs: " + name)
        relative_object = helper.module_path(name, ".olean").as_posix()
        need(snapshot[relative_object] == row["object"]["sha256"], "Restored snapshot differs")
        plan[relative_object] = {"target": str(obj), "object_sha256": row["object"]["sha256"]}
        frozen[str(source)] = row["source"]["sha256"]
    need(set(snapshot) == set(plan), "Extra or missing original object")
    archive_sha = handoff["original35"]["archive"]["sha256"]
    archive = cache_root / "payloads" / archive_sha
    need(regular(archive) and digest(archive) == archive_sha
         and archive.stat().st_size == handoff["original35"]["archive"]["bytes"],
         "Original R92 archive custody differs")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == 695 and len(set(names)) == 695, "Original R92 member inventory differs")
        for name in names:
            relative(name.rstrip("/"))
        for old in handoff["original35"]["records"]:
            selected = old["source_records"] + [old["object"]]
            if old["trace"] is not None:
                selected.append(old["trace"])
            for spec in selected:
                zi = z.getinfo(spec["path"])
                need(not zi.is_dir() and zi.file_size == spec["bytes"]
                     and stat.S_IFMT(zi.external_attr >> 16) in (0, stat.S_IFREG)
                     and stat.S_IMODE(zi.external_attr >> 16) == spec["mode"],
                     "Original selected R92 member mode/size/type differs")
            if old["trace"] is not None:
                trace = evidence_root / "original-receipts" / (old["trace"]["sha256"] + ".bin")
                need(regular(trace) and digest(trace) == old["trace"]["sha256"], "Original trace differs")
                key = hashlib.sha256(b"leanprover/lean4:v4.19.0")
                for path in (import_root / helper.module_path(old["module"], ".olean"), trace):
                    with path.open("rb") as stream:
                        for block in iter(lambda: stream.read(1048576), b""):
                            key.update(block)
                need(key.hexdigest() == old["original_provider_replay_key"],
                     "Existing original trace/object key identity differs")
            else:
                need(old["original_provider_replay_key"] is None, "Absent original key was fabricated")
    for path in evidence_root.rglob("*"):
        if path.is_file() and not path.is_symlink():
            frozen[str(path)] = digest(path)
    return plan, intake


def main():
    need(len(sys.argv) in (3, 4), "Usage: run_gate.py PACKET NEW_WORK_DIRECTORY [--check]")
    packet = Path(sys.argv[1]).resolve(strict=True)
    pins = read_json(packet / "gate_pins.json")
    if pins.get("enabled") is not True:
        print(json.dumps({"status": "disabled", "native_processes_started": 0}), flush=True)
        return 2
    helper, restore, targets, handoff, manifest, modules, graph, frozen = preflight(packet, pins)
    if len(sys.argv) == 4:
        need(sys.argv[3] == "--check", "Unknown preflight-only argument")
        print(json.dumps({"status": "preflight_passed", "scope": SCOPE, "native_processes_started": 0}), flush=True)
        return 0
    work = Path(sys.argv[2]).absolute()
    import_root = Path(os.environ["P196_GLOBAL39_IMPORT_ROOT"]).absolute()
    cache_root = Path(os.environ["P196_GLOBAL39_CACHE_ROOT"]).resolve(strict=True)
    runtime_root = Path(os.environ["P196_GLOBAL39_RUNTIME_ROOT"]).resolve(strict=True)
    roots = (work, import_root, cache_root, packet, runtime_root)
    need(all(p.resolve() == p for p in roots), "Physical roots must be canonical")
    need(not any(a == b or a in b.parents or b in a.parents
                 for i, a in enumerate(roots) for b in roots[i + 1:]), "Input/runtime/work roots must be disjoint")
    work.mkdir(parents=True, exist_ok=False)
    source_root, object_root, output = work / "lean", work / "objects", work / "evidence"
    for path in (source_root, object_root, output):
        path.mkdir()
    record = {"schema": SCHEMA + "-receipt", "status": "running",
              "source_commit": os.environ.get("GITHUB_SHA"), "pins_sha256": digest(packet / "gate_pins.json"),
              "targets": [], "stages": [], "native_processes_started": 0,
              "old_source_compilations": 0, "old_replays": 0, "canonical_key_updates": 0,
              "canonical_activation": False, "scope": SCOPE}
    plan, objects, runtime_context, frozen_modes = None, {}, None, {}

    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")

    def postcheck(partial=None):
        result = helper.check_state(object_root, plan, objects, frozen, partial)
        result["restored_objects"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed", "count": len(snapshot)}
        if result["restored_objects"]["status"] != "passed":
            result["status"] = "failed"
        result["mode_failures"] = [name for name, mode in frozen_modes.items()
                                  if not Path(name).is_file() or stat.S_IMODE(Path(name).stat().st_mode) != mode]
        if result["mode_failures"]:
            result["status"] = "failed"
        if runtime_context is not None:
            result["runtime"] = helper.verify_runtime_inventory(*runtime_context)
            if result["runtime"]["status"] != "passed":
                result["status"] = "failed"
        record["latest_postcheck"] = result
        save()
        need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")
        return result

    save()
    try:
        evidence_root = output / "imports"
        snapshot, plan, intake = restore_inputs63(packet, cache_root, import_root, evidence_root,
                                                handoff, manifest, modules, helper, restore, frozen)
        record.update(accepted_import_snapshot=snapshot, accepted_import_links=plan,
                      accepted_import_count=63, prior62_count=62, newly_admitted_dependency_count=1,
                      source_graph={**graph, **{t["module"]: t["source_imports"] for t in targets}},
                      intake_sha256=digest(evidence_root / "intake.json"),
                      original_acceptance_authority=manifest["authority"],
                      original_unknown_runtime_fields_preserved=True)
        helper.install_links(object_root, plan)
        for target in targets:
            source = source_root / helper.module_path(target["module"], ".lean")
            audit = source_root / "Audits" / (target["module"].split(".")[-1] + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            audit.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(packet / target["source_file"], source)
            shutil.copyfile(packet / target["audit_file"], audit)
            frozen[str(source)], frozen[str(audit)] = target["source_sha256"], target["audit_sha256"]
        sysroot = Path(os.environ["LEAN_SYSROOT"]).resolve(strict=True)
        compiler = sysroot / "bin/lean"
        checker = Path(os.environ["P196_GLOBAL39_CHECKER"]).resolve(strict=True)
        runtime = pins["runtime"]
        need(sysroot == runtime_root / "toolchain"
             and checker == runtime_root / "checker/.lake/build/bin/lean4checker",
             "Compiler/checker are outside the exact exported runtime")
        for path, expected in ((compiler, runtime["compiler_sha256"]),
                               (sysroot / "lib/lean/libleanshared.so", runtime["libleanshared_sha256"]),
                               (checker, runtime["checker_binary_sha256"])):
            need(regular(path) and digest(path) == expected, "Pinned compiler/library/checker differs")
            frozen[str(path)] = expected
        runtime_context = helper.prepare_runtime_inventory(packet, runtime, runtime_root, output)
        record["runtime_inventory_before_native"] = helper.verify_runtime_inventory(*runtime_context)
        need(record["runtime_inventory_before_native"]["status"] == "passed",
             "Full runtime inventory failed before any native process")
        frozen_modes = {name: stat.S_IMODE(Path(name).stat().st_mode) for name in frozen}
        frozen_modes.update({str(import_root / helper.module_path(n, ".olean")): 0o444 for n in modules})
        project_path = str(object_root)
        env = dict(os.environ, LEAN_PATH=project_path, LEAN_NUM_THREADS="1",
                   PATH=str(sysroot / "bin") + os.pathsep + os.environ.get("PATH", ""))
        record.update(lean_path=project_path, project_lean_roots=[project_path],
                      runtime=runtime, version_probes=0)
        postcheck()
        limits = helper.limits
        WALL_SECONDS = helper.WALL_SECONDS
        rel = helper.rel

        def stage(target, stage_name, command, new_object=None):
            label = target["module"].split(".")[-1] + "." + stage_name
            log = output / (label + ".log")
            row = {"module": target["module"], "stage": stage_name, "command": command,
                   "cwd": str(source_root), "log": log.name, "status": "running"}
            record["stages"].append(row)
            record["native_launch_attempts"] = record.get("native_launch_attempts", 0) + 1
            save()
            started = time.monotonic()
            try:
                with log.open("wb") as stream:
                    proc = subprocess.Popen(command, cwd=source_root, env=env, stdout=stream,
                                            stderr=subprocess.STDOUT, preexec_fn=limits)
                    record["native_processes_started"] += 1
                    save()
                    try:
                        row["returncode"] = proc.wait(timeout=WALL_SECONDS)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait()
                        row["returncode"] = 124
                        row["timeout"] = True
            except OSError as exc:
                row["status"], row["returncode"] = "launch_failed", None
                row["launch_error"] = str(exc)
                row["seconds"] = time.monotonic() - started
                row["log_sha256"] = digest(log)
                save()
                postcheck()
                raise
            row["seconds"] = time.monotonic() - started
            row["log_sha256"] = digest(log)
            row["status"] = "passed" if row["returncode"] == 0 else "failed"
            if new_object is not None and row["returncode"] == 0:
                path = object_root / rel(new_object)
                if not regular(path):
                    raise RuntimeError("Compiler succeeded without the required regular object")
                objects[new_object] = digest(path)
            row["postcheck"] = postcheck(new_object if row["returncode"] != 0 else None)
            save()
            print(json.dumps(row), flush=True)
            if row["returncode"] != 0:
                raise RuntimeError("Actual stage failure: " + label)
            return log

        flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
        for target in targets:
            name = target["module"]
            relative_object = helper.module_path(name, ".olean").as_posix()
            obj = object_root / relative(relative_object)
            obj.parent.mkdir(parents=True, exist_ok=True)
            need(not obj.exists() and not obj.is_symlink(), "Refusing an existing new target object")
            stage(target, "compile", [str(compiler), *flags, "-o", str(obj),
                                     helper.module_path(name, ".lean").as_posix()], relative_object)
            same_hash = objects[relative_object]
            stage(target, "official_replay", [str(checker), name])
            need(digest(obj) == same_hash, "Same-object replay identity changed")
            log = stage(target, "imported_audit", [str(compiler), *flags, "Audits/" + name.split(".")[-1] + ".lean"])
            axioms = helper.parse_axioms(log.read_text(), target)
            need(len(axioms) == 1, "Exact one-endpoint target audit differs")
            need(digest(obj) == same_hash, "Same-object imported audit identity changed")
            record["targets"].append({"module": name, "status": "passed", "source_sha256": target["source_sha256"],
                                      "audit_sha256": target["audit_sha256"], "object_sha256": same_hash,
                                      "trace_sha256": None, "canonical_replay_key": None,
                                      "endpoint_axioms": axioms})
            postcheck()
        need(len(record["targets"]) == 6 and len(record["stages"]) == 18
             and record["native_processes_started"] == 18 and record["native_launch_attempts"] == 18
             and len(objects) == 6 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 6
             and [(r["module"], r["stage"]) for r in record["stages"]] ==
             [(t["module"], stage_name) for t in targets for stage_name in ("compile", "official_replay", "imported_audit")],
             "Exact six-module/six-endpoint/eighteen-stage scope differs")
        record["status"] = "passed"
        record["acceptance_scope"] = "Only six complete original17/14/five endpoints, in the reviewed dependency order. Exactly63 admitted inputs remain unchanged and restore-only. No accepted-source compilation/replay, canonical key update or main publication."
        save()
        return 0
    except Exception as exc:
        record["status"], record["failure"] = "failed", str(exc)
        if plan is not None:
            try:
                record["failure_postcheck"] = helper.check_state(object_root, plan, objects, frozen)
                record["failure_import_modes"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed"}
                if runtime_context is not None:
                    record["failure_runtime_postcheck"] = helper.verify_runtime_inventory(*runtime_context)
            except Exception as extra:
                record["failure_postcheck"] = {"status": "failed", "failure": str(extra)}
        save()
        raise


if __name__ == "__main__":
    sys.exit(main())
