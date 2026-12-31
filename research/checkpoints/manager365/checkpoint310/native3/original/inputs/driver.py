#!/usr/bin/env python3
"""Original7 native3: two admitted objects and exactly39 remaining gates.

The owner launcher supplies one original setup clock, a fresh official runtime
build record, and the already materialized exact 250-provider root. This driver
does not authenticate self-asserted owner strings, acquire provider bytes, build
the checker, compile/replay providers, claim a task, or grant an adoption.
"""
import time
PROGRAM_START = time.monotonic()
import argparse
import base64
import datetime
import fcntl
import gzip
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import resource
import selectors
import signal
import stat
import subprocess
import sys
import zlib

TASK = "p196-manager365-original7-first-return-native"
REPO = "taco-jpg/p196-algorithm"
OWNER_REFERENCE = "https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8245182641"
TOTAL = 600.0
PRIOR_DEBIT = 421.0
ENTRY_SECONDS = 179.0
RECOVERY_RESERVE = 0.0
WORK_SECONDS = 149.0
HARD_SECONDS = 157.0
NATIVE_ATTEMPT = 3
MEMORY = 8589934592
STACK = 67108864
LOG_CAP = 8388608
FLAGS = ["-j1", "-s65536", "-DElab.async=false",
         "-DwarningAsError=true", "-DautoImplicit=false"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SOURCE_BUNDLE = "9b1e684e62fe24a6705463ac69659637f71e2986"
PROVIDER_TRANSPORT = "43242e0dbfdc517fbd142e26f04634cf23291320"
PROVIDER_BINDINGS_SHA256 = "770fc431ac76d4359958425112fb83234e2249162ea8fe0234103f777c5f1a16"
TARGET_BINDINGS = json.loads(r'''[{"order":1,"module":"P196.Direct196Nongrowth.TwoEntryActualPrefixResidual","source":{"bytes":5741,"sha256":"7f5713f31442dc05db602215b74186d7786c66859e435207ca4c4ce7723f811c","git_blob":"21e960aeb7fdd14d92918182fe1642541851e593"},"audit":{"bytes":2561,"sha256":"12cbfd057be6e2fdfac2ed08aa5c03e46e2e08b3f6ddd742be3479ef1a9bd8b8","git_blob":"2cc59f59500f3d0dc7bf234ee9b75cb1c4a5b8b6"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryActualPrefixResidual.lean","audit_path":"audits/TwoEntryActualPrefixResidual.full4_23.lean","source_imports":["P196.Direct196Nongrowth.IncomingEntryFrontier","P196.Direct196Overflow.BThreeFourTenSaturated"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryActualPrefixResidual"],"full_examples":4,"explicit_arguments":23,"queries":[{"name":"Direct196Nongrowth.TwoEntryActualPrefixResidual.TwoSourceResidual","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryActualPrefixResidual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryActualPrefixResidual.same_two_source_residual","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryActualPrefixResidual","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryActualPrefixResidual.RefinedEntryCases","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryActualPrefixResidual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryActualPrefixResidual.first_hit_two_source_residual","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryActualPrefixResidual","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":2,"module":"P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition","source":{"bytes":7706,"sha256":"1a9f936c491bf95cb16b54be6201e9efc204e89a53a57e475e7318ca1dac1da6","git_blob":"478a3ea3ad39f8674a35d75bee9c3a312e97d263"},"audit":{"bytes":3269,"sha256":"3a46d2dbb9159fe0a3f0137b2d998d44153525906f8f54d3c3c8f9e6c302ae96","git_blob":"bf07e68256efd4d147e774e0e30e163094bd5ce6"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryHeadThirteenTransition.lean","audit_path":"audits/TwoEntryHeadThirteenTransition.full9_25.lean","source_imports":["P196.Direct196History100.Scalar","P196.Agent124ForwardInvariant.A124W3Final","P196.Direct196Overflow.ZeroGapASecondActual"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition"],"full_examples":9,"explicit_arguments":25,"queries":[{"name":"Direct196Nongrowth.TwoEntryHeadThirteenTransition.HeadThirteenSafe","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenTransition.ForwardBackground","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenTransition.background_next","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenTransition.growth_head_le_ten","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenTransition.nongrowth_head_thirteen_iff","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenTransition.next_safe_iff_boundary","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenTransition.actual_head_thirteen_predecessor","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenTransition.earlyDigit","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenTransition.early_actual_step_failure","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":3,"module":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","source":{"bytes":17023,"sha256":"7588192c8870cdd0ba01de3f0f6e93683b57ecc3cb61bbe581fcd89ab1e24df7","git_blob":"d0f1effd62e7dee207e3533eb5b46132d33990fb"},"audit":{"bytes":6204,"sha256":"d6f20fd4f29ba2131e38c313f1afbcc374f1899078bb280d064c1153e8b041e9","git_blob":"82de6961fa99461876fa0fb1dab0e7ad090d8705"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryTwoAncestorBoundary.lean","audit_path":"audits/TwoEntryTwoAncestorBoundary.full13_40.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition","P196.Direct196History100.Criterion","P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary"],"full_examples":13,"explicit_arguments":40,"queries":[{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.head_six_image_modes","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.actual_head_thirteen_two_ancestors","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.FixedTwoAncestorBoundary","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.smallHDigit","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.smallPDigit","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.smallGDigit","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.largeHDigit","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.largePDigit","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.largeGDigit","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.small_certificate","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.large_certificate","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.large_scalar_and_prefix_boundary","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwoAncestorBoundary.nongrowing_68715_boundary","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":4,"module":"P196.Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual","source":{"bytes":8421,"sha256":"240556a82ed25f912c80b8587f76952e3d40f6968d03a24fadd4ddc1b027c21d","git_blob":"a20887f978f3ade25432fabc28f771b11120712a"},"audit":{"bytes":3713,"sha256":"c0c2c13b053b868aba87a6d3e34632a70eeb7bcb4a32965bdfbacccc6550b479","git_blob":"bd5454616b5f4d88b483e72db75d17fc421babc0"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryHeadThirteenCompatibilityActual.lean","audit_path":"audits/TwoEntryHeadThirteenCompatibilityActual.NEW_CURRENT.full3_13.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryActualPrefixResidual","P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary","P196.Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual"],"full_examples":3,"explicit_arguments":13,"queries":[{"name":"Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual.HeadThirteenAncestry","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual.CompatibleEntryCases","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual.first_hit_two_source_compatibility","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":5,"module":"P196.Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility","source":{"bytes":4940,"sha256":"9da9aa8fc0cda75bed0716d0051173f0838739e41043507c10e1b8410a2c7232","git_blob":"215a6c5965c60810fb7e0789789344a9776efc2b"},"audit":{"bytes":3976,"sha256":"0d78ae28ce3d8571c50ee1aedc75651c354ef9a0bebe9cff546334ae2ab52c82","git_blob":"821b488470e266a54038d994e7bbf4e687c73bd1"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryActualThreeFourNineCompatibility.lean","audit_path":"audits/TwoEntryActualThreeFourNineCompatibility.full4_18.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual","P196.Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility"],"full_examples":4,"explicit_arguments":18,"queries":[{"name":"Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.HeadThirteen349Ancestry","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.Compatible349EntryCases","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.same_head13_oldest_349","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.first_hit_two_source_349","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":6,"module":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","source":{"bytes":22918,"sha256":"a7b360f2150625d96849c4e948556d7faff4ad5401c04609a1ecc187ae62f836","git_blob":"68c4acc3b24f9efcf34e62c6393e7fa49ff04929"},"audit":{"bytes":6023,"sha256":"e423d8d78b110abbc597521bc193b46789713440cdfd0238517021ba636a8279","git_blob":"96ab02acc5064725cd94f4c4b386441422ef818b"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryTwelveOneSeventeenAncestry.lean","audit_path":"audits/TwoEntryTwelveOneSeventeenAncestry.full14_73.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry"],"full_examples":14,"explicit_arguments":73,"queries":[{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenPorts","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.ThreeZeroNinePorts","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.TwelveOneSeventeenDigits","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenDigits","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual12117Ancestry","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual349FurtherAncestry","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.incoming_12117_ports","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.incoming_6018_ports","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.retained_further_words","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.output_12117_digits","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.output_6018_digits","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.actual_12117_ancestry","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.same_349_further","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.actual_349_further","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":7,"module":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility","source":{"bytes":5229,"sha256":"36d50be3811e9708e8199e2006d75920b80de2ef9ed9d16934ed5b51434297a5","git_blob":"c1797ac4416d3255e7b8674da8c1d021b851be12"},"audit":{"bytes":4207,"sha256":"fafc2bb1442d0338d18f8e208ddf9ff00d014f39aa98018566e0f064f762d297","git_blob":"fe8a96a9704e069b2e1c1c12d148f9918c2d6f6d"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryTwelveOneSeventeenCompatibility.lean","audit_path":"audits/TwoEntryTwelveOneSeventeenCompatibility.full4_18.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility","P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility"],"full_examples":4,"explicit_arguments":18,"queries":[{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility.HeadThirteen349FurtherAncestry","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility.Compatible349FurtherEntryCases","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility.same_head13_oldest_349_further","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility.first_hit_two_source_349_further","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":8,"module":"P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn","source":{"bytes":11865,"sha256":"64b08b0062c7630f113f41f6d022f974b534ebb718a49dd3b652de79142a5d81","git_blob":"7a15c131a9a7ebb6bba1732272ca9acacc42ae71"},"audit":{"bytes":1877,"sha256":"30a4c4e1893ff6e98a0b20dbb0a702c1eaff070884a4bb24b46eba81d84c59a9","git_blob":"510f90610f779f4efe047f16a239a0b045723022"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryHeadThirteenNextGuardColumn.lean","audit_path":"audits/TwoEntryHeadThirteenNextGuardColumn.full3_21.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry","P196.Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn"],"full_examples":3,"explicit_arguments":21,"queries":[{"name":"Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.Next349GuardPorts","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.actual_349_fourth_bound","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.next_guard_ports","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"NEW_VERIFICATION_ORIGINAL_OBJECT_CUSTODY_MISSING","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":9,"module":"P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual","source":{"bytes":6265,"sha256":"ac1e412d78bf1592e5fbcddd5329f611fde46121d154fa1c70d42f6c2c58857d","git_blob":"b05ed945191e214a7b0c89a2adbe139bc859537d"},"audit":{"bytes":4451,"sha256":"835c875913674cc0af74fee664f83c9007652a4ce0e5d9704efb30af9650e3ef","git_blob":"ba9dbe8c40420b9b5681689c4fda0853b4b6ff78"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryHeadThirteenNextGuardActual.lean","audit_path":"audits/TwoEntryHeadThirteenNextGuardActual.full4_18.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility","P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual"],"full_examples":4,"explicit_arguments":18,"queries":[{"name":"Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual.HeadThirteen349GuardAncestry","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual.Compatible349GuardEntryCases","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual.same_head13_guard_column","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual.first_hit_two_source_next_guard","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":10,"module":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn","source":{"bytes":19474,"sha256":"8be42d56cea0a677d7cde5019507713d9ba2ec8167aebdfce0d50c264b67b96c","git_blob":"b9e5b15d99e8785f02e5231bb17d32a537c96dd3"},"audit":{"bytes":4265,"sha256":"7b1aaf345708c5f28756f5babc6fe01a8a9ac977837b14e94d62610998171b44","git_blob":"cac50ffd028cde45855432d72e926c849459d3c4"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryHeadThirteenFourthGuardColumn.lean","audit_path":"audits/TwoEntryHeadThirteenFourthGuardColumn.full5_27.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn"],"full_examples":5,"explicit_arguments":27,"queries":[{"name":"Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.FourthGuardCases","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Third349CarryCases","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Next349FourthData","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.next_guard_fourth","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.upper_port_excludes_fourth","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":11,"module":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual","source":{"bytes":6844,"sha256":"6e42002e9f9f2a850d200d343da96ba065dff2e0a815386367e0deb0053f3ea4","git_blob":"ecdd3fc5f4ae7d60f3459ffc55a9b1af6869aca3"},"audit":{"bytes":4846,"sha256":"776fa4107262e271c84ae647b08709b30425d0ffc2780688a7c12062bb3ac91b","git_blob":"6f4f1865ae6c1a2e9cd980870ce4719cdb330465"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryHeadThirteenFourthGuardActual.lean","audit_path":"audits/TwoEntryHeadThirteenFourthGuardActual.full4_18.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual","P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual"],"full_examples":4,"explicit_arguments":18,"queries":[{"name":"Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.HeadThirteen349FourthAncestry","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.Compatible349FourthEntryCases","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.same_head13_fourth_column","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.first_hit_two_source_fourth_guard","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":12,"module":"P196.Direct196Nongrowth.TwoEntryUniformNineBandStart","source":{"bytes":9175,"sha256":"2ac3ecb8704866ecf755ca92d6da1a160b9595eabd4f452732b86a1c542192f4","git_blob":"b67051076e864d7c43cdc921d8c0bec1082f2bcf"},"audit":{"bytes":1890,"sha256":"8a85765c44d848a5faa0d4aefd013734c5a5f968861236b4b70af8285b00df64","git_blob":"58cfae75244bb6b47810beb122f9304dcdfbf8c1"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryUniformNineBandStart.lean","audit_path":"audits/TwoEntryUniformNineBandStart.full1_17.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual","P196.Direct196Nongrowth.TwoEntryUniformNineBandCore"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryUniformNineBandStart"],"full_examples":1,"explicit_arguments":17,"queries":[{"name":"Direct196Nongrowth.TwoEntryUniformNineBandStart.selected_original_nine_run","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryUniformNineBandStart","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":13,"module":"P196.Direct196Nongrowth.TwoEntryCoupledNineContext","source":{"bytes":1457,"sha256":"da40645505dad4e18afeaf7eb8d94b046e26d49420a730b130ae5e31045dcabc","git_blob":"54c7b9b289bcd3b385ec4852fe9bdf51687b007a"},"audit":{"bytes":978,"sha256":"4ed444733d84db209aaff2f34705a0c451d5a24d4a86adf7c7d8afc3e3ba4198","git_blob":"736c6f3f3988d5bc11ba9388f060cafceaf89f45"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryCoupledNineContext.lean","audit_path":"audits/TwoEntryCoupledNineContext.full1_8.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn","P196.Direct196Nongrowth.TwoEntryCoupledNineBandCore"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryCoupledNineContext"],"full_examples":1,"explicit_arguments":8,"queries":[{"name":"Direct196Nongrowth.TwoEntryCoupledNineContext.same_context_from_original_fields","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryCoupledNineContext","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":14,"module":"P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineContext","source":{"bytes":4433,"sha256":"63b33c23964bb42b4039a738f6b92c0300e65e693a3305cc3a802191b90aaea4","git_blob":"cd93b92d61a7b7ac57d29e3c587502a0aaf0ee5a"},"audit":{"bytes":3042,"sha256":"920dfcd23d9233ab6410d0cd9035eb8228719ee4a472e2b9073cf2a297247996","git_blob":"e04c4ab3aceb351817bd026be6c4034b732fe13f"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryGrowingCoupledNineContext.lean","audit_path":"audits/TwoEntryGrowingCoupledNineContext.full3_25.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry","P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineCore"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineContext"],"full_examples":3,"explicit_arguments":25,"queries":[{"name":"Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.ActualGrowingCoupledPredecessor","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineContext","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.retain_existing_actual_predecessor","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineContext","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.enrich_same_actual_first_exit","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineContext","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]},{"order":15,"module":"P196.Direct196Nongrowth.TwoEntryFirstReturnActual","source":{"bytes":12086,"sha256":"e7cd5dc28ad98d4e05ee236c8062562444a2fa8de333b3a53a6a75cbe368a195","git_blob":"7cbe1c1bd6702668202da73107fc17717dc1c5c8"},"audit":{"bytes":9802,"sha256":"521c1a0c9e589363f8cf5fcee05587d079ca023dfe8bcf9c0fd97dfe3784d229","git_blob":"9b0e2357041fc7a082e02e4245549fdf79ba655b"},"source_path":"sources/P196/Direct196Nongrowth/TwoEntryFirstReturnActual.lean","audit_path":"audits/TwoEntryFirstReturnActual.combined.full8_50.lean","source_imports":["P196.Direct196Nongrowth.TwoEntryUniformNineBandStart","P196.Direct196Nongrowth.TwoEntryCoupledNineContext","P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineContext","P196.Direct196Nongrowth.TwoEntryPostReturnCarryCore"],"audit_imports":["P196.Direct196Nongrowth.TwoEntryFirstReturnActual"],"full_examples":8,"explicit_arguments":50,"queries":[{"name":"Direct196Nongrowth.TwoEntryFirstReturnActual.FullReturnAt","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryFirstReturnActual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryFirstReturnActual.SameActualReturnPacket","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryFirstReturnActual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryFirstReturnActual.HeadThirteen349ReturnAncestry","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryFirstReturnActual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryFirstReturnActual.Compatible349ReturnEntryCases","kind":"def","owner":"P196.Direct196Nongrowth.TwoEntryFirstReturnActual","expected_axioms":"EMPTY"},{"name":"Direct196Nongrowth.TwoEntryFirstReturnActual.attach_same_return","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryFirstReturnActual","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryFirstReturnActual.same_head13_returns","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryFirstReturnActual","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryFirstReturnActual.first_hit_two_source_returns","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryFirstReturnActual","expected_axioms":"SUBSET_STANDARD_THREE"},{"name":"Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.first_hit_two_source_fourth_guard","kind":"theorem","owner":"P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual","expected_axioms":"SUBSET_STANDARD_THREE"}],"entry_classification":"FIRST_ENTRY_SOURCE_ONLY","stages":["01-strict","02-official-replay","03-full-audit"]}]''')
RUNTIME_POLICY = json.loads(r'''{"schema":"P196_ORIGINAL7_FRESH_RUNTIME_POLICY_V1","lean_version":"4.19.0","toolchain":"leanprover/lean4:v4.19.0","official_release":{"url":"https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst","bytes":343842845,"sha256":"6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"},"checker_source_commit":"e11f65c651edd58d68ba260015d2bfde5102cd7f","checker_source_archive":{"url":"https://codeload.github.com/leanprover/lean4checker/tar.gz/e11f65c651edd58d68ba260015d2bfde5102cd7f","identity":{"bytes":13846,"sha256":"232175865b9e207480425051373d50d68328aa21eeaf2c1b438f2bd686a1aa85","git_blob":"4be953fad4e97b82885dedcea98ff72d7a9c1d88"}},"files":[{"role":"lean_runtime","path":"bin/lean","identity":{"bytes":8880,"sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","git_blob":"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d"},"permissions":493},{"role":"lean_runtime","path":"lib/lean/libleanshared.so","identity":{"bytes":153918616,"sha256":"2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d","git_blob":"87db9c4cfbbb0066ea995b6143156d6e6254ad23"},"permissions":420},{"role":"lean_runtime","path":"lib/lean/libleanshared_1.so","identity":{"bytes":6120,"sha256":"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098","git_blob":"0cfdce3a78003e57b671ecef7c7b8a86b32021bf"},"permissions":420},{"role":"lean_runtime","path":"lib/lean/libInit_shared.so","identity":{"bytes":6120,"sha256":"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098","git_blob":"0cfdce3a78003e57b671ecef7c7b8a86b32021bf"},"permissions":420}],"checker_output":"FRESH_BUILD_MUST_MATCH_EXACT_ALREADY_CUSTODIED_NATIVE2_BINARY_BEFORE_PROOF","stdlib_manifest_identity":{"bytes":298950,"sha256":"3ed3dbdaa60c313d25c44331f1cb4bb492d0053ae7ec79406fa106b2e7bae124","git_blob":"126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"},"stdlib_files":1471,"checker_output_identity":{"bytes":154840392,"sha256":"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","git_blob":"a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"},"checker_binary_custody":{"original_run":52920935511,"archive_id":18311462481,"archive_bytes":173255331,"archive_sha256":"a3e0befb5c068799327de29bec9df424861ad4a9300082d5d5b35e445fb03a03","member":"checker/.lake/build/bin/lean4checker","runtime_record":"456ccd1f8677cf530cb18593e7cd0515417bd371","recovery_index":"5973eba4702449b11ac02125afd8a665797596de","classification":"ORIGINAL_ARCHIVE_ONLY_EXACT_BINARY_EQUALITY_REQUIRED","new_duplicate_binary_upload":false}}''')
MATERIALIZATION_POLICY = json.loads(r'''{"source":{"bytes":42979,"sha256":"323814cb09e3f877a0f263eeef4c57d8676670aa982124d581334f1d60912ceb","git_blob":"78de1e0667b380f44bad99de1d8c727d6add5cad"},"required_status":"ALL_500_ORIGINAL_FILES_MATERIALIZED_DATA_ONLY","plan_inputs":{"O7_ACQ_RESOURCES.json":{"bytes":449517,"sha256":"350848fe85b2b9185ebfd9ae968559152956dd071cd7cca6681a014be83b8d7c","git_blob":"39b44ccb3d3a0ab92146b93bc117786abf4a7a76"},"O7_ACQ_CONTAINERS.json":{"bytes":162046,"sha256":"52b6fff247cb99f33c2371252cb6ab2cb9116edd8c74400d98c2cc4dfdd1975c","git_blob":"e006d424f628ca5816c721e62db00d43a4dc020b"},"O7_ACQ_RECIPES.json":{"bytes":792873,"sha256":"5a5577bf6f46846690da0400bad10fbb33883cd9834f410a16405a75ee13e88a","git_blob":"7199502c55d6c563821269706305835d1c963fe2"},"O7_ACQ_INLINE_SOURCES.json":{"bytes":560125,"sha256":"40f0c94fbc9ad64b52d2f356ecf8f6576005db3f229db749b6982d5df7b20f3e","git_blob":"cdda45f55136890a60105e605b2401f396a4b0b0"},"O7_ACQ_REFERENCE_RESOLUTION.json":{"bytes":99208,"sha256":"040adacdcbc96ee43ac86d5265e1d8c683438f5620c3778c68466db25ba6f6f7","git_blob":"d4f01a9fb0d89fb8dd5400f39088971e349ac0ba"}},"expected_provider_files":500}''')
START = PROGRAM_START
DEADLINE = START + WORK_SECONDS
HARD_DEADLINE = START + HARD_SECONDS
ROOT = None
CURRENT = None
LOCK = None
TRACKED = {}
TRACKED_RECORDS = 0
COPIED_PROVIDER_PATHS = set()
PREFIX_RECORD_PINS = json.loads(r'''[{"bytes":46204,"sha256":"b4dca8f85f847a619240d40a3a5fa6d7ec09c43fd333e96c10412a2c0ba25099","git_blob":"353188b382a6e0b7cbe1b175036876f6229f51b8"},{"bytes":3246,"sha256":"82bbafb0ab6968ebeca727e067c1de84d32371a96f3bbb9d6bc5db72bbde3616","git_blob":"456ccd1f8677cf530cb18593e7cd0515417bd371"},{"bytes":3662,"sha256":"1787995aeefc9dedff3cf1253458cb1c767d2f181dd04feb3a1d3dcdebf1821c","git_blob":"8dcc43347c395baec0927f3870b7b48478462e16"},{"bytes":23047,"sha256":"010e76814ee1cd75686daf2d2a10a65a12176eb4cd4cd924948eed5e28ed331c","git_blob":"5f70d68b8a37a92b0089a8db12a7d9a55d2e05b0"},{"bytes":864,"sha256":"8bc74a4aae7b3da2aa79534847a52619e77330f562f542d293ae67d8d1792f56","git_blob":"5ce2dfa719ea00187d420b314db11206d792ed6f"},{"bytes":10038,"sha256":"b3798520673764c20497ba99803d704bbba253256a7694c89dc44b139df5a9cf","git_blob":"68353a101ecf26e64f9e4165fc2c7a46d85f9fa3"},{"bytes":1164,"sha256":"7ed188d0e820a30f44967ca95c8a47295e25c066c0daaae7706506db09dce5e2","git_blob":"caff07fb063773ae85226034fe3543dce14e4554"},{"bytes":91063,"sha256":"670165471087cd6b1c49790c87e890c20880bf19b7142ffdaef2ba9c735ef04b","git_blob":"978766421e5e867690502860b8e15f752bfdf447"},{"bytes":473,"sha256":"2ccd2fa8abf3bc25ba2794f8d5b51f03fc0427b8936d468a51ffee59f71cc81d","git_blob":"75a8de816de96fbf0d384c5a0ec3e4ffe85c7b6d"},{"bytes":63,"sha256":"fd6a681d5c422666240b2b8b02d81e2de60875642c58f06da4984b6c8856b18d","git_blob":"e76d32cde6846d6211018954ea8e9ac6ba26bd70"},{"bytes":11048,"sha256":"1ae80827fe235c6c005095d4564eae298fb720788ad5a752292ae4387a3feec4","git_blob":"8dd5d6edcb233cfe3b6fcd2de977bd83b2ef8109"},{"bytes":1172,"sha256":"54b76933869175e821c93a81af940e38f516987d6327ca338b62d4e95f91abf0","git_blob":"61ba54ce9e24fa173d6d9da915490f4c121d1f27"},{"bytes":172787,"sha256":"1b19cea80501a1d9130084d883a0d08342052807a5e5f6deb36493a7e097e0ba","git_blob":"af67ffd0dcb36b9e18310de5ee2b73d9228bfa60"},{"bytes":1075,"sha256":"b2d4779280251ac932cc950b56d3f3179987b91d724db15ee9c0cfd1b77ea9e1","git_blob":"cd2e616ae49e172e43338a0dffc28f95a44de9f9"},{"bytes":65,"sha256":"61de211d7a1d00418013ed507f3b38122766b3a158a1b879c9ae8eed0b4d026f","git_blob":"56b5d1cc71fc7590aee6b5dac9916840a41def33"}]''')
PREFIX_ADMISSION = "5f70d68b8a37a92b0089a8db12a7d9a55d2e05b0"
PREFIX_ACCOUNTING = "5ce2dfa719ea00187d420b314db11206d792ed6f"
ORIGINAL_BUNDLE = json.loads(r'''{"bytes":1502684,"sha256":"145f0a77d092628c95c0cac7323a135f6ddffa87bec90a5c236180593f874745","git_blob":"e8e4d4f3621688d00c6daef320d591f2532c1807"}''')
R = {"schema": "P196_ORIGINAL7_FIFTEEN_TARGET_EXECUTION_V1", "task": TASK,
     "attempt": NATIVE_ATTEMPT, "status": "INITIALIZING", "events": [], "stages": [], "targets": [],
     "target_count": 15, "expected_gates": 45, "full_examples": 80,
     "new_target_count": 13, "new_gate_count": 39, "inherited_targets": [],
     "inherited_gate_count": 6, "new_full_examples": 67, "new_explicit_arguments": 346,
     "explicit_arguments": 394, "axiom_queries": 80,
     "provider_compile": 0, "provider_replay": 0, "provider_acquisition": 0,
     "checker_build_by_driver": 0, "automatic_retry": 0, "automatic_claim": 0,
     "adopted": False, "scope_is_distinct_new_task": False,
     "same_task_control_correction": True, "prior_debit_seconds": PRIOR_DEBIT,
     "entry_cap_seconds": ENTRY_SECONDS, "recovery_reserve_seconds": RECOVERY_RESERVE,
     "owner_authentication": "EXTERNAL_AUTHENTICATED_GITHUB_OWNER_RUN_LEDGER_REQUIRED"}

class StopRun(Exception):
    pass

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def left():
    return DEADLINE - time.monotonic()

def budget(reserve=0.0):
    if left() <= reserve:
        raise StopRun("CUMULATIVE_BUDGET_EXHAUSTED")

def on_alarm(signum, frame):
    raise StopRun("CUMULATIVE_BUDGET_STOP_WITH_CLEANUP_RESERVE")

def ident(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode()
                                    + b"\0" + data).hexdigest()}

def exact(data, pin, label):
    got = ident(data)
    for k in ("bytes", "sha256", "git_blob"):
        if k in pin and got[k] != pin[k]:
            raise StopRun("IDENTITY_MISMATCH " + label + " " + k)
    return got

def file_id(path, pin=None):
    budget()
    path = Path(path)
    if not path.is_file():
        raise StopRun("MISSING_FILE " + str(path))
    size = path.stat().st_size
    s = hashlib.sha256()
    g = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    n = 0
    with path.open("rb") as src:
        while True:
            budget()
            block = src.read(1048576)
            if not block:
                break
            n += len(block)
            s.update(block)
            g.update(block)
    got = {"bytes": n, "sha256": s.hexdigest(), "git_blob": g.hexdigest()}
    if n != size:
        raise StopRun("FILE_CHANGED_DURING_READ " + str(path))
    if pin:
        for k in ("bytes", "sha256", "git_blob"):
            if k in pin and got[k] != pin[k]:
                raise StopRun("FILE_IDENTITY_MISMATCH " + str(path) + " " + k)
    return got

def rel(text):
    p = PurePosixPath(text)
    if p.is_absolute() or not p.parts or any(x in (".", "..") for x in p.parts):
        raise StopRun("UNSAFE_RELATIVE_PATH")
    return Path(*p.parts)

def write_json(path, obj):
    path = Path(path)
    data = (json.dumps(obj, indent=2, ensure_ascii=False) + "\n").encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".partial")
    with temp.open("wb") as out:
        out.write(data)
        out.flush()
        os.fsync(out.fileno())
    os.replace(temp, path)
    return ident(data)

def save():
    if ROOT is not None:
        R["elapsed_seconds"] = time.monotonic() - START
        R["cumulative_elapsed_seconds"] = PRIOR_DEBIT + R["elapsed_seconds"]
        R["remaining_seconds"] = max(0.0, TOTAL - R["cumulative_elapsed_seconds"])
        R["remaining_entry_seconds"] = max(0.0, ENTRY_SECONDS - R["elapsed_seconds"])
        R["remaining_work_seconds"] = max(0.0, left())
        write_json(ROOT / "EXECUTION.json", R)

def unique_json(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "DUPLICATE_JSON_KEY")
            out[key] = value
        return out
    return json.loads(raw, object_pairs_hook=pairs)

def require(value, message):
    if not value:
        raise StopRun(message)

def strict_regular(path):
    path = Path(path)
    require(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(),
            "NONREGULAR_OR_SYMLINK_FILE " + str(path))
    return path

def absolute_regular(text):
    require(isinstance(text, str) and Path(text).is_absolute(), "ABSOLUTE_FILE_REQUIRED")
    return strict_regular(Path(text))

def pin_shape(pin, label):
    require(isinstance(pin, dict) and type(pin.get("bytes")) is int and pin["bytes"] >= 0
            and isinstance(pin.get("sha256"), str)
            and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None
            and isinstance(pin.get("git_blob"), str)
            and re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"]) is not None,
            "INVALID_PIN " + label)
    return pin

def load_bounded_record(path, pin, label, cap=4194304):
    path = strict_regular(path)
    pin_shape(pin, label)
    require(pin["bytes"] <= cap and path.stat().st_size == pin["bytes"],
            "RECORD_SIZE_BOUND " + label)
    raw = path.read_bytes()
    exact(raw, pin, label)
    return raw, unique_json(raw)

def static_check(bundle):
    require(bundle.get("schema") == "P196_ORIGINAL7_FIFTEEN_TARGET_INPUT_V1",
            "INPUT_SCHEMA")
    policy = bundle["policy"]
    require(policy["task"] == TASK and policy["status"] == "PREPARED_DISABLED_SAME_TASK_CONTINUATION"
            and policy["cumulative_seconds"] == TOTAL
            and policy["prior_debit_seconds"] == PRIOR_DEBIT
            and policy["entry_cap_seconds"] == ENTRY_SECONDS
            and policy["recovery_reserve_seconds"] == RECOVERY_RESERVE
            and PRIOR_DEBIT + ENTRY_SECONDS + RECOVERY_RESERVE == TOTAL
            and policy["work_cutoff_seconds"] == WORK_SECONDS
            and policy["outer_hard_exit_seconds"] == HARD_SECONDS
            and policy["strict_flags"] == FLAGS
            and policy["owner_comment"] == OWNER_REFERENCE
            and policy["provider_compile"] == 0 and policy["provider_replay"] == 0
            and policy["automatic_retry"] == 0 and policy["source_mutation"] == 0
            and policy["expected_target_count"] == 15
            and policy["expected_gate_count"] == 45
            and policy["expected_full_examples"] == 80
            and policy["expected_explicit_arguments"] == 394
            and policy["expected_new_target_count"] == 13 and policy["expected_new_gate_count"] == 39
            and policy["inherited_target_count"] == 2 and policy["inherited_gate_count"] == 6
            and policy["new_full_examples"] == 67 and policy["new_explicit_arguments"] == 346,
            "FIXED_SCOPE_POLICY")
    require(bundle["original_source_bundle"] == SOURCE_BUNDLE
            and bundle["provider_transport_artifact"] == PROVIDER_TRANSPORT,
            "ORIGINAL_SOURCE_PROVIDER_SELECTION")
    require(len(bundle["files"]) == 30 and len(bundle["targets"]) == 15
            and len(bundle["providers"]) == 250, "EXACT_INPUT_COUNTS")
    projection = [{k: target[k] for k in TARGET_BINDINGS[index]}
                  for index, target in enumerate(bundle["targets"])]
    require(projection == TARGET_BINDINGS, "EXACT_FIFTEEN_TARGET_BINDINGS")
    provider_keys = ("module", "source", "object", "source_path", "object_path",
                     "imports", "new_compilation", "new_replay")
    provider_projection = [{key: p[key] for key in provider_keys} for p in bundle["providers"]]
    encoded_providers = json.dumps(provider_projection, ensure_ascii=False,
                                  separators=(",", ":")).encode()
    require(hashlib.sha256(encoded_providers).hexdigest() == PROVIDER_BINDINGS_SHA256,
            "EXACT_250_PROVIDER_BINDINGS")
    files = {}
    for item in bundle["files"]:
        path = str(rel(item["path"]))
        require(path == item["path"] and path not in files, "DUPLICATE_INPUT_PATH")
        pin_shape(item["identity"], path)
        exact(item["body"].encode(), item["identity"], path)
        files[path] = item
    graph = bundle["graph"]
    require(graph["node_count"] == 265 and graph["project_edges"] == 428
            and graph["external_edges"] == 8 and len(graph["nodes"]) == 265
            and len(graph["edges"]) == 428 and len(graph["external"]) == 8,
            "EXACT_CLOSED_GRAPH_COUNTS")
    nodes = {row["module"]: row for row in graph["nodes"]}
    require(len(nodes) == 265, "DUPLICATE_GRAPH_NODE")
    provider_names = {p["module"] for p in bundle["providers"]}
    target_names = {t["module"] for t in bundle["targets"]}
    require(len(provider_names) == 250 and len(target_names) == 15
            and not provider_names.intersection(target_names)
            and provider_names.union(target_names) == set(nodes), "EXACT_GRAPH_PARTITION")
    available = set(provider_names)
    for p in bundle["providers"]:
        node = nodes[p["module"]]
        require(node["role"] == "EXISTING_PROVIDER" and node["source"] == p["source"]
                and node["object"] == p["object"] and node["imports"] == p["imports"]
                and p["new_compilation"] == 0 and p["new_replay"] == 0,
                "PROVIDER_GRAPH_IDENTITY")
        require(p["source_path"] == "sources/" + p["module"].replace(".", "/") + ".lean"
                and p["object_path"] == "lib/" + p["module"].replace(".", "/") + ".olean",
                "PROVIDER_EXACT_PATH")
        require(all(dep in provider_names or dep in ("Std", "Lean")
                    for dep in p["imports"]), "PROVIDER_DEPENDS_ON_PENDING_TARGET")
    selected_paths = set()
    for index, target in enumerate(bundle["targets"], 1):
        node = nodes[target["module"]]
        require(target["order"] == index and node["source"] == target["source"]
                and node["imports"] == target["source_imports"], "TARGET_GRAPH_IDENTITY")
        require(target["source_path"] == "sources/" + target["module"].replace(".", "/") + ".lean",
                "TARGET_EXACT_PATH")
        source, audit = files[target["source_path"]], files[target["audit_path"]]
        require(source["identity"] == target["source"] and audit["identity"] == target["audit"],
                "SOURCE_AUDIT_IDENTITY")
        require(imports(source["body"]) == target["source_imports"]
                and imports(audit["body"]) == target["audit_imports"], "LITERAL_IMPORTS")
        require(all(dep in available or dep in ("Std", "Lean")
                    for dep in target["source_imports"]), "TARGET_NOT_TOPOLOGICAL")
        require(all(dep == target["module"] or dep in available or dep in ("Std", "Lean")
                    for dep in target["audit_imports"]), "AUDIT_NOT_TOPOLOGICAL")
        require(query_names(audit["body"]) == [q["name"] for q in target["queries"]],
                "EXACT_FULL_AUDIT_QUERY_SEQUENCE")
        require(len(re.findall(r"^example\b", audit["body"], re.M)) == target["full_examples"],
                "FULL_AUDIT_EXAMPLE_COUNT")
        require(all(q["expected_axioms"] in ("EMPTY", "SUBSET_STANDARD_THREE")
                    and q["kind"] in ("def", "theorem") for q in target["queries"]),
                "FULL_AUDIT_AXIOM_POLICY")
        selected_paths.update((target["source_path"], target["audit_path"]))
        available.add(target["module"])
    require(selected_paths == set(files), "NO_EXTRA_INPUT_FILES")
    require(sum(t["full_examples"] for t in bundle["targets"]) == 80
            and sum(t["explicit_arguments"] for t in bundle["targets"]) == 394
            and sum(len(t["queries"]) for t in bundle["targets"]) == 80
            and sum(q["expected_axioms"] == "EMPTY" for t in bundle["targets"]
                    for q in t["queries"]) == 37, "FULL_80_394_QUERY_COUNTS")
    next_guard = bundle["targets"][7]
    require(next_guard["entry_classification"] == "NEW_VERIFICATION_ORIGINAL_OBJECT_CUSTODY_MISSING"
            and next_guard["historical_custody_gap"]["new_verification_is_not_original_recovery"] is True,
            "NEXT_GUARD_NEW_VERIFICATION_CLASSIFICATION")
    reachable, edges, external = set(), set(), set()
    pending = [bundle["targets"][-1]["module"]]
    while pending:
        name = pending.pop()
        if name in reachable:
            continue
        require(name in nodes, "MISSING_SOURCE_NODE")
        reachable.add(name)
        for dep in nodes[name]["imports"]:
            if dep in nodes:
                edges.add((name, dep))
                pending.append(dep)
            else:
                require(dep in ("Std", "Lean"), "UNBOUND_EXTERNAL_IMPORT")
                external.add((name, dep))
    require(reachable == set(nodes)
            and edges == {(e["from"], e["to"]) for e in graph["edges"]}
            and external == {(e["from"], e["to"]) for e in graph["external"]},
            "CLOSED_ENDPOINT_IMPORT_GRAPH")
    require(bundle["runtime"] == RUNTIME_POLICY
            and bundle["materialization"] == MATERIALIZATION_POLICY,
            "EXACT_RUNTIME_MATERIALIZATION_POLICY")
    standard = bundle["stdlib_manifest_body"].encode()
    exact(standard, RUNTIME_POLICY["stdlib_manifest_identity"], "standard manifest")
    require(unique_json(standard) == bundle["stdlib"]
            and bundle["stdlib_manifest_identity"] == RUNTIME_POLICY["stdlib_manifest_identity"]
            and len(bundle["stdlib"]["files"]) == 1471, "EXACT_1471_STANDARD_MANIFEST")
    return files

def tracked(label):
    global TRACKED_RECORDS
    result = [{"path": path, "identity": file_id(strict_regular(path), pin)}
              for path, pin in TRACKED.items()]
    TRACKED_RECORDS += 1
    path = ROOT / "tracked" / ("%03d.json" % TRACKED_RECORDS)
    snapshot = write_json(path, result)
    event("TRACKED_INPUT_READBACK", label=label, files=len(result),
          record_path=str(path), record_identity=snapshot)
    return {"files": len(result), "full_record_identity": snapshot}


def event(kind, **items):
    R["events"].append({"kind": kind, "utc": utc(),
                        "elapsed_seconds": time.monotonic() - START, **items})
    save()

def install(path, data, pin):
    budget()
    exact(data, pin, str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as out:
        out.write(data)
    TRACKED[str(path)] = file_id(path, pin)

def imports(body):
    return [x for line in re.findall(r"^import\s+([^\n]+)$", body, re.M)
            for x in line.strip().split()]

def query_names(body):
    return re.findall(r"^#print\s+axioms\s+(\S+)\s*$", body, re.M)

def stdlib(bundle, lean_root, label):
    for e in bundle["stdlib"]["files"]:
        file_id(lean_root / rel(e["path"]), e)
    event("STDLIB_READBACK", label=label, files=1471, all_match=True,
          manifest=bundle["stdlib_manifest_identity"])

def child_limits():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    resource.setrlimit(resource.RLIMIT_STACK, (STACK, STACK))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    cpu = max(1, math.ceil(min(1200.0, left())))
    resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))
    signal.setitimer(signal.ITIMER_REAL, 0)

def kill_current():
    if CURRENT is not None and CURRENT.poll() is None:
        try:
            os.killpg(CURRENT.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            CURRENT.wait(timeout=1.0)
        except subprocess.TimeoutExpired:
            R["cleanup_wait_timed_out"] = True

def run_stage(kind, module, argv, env):
    global CURRENT
    budget(10.0)
    before = tracked(module + ":" + kind + ":before")
    budget(10.0)
    log = ROOT / "targets" / module / (kind + ".log")
    log.parent.mkdir(parents=True, exist_ok=True)
    cap = min(1200.0, left() - 6.0)
    rec = {"module": module, "kind": kind, "command": argv,
           "cwd": str(ROOT / "sources"), "environment": env,
           "started_utc": utc(), "status": "STARTING", "wall_limit_seconds": cap,
           "memory_bytes": MEMORY, "stack_bytes": STACK, "log_limit_bytes": LOG_CAP,
           "log_path": str(log), "inputs_before": before}
    R["stages"].append(rec)
    save()
    start = time.monotonic()
    outcome = None
    written = 0
    try:
        with log.open("xb") as out:
            CURRENT = subprocess.Popen(argv, cwd=ROOT / "sources", env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          start_new_session=True, preexec_fn=child_limits)
            rec["pid"] = CURRENT.pid
            rec["status"] = "RUNNING"
            save()
            sel = selectors.DefaultSelector()
            sel.register(CURRENT.stdout, selectors.EVENT_READ)
            pipe_open = True
            try:
                while CURRENT.poll() is None or pipe_open:
                    if time.monotonic() - start >= cap or left() <= 6.0:
                        outcome = "TIME_LIMIT"
                        kill_current()
                        break
                    for key, _ in sel.select(0.05):
                        block = os.read(key.fileobj.fileno(), 65536)
                        if not block:
                            sel.unregister(key.fileobj)
                            pipe_open = False
                            continue
                        room = LOG_CAP - written
                        out.write(block[:room])
                        written += min(room, len(block))
                        if len(block) > room:
                            outcome = "OUTPUT_LIMIT"
                            rec["omitted_output_at_least_bytes"] = len(block) - room
                            kill_current()
                            break
                    if outcome is not None:
                        break
                rec["returncode"] = CURRENT.wait(timeout=1.0)
            finally:
                sel.close()
                CURRENT.stdout.close()
        if outcome is None:
            outcome = "EXIT_ZERO" if rec["returncode"] == 0 else "PROCESS_FAILURE"
    except BaseException as exc:
        kill_current()
        rec["exception"] = {"type": type(exc).__name__, "message": str(exc)}
        raise
    finally:
        rec["elapsed_seconds"] = time.monotonic() - start
        rec["finished_utc"] = utc()
        rec["status"] = outcome or "INTERRUPTED_OR_STARTUP_FAILURE"
        if log.is_file():
            rec["log_identity"] = ident(log.read_bytes())
        CURRENT = None
        save()
    rec["inputs_after"] = tracked(module + ":" + kind + ":after")
    rec["all_inputs_unchanged"] = rec["inputs_before"] == rec["inputs_after"]
    save()
    if outcome != "EXIT_ZERO":
        raise StopRun(kind + "_" + outcome)
    text = log.read_text("utf-8", errors="replace")
    if "sorryAx" in text or re.search(r"(^|\n).*\berror:", text):
        raise StopRun(kind + "_REJECTED_DIAGNOSTIC")
    return rec, text

def check_axioms(text, target):
    pattern = re.compile(r"'([^'\n]+)'\s+(?:does not depend on any axioms|"
                         r"depends on axioms:\s*\[([^\]]*)\])", re.S)
    found, residue, pos = [], [], 0
    for match in pattern.finditer(text):
        residue.append(text[pos:match.start()])
        pos = match.end()
        ax = [] if match.group(2) is None else [
            x.strip() for x in match.group(2).split(",") if x.strip()]
        found.append({"name": match.group(1), "axioms": ax})
    residue.append(text[pos:])
    if "".join(residue).strip():
        raise StopRun("UNPARSED_FULL_AUDIT_OUTPUT")
    if [x["name"] for x in found] != [x["name"] for x in target["queries"]]:
        raise StopRun("FULL_AUDIT_QUERY_ORDER_OR_COUNT")
    for got, want in zip(found, target["queries"]):
        if not set(got["axioms"]).issubset(AXIOMS):
            raise StopRun("NONSTANDARD_AXIOM")
        if want["expected_axioms"] == "EMPTY" and got["axioms"]:
            raise StopRun("DEFINITION_DEPENDS_ON_AXIOMS")
    return found

def capture(path, module):
    budget(5.0)
    raw = path.read_bytes()
    pin = ident(raw)
    zipped = gzip.compress(raw, mtime=0)
    encoded = base64.b64encode(zipped).decode("ascii")
    parts = []
    directory = ROOT / "capture" / module
    for number, offset in enumerate(range(0, len(encoded), 260000), 1):
        budget(3.0)
        part = {"encoding": "base64-fragment-of-gzip", "index": number,
                "base64_fragment": encoded[offset:offset + 260000]}
        dest = directory / ("part%03d.json" % number)
        parts.append({"index": number, "path": str(dest),
                      "identity": write_json(dest, part)})
    exact(gzip.decompress(base64.b64decode(encoded, validate=True)), pin, "capture roundtrip")
    result = {"module": module, "object": pin, "object_path": str(path),
              "compressed": ident(zipped), "parts": parts, "roundtrip_exact": True,
              "publication": "LOCAL_CAPTURE_ONLY",
              "encoding": "Concatenate base64_fragment by index; base64-decode; gzip-decompress."}
    write_json(directory / "MANIFEST.json", result)
    return result


def verify_runtime(bundle, args, owner):
    raw, record = load_bounded_record(Path(args.runtime_record),
                                     owner["runtime_record_identity"], "runtime record")
    require(record.get("schema") == "P196_ORIGINAL7_FRESH_RUNTIME_BUILD_V1"
            and record.get("task") == TASK and record.get("attempt") == NATIVE_ATTEMPT
            and record.get("task_start_monotonic") == START
            and record.get("lean_version") == "4.19.0"
            and record.get("toolchain") == "leanprover/lean4:v4.19.0",
            "FRESH_RUNTIME_RECORD_SCOPE")
    release = record["official_release"]
    expected_release = RUNTIME_POLICY["official_release"]
    observed_release = pin_shape(release["observed_identity"], "official release")
    require(release["bytes"] == expected_release["bytes"]
            and release["sha256"] == expected_release["sha256"]
            and observed_release["bytes"] == expected_release["bytes"]
            and observed_release["sha256"] == expected_release["sha256"]
            and release.get("url", expected_release["url"]) == expected_release["url"],
            "OFFICIAL_RELEASE_IDENTITY")
    require(record["checker_source_commit"] == RUNTIME_POLICY["checker_source_commit"]
            and record["checker_source_archive"] == RUNTIME_POLICY["checker_source_archive"]
            and record["checker_build_count"] == 1 and record["checker_build_exit_code"] == 0
            and record.get("historical_checker_output_is_operative_pin") is True
            and record.get("checker_binary_custody") == RUNTIME_POLICY["checker_binary_custody"],
            "ONE_FRESH_OFFICIAL_CHECKER_BUILD")
    command = record["checker_build_command"]
    require(isinstance(command, list) and command and
            all(isinstance(arg, str) and arg and "\0" not in arg for arg in command),
            "CHECKER_BUILD_COMMAND_RECORD")
    started, finished = (record["checker_build_started_monotonic"],
                         record["checker_build_finished_monotonic"])
    require(isinstance(started, (int, float)) and isinstance(finished, (int, float))
            and math.isfinite(started) and math.isfinite(finished)
            and START <= started <= finished <= PROGRAM_START
            and finished < DEADLINE, "CHECKER_BUILD_SAME_SETUP_CLOCK")
    require(record["runtime_files"] == RUNTIME_POLICY["files"]
            and record["stdlib_manifest_identity"] == bundle["stdlib_manifest_identity"]
            and record["stdlib_file_count"] == 1471, "RUNTIME_STANDARD_PINS")
    lean_root = Path(args.lean_root).resolve(strict=True)
    checker = absolute_regular(args.checker).resolve(strict=True)
    require(lean_root.is_dir(), "LEAN_ROOT_REQUIRED")
    for item in record["runtime_files"]:
        path = strict_regular(lean_root / rel(item["path"]))
        require(stat.S_IMODE(path.stat().st_mode) == item["permissions"], "RUNTIME_PERMISSION")
        TRACKED[str(path)] = file_id(path, item["identity"])
        if item["path"] == "bin/lean":
            require(os.access(path, os.X_OK), "LEAN_NOT_EXECUTABLE")
    output = record["checker_output"]
    require(set(output) == {"path", "identity"}
            and absolute_regular(output["path"]).resolve(strict=True) == checker,
            "FRESH_CHECKER_OUTPUT_PATH")
    pin_shape(output["identity"], "fresh checker output")
    require(output["identity"] == RUNTIME_POLICY["checker_output_identity"],
            "FRESH_CHECKER_MUST_EQUAL_CUSTODIED_NATIVE2_BINARY")
    TRACKED[str(checker)] = file_id(checker, output["identity"])
    require(os.access(checker, os.X_OK), "FRESH_CHECKER_NOT_EXECUTABLE")
    for key in ("checker_build_stdout", "checker_build_stderr"):
        entry = record[key]
        require(set(entry) == {"path", "identity"}, "CHECKER_BUILD_LOG_SCHEMA")
        path = absolute_regular(entry["path"])
        pin_shape(entry["identity"], key)
        require(entry["identity"]["bytes"] <= LOG_CAP, "CHECKER_BUILD_LOG_BOUND")
        TRACKED[str(path)] = file_id(path, entry["identity"])
        install(ROOT / "runtime_evidence" / (key + ".log"),
                path.read_bytes(), entry["identity"])
    install(ROOT / "RUNTIME_RECORD.json", raw, owner["runtime_record_identity"])
    TRACKED[str(Path(args.runtime_record).resolve(strict=True))] = owner["runtime_record_identity"]
    R["runtime"] = {"record": owner["runtime_record_identity"],
                    "record_path": str(ROOT / "RUNTIME_RECORD.json"),
                    "official_release": release,
                    "official_checker_source_commit": record["checker_source_commit"],
                    "checker_output": output, "fresh_build": True,
                    "historical_checker_output_is_operative_pin": True,
                    "checker_binary_custody": RUNTIME_POLICY["checker_binary_custody"],
                    "checker_build_by_driver": 0}
    event("FRESH_RUNTIME_VERIFIED", runtime_record=owner["runtime_record_identity"],
          checker_output=output["identity"], runtime_files=4, standard_files=1471)
    return lean_root, checker

def verify_materialized_providers(bundle, args, owner):
    raw, result = load_bounded_record(Path(args.materializer_result),
                                     owner["materializer_result_identity"], "materializer result")
    require(result.get("schema") == "p196.original7.exact250-provider-materialization.v1"
            and result.get("status") == MATERIALIZATION_POLICY["required_status"]
            and result.get("task_reference") == OWNER_REFERENCE
            and result.get("source_script_identity") == MATERIALIZATION_POLICY["source"]
            and result.get("plan_inputs") == MATERIALIZATION_POLICY["plan_inputs"]
            and result.get("source_transport") == PROVIDER_TRANSPORT
            and result.get("caller_started_monotonic") == START
            and result.get("caller_deadline_monotonic") == DEADLINE,
            "MATERIALIZER_SAME_PLAN_CLOCK_SCOPE")
    require(START <= result["materializer_started_monotonic"] <= PROGRAM_START
            and len(result["resources"]) == 200 and len(result["containers"]) == 16
            and len(result["outputs"]) == 500
            and result["provider_compile"] == 0 and result["provider_replay"] == 0
            and result["native_calls"] == 0 and result["ref_updates"] == 0
            and result["pending_original7_targets_executed"] == 0
            and result["authority_granted"] is False and result["admission_granted"] is False,
            "MATERIALIZER_TERMINAL_DATA_ONLY")
    provider_root = Path(args.provider_root).resolve(strict=True)
    require(provider_root.is_dir() and not Path(args.provider_root).is_symlink(),
            "PROVIDER_DIRECTORY_REQUIRED")
    require(ROOT != provider_root and provider_root not in ROOT.parents
            and ROOT not in provider_root.parents, "SEPARATE_PROVIDER_DRIVER_ROOTS")
    rows = {}
    for item in result["outputs"]:
        key = (item["module"], item["side"])
        require(key not in rows, "DUPLICATE_MATERIALIZED_PROVIDER")
        rows[key] = item
    expected_paths = set()
    files = []
    for provider in bundle["providers"]:
        for side, path_field, pin_field in (("source", "source_path", "source"),
                                           ("object", "object_path", "object")):
            key = (provider["module"], side)
            require(key in rows, "MISSING_PROVIDER_RESULT")
            row = rows[key]
            relative = provider[path_field]
            pin = provider[pin_field]
            require(row["path"] == relative and row["identity"] == pin,
                    "PROVIDER_MATERIALIZER_BINDING")
            path = strict_regular(provider_root / rel(relative))
            observed = file_id(path, pin)
            if side == "source":
                require(imports(path.read_text("utf-8")) == provider["imports"],
                        "PROVIDER_LITERAL_IMPORTS")
            TRACKED[str(path)] = observed
            expected_paths.add(relative)
            files.append({"module": provider["module"], "side": side,
                          "path": str(path), "identity": observed,
                          "materializer_recipe_kind": row["recipe_kind"]})
    require(len(expected_paths) == 500 and len(rows) == 500, "EXACT_500_PROVIDER_RESULTS")
    observed_paths = set()
    for top in ("sources", "lib"):
        directory = provider_root / top
        require(directory.is_dir() and not directory.is_symlink(), "PROVIDER_ROOT_LAYOUT")
        for path in directory.rglob("*"):
            budget()
            require(not path.is_symlink(), "PROVIDER_TREE_SYMLINK")
            if path.is_file():
                strict_regular(path)
                observed_paths.add(path.relative_to(provider_root).as_posix())
            else:
                require(path.is_dir(), "PROVIDER_TREE_SPECIAL_FILE")
    require(observed_paths == expected_paths, "EXACT_500_PROVIDER_PATHS")
    install(ROOT / "MATERIALIZER_RESULT.json", raw, owner["materializer_result_identity"])
    TRACKED[str(Path(args.materializer_result).resolve(strict=True))] = owner["materializer_result_identity"]
    record = {"task": TASK, "provider_modules": 250, "provider_files": 500,
              "files": files, "materializer_result": owner["materializer_result_identity"],
              "provider_compile": 0, "provider_replay": 0, "provider_acquisition": 0,
              "original_trace_presence": "NOT_INFERRED_FROM_CURRENT_SOURCE_OBJECT_ROOT"}
    result_pin = write_json(ROOT / "PROVIDERS_VERIFIED.json", record)
    event("ALL_250_PROVIDERS_VERIFIED", record=result_pin, files=500,
          provider_compile=0, provider_replay=0, provider_acquisition=0)
    return provider_root

def stage_combined_object_root(bundle, provider_root):
    """Exact DATA copies; all P196 objects share one Lean package root."""
    expected = set()
    target_paths = {str(ROOT / "lib" / rel(t["module"].replace(".", "/") + ".olean"))
                    for t in bundle["targets"]}
    records = []
    for provider in bundle["providers"]:
        budget(10.0)
        source = strict_regular(provider_root / rel(provider["object_path"]))
        destination = ROOT / rel(provider["object_path"])
        require(str(destination) not in target_paths and str(destination) not in expected,
                "COMBINED_PROVIDER_TARGET_COLLISION")
        raw = source.read_bytes()
        COPIED_PROVIDER_PATHS.add(str(destination))
        install(destination, raw, provider["object"])
        expected.add(str(destination))
        records.append({"module": provider["module"], "original": str(source),
                        "resolved_object": str(destination),
                        "identity": provider["object"], "operation": "EXACT_DATA_COPY"})
    require(len(records) == 250, "EXACT_250_COMBINED_PROVIDER_OBJECTS")
    observed = set()
    for path in (ROOT / "lib").rglob("*"):
        budget(5.0)
        require(not path.is_symlink(), "COMBINED_TREE_SYMLINK")
        if path.is_file():
            strict_regular(path)
            observed.add(str(path))
        else:
            require(path.is_dir(), "COMBINED_TREE_SPECIAL_FILE")
    require(observed == expected, "EXACT_COMBINED_PROVIDER_OBJECT_PATHS")
    record = {"schema": "p196.original7.combined-package.v1", "task": TASK,
              "attempt": NATIVE_ATTEMPT, "provider_objects": 250,
              "native_calls": 0, "provider_compile": 0, "provider_replay": 0,
              "original_provider_root": str(provider_root), "package_root": str(ROOT / "lib"),
              "reason": "Lean4.19 resolves the first package root, not per-module fallthrough",
              "objects": records}
    pin = write_json(ROOT / "COMBINED_PACKAGE.json", record)
    event("COMBINED_PACKAGE_OBJECTS_VERIFIED", objects=250, record=pin,
          native_calls=0, provider_compile=0, provider_replay=0)

def restore_admitted_prefix(bundle):
    """DATA-only exact original restoration; zero repeated prefix gates."""
    reuse = bundle["prefix_reuse"]
    require([r["identity"] for r in reuse["records"]] == PREFIX_RECORD_PINS,
            "EXACT_ORIGINAL_PREFIX_DOCUMENT_SET")
    raw_docs, docs = {}, {}
    for row in reuse["records"]:
        pin = pin_shape(row["identity"], "original prefix record")
        raw = row["body"].encode("utf-8")
        require(len(raw) <= 1048576 and pin["git_blob"] not in raw_docs,
                "PREFIX_RECORD_BOUND_OR_DUPLICATE")
        exact(raw, pin, "original prefix record")
        raw_docs[pin["git_blob"]] = raw
        install(ROOT / "inherited_original" / (pin["git_blob"] + ".txt"), raw, pin)
        if row["body"].lstrip().startswith("{"):
            docs[pin["git_blob"]] = unique_json(raw)
    admission, accounting = docs[PREFIX_ADMISSION], docs[PREFIX_ACCOUNTING]
    require(admission["status"] == "ACCEPTED_OWNED_FRONTIER_STRICT_OFFICIAL_SAME_OBJECT_FULL_AUDIT"
            and admission["task"] == TASK and admission["original_run"] == 52920935511
            and admission["original_head"] == "f410c3da58e9511546c61b863f0c0c4a370094ed"
            and admission["recovery_run"] == 52923111362
            and admission["recovery_index"] == "5973eba4702449b11ac02125afd8a665797596de"
            and len(admission["targets"]) == 2, "ROOT_ADMITTED_PREFIX_SCOPE")
    require(accounting["run_id"] == 52923111362
            and accounting["cumulative_conservative_debit_seconds"] == PRIOR_DEBIT
            and accounting["remaining_same_task_seconds"] == ENTRY_SECONDS
            and accounting["original_task_limit_seconds"] == TOTAL, "ROOT_ACCOUNTING")
    old = docs[admission["original_execution"]]
    require(old["task"] == TASK and old["attempt"] == 2
            and old["status"] == "FAILED_OR_BLOCKED"
            and len(old["stages"]) == 7 and len(old["targets"]) == 3
            and old["bundle_identity"] == ORIGINAL_BUNDLE
            and old["owner_record_identity"]["git_blob"] == admission["owner"]
            and docs[admission["owner"]] == old["owner"]
            and docs[admission["runtime"]]["attempt"] == 2
            and docs[admission["runtime"]]["checker_output"]["identity"] ==
                RUNTIME_POLICY["checker_output_identity"], "ORIGINAL_EXECUTION_OWNER_RUNTIME")
    inherited = []
    for i, (selected, accepted) in enumerate(zip(bundle["targets"][:2], admission["targets"])):
        target = old["targets"][i]
        ack, manifest = docs[accepted["ack"]], docs[accepted["manifest"]]
        require(selected["module"] == accepted["module"] == target["module"] == ack["module"]
                and selected["source"] == accepted["source"] == target["source"] == ack["source"]
                and selected["audit"] == accepted["audit"] == target["audit"] == ack["audit"]
                and selected["full_examples"] == accepted["examples"] == ack["full_examples"]
                and selected["explicit_arguments"] == accepted["arguments"] == ack["explicit_arguments"],
                "PREFIX_EXACT_SOURCE_AUDIT_CONTRACT")
        require(target["status"] == ack["status"] == "ALL_THREE_GATES_PASS_NOT_ADOPTED"
                and ack["task"] == TASK and ack["attempt"] == 2 and ack["order"] == i + 1
                and target["durable_ack"]["identity"]["git_blob"] == accepted["ack"]
                and target["object_capture"] == manifest
                and target["object_after_strict"] == target["object_after_all_gates"] ==
                    ack["object"] == accepted["object"] == manifest["object"]
                and ack["owner_record_identity"] == old["owner_record_identity"]
                and ack["bundle_identity"] == ORIGINAL_BUNDLE
                and ack["fresh_checker_output"] == RUNTIME_POLICY["checker_output_identity"],
                "ORIGINAL_ACK_AND_SAME_OBJECT")
        stages = old["stages"][3 * i:3 * i + 3]
        require(ack["stages"] == stages
                and [s["kind"] for s in stages] == ["01-strict", "02-official-replay", "03-full-audit"]
                and all(s["module"] == selected["module"] and s["status"] == "EXIT_ZERO"
                        and s["returncode"] == 0 and s["all_inputs_unchanged"] is True
                        for s in stages), "SIX_ORIGINAL_PASSED_GATES")
        for stage, joined in zip(stages, accepted["stages"]):
            require(stage["log_identity"] == joined["log"], "ORIGINAL_LOG_PIN")
            exact(raw_docs[stage["log_identity"]["git_blob"]], stage["log_identity"], "original log")
        require("replaying " + selected["module"] in
                [x.strip() for x in raw_docs[stages[1]["log_identity"]["git_blob"]].decode().splitlines()],
                "ORIGINAL_REPLAY_MARKER")
        require(check_axioms(raw_docs[stages[2]["log_identity"]["git_blob"]].decode(), selected)
                == stages[2]["axiom_results"], "ORIGINAL_FULL_AUDIT_LOG")
        require(len(manifest["parts"]) == 1 and manifest["parts"][0]["index"] == 1
                and manifest["parts"][0]["identity"]["git_blob"] == accepted["part"]
                and manifest["compressed"] == accepted["compressed"]
                and manifest["roundtrip_exact"] is True, "ORIGINAL_CARRIER_MANIFEST")
        part = docs[accepted["part"]]
        require(part["encoding"] == "base64-fragment-of-gzip" and part["index"] == 1,
                "ORIGINAL_PART_CODEC")
        compressed = base64.b64decode(part["base64_fragment"], validate=True)
        exact(compressed, accepted["compressed"], "original gzip")
        limit = accepted["object"]["bytes"]
        require(0 < limit <= 1048576, "PREFIX_OBJECT_BOUND")
        decoder = zlib.decompressobj(31)
        raw = decoder.decompress(compressed, limit + 1)
        require(len(raw) == limit and decoder.eof
                and not decoder.unconsumed_tail and not decoder.unused_data,
                "ORIGINAL_GZIP_LENGTH_CRC_SINGLE_STREAM")
        exact(raw, accepted["object"], "original admitted object")
        destination = ROOT / "lib" / rel(selected["module"].replace(".", "/") + ".olean")
        require(not destination.exists() and not destination.is_symlink()
                and str(destination) not in COPIED_PROVIDER_PATHS, "PREFIX_COLLISION")
        COPIED_PROVIDER_PATHS.add(str(destination))
        install(destination, raw, accepted["object"])
        inherited.append({"order": i + 1, "module": selected["module"],
                          "source": selected["source"], "audit": selected["audit"],
                          "object": accepted["object"], "resolved_object": str(destination),
                          "root_admission": PREFIX_ADMISSION, "original_ack": accepted["ack"],
                          "original_manifest": accepted["manifest"],
                          "original_run": 52920935511, "original_attempt": 2,
                          "new_gates": 0, "status": "RESTORED_ORIGINAL_ADMITTED_OBJECT"})
    require(len(inherited) == 2, "EXACT_TWO_PREFIX_RESTORATIONS")
    record = {"task": TASK, "attempt": NATIVE_ATTEMPT, "status": "EXACT_TWO_ORIGINAL_OBJECTS_RESTORED",
              "admission": PREFIX_ADMISSION, "accounting": PREFIX_ACCOUNTING,
              "targets": inherited, "original_stages": old["stages"][:6],
              "original_execution": admission["original_execution"],
              "new_compile": 0, "new_replay": 0, "new_audit": 0}
    pin = write_json(ROOT / "PREFIX_RESTORED.json", record)
    R["inherited_targets"] = inherited
    R["inherited_stages"] = old["stages"][:6]
    R["prefix_restoration"] = {"identity": pin, "path": str(ROOT / "PREFIX_RESTORED.json")}
    event("TWO_ADMITTED_PREFIX_OBJECTS_RESTORED", record=pin, original_gates=6, new_gates=0)

def main():
    global ROOT, START, DEADLINE, HARD_DEADLINE, LOCK
    ap = argparse.ArgumentParser()
    for name in ("bundle", "bundle-sha256", "owner-record", "workdir",
                 "provider-root", "materializer-result", "lean-root", "checker",
                 "runtime-record"):
        ap.add_argument("--" + name, required=True)
    ap.add_argument("--task-start-monotonic", required=True, type=float)
    args = ap.parse_args()
    require(math.isfinite(args.task_start_monotonic)
            and 0 <= PROGRAM_START - args.task_start_monotonic < WORK_SECONDS,
            "INVALID_OR_EXHAUSTED_ORIGINAL_SETUP_CLOCK")
    START = args.task_start_monotonic
    DEADLINE = START + WORK_SECONDS
    HARD_DEADLINE = START + HARD_SECONDS
    signal.signal(signal.SIGALRM, on_alarm)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, left() - 2.0))
    owner_path = strict_regular(Path(args.owner_record))
    require(owner_path.stat().st_size <= 1048576, "OWNER_RECORD_BOUND")
    owner_raw = owner_path.read_bytes()
    owner = unique_json(owner_raw)
    require(owner.get("task") == TASK and owner.get("status") == "ACCEPTED_SAME_TASK_CONTINUATION_OWNER",
            "SAME_TASK_CONTINUATION_OWNER_REQUIRED")
    require(isinstance(owner.get("owner"), str) and owner["owner"].strip()
            and owner["owner"] not in ("PENDING", "UNCLAIMED", "PLACEHOLDER")
            and owner.get("authorization_reference") == OWNER_REFERENCE
            and owner.get("claim_reference") == OWNER_REFERENCE, "EXACT_EXTERNAL_OWNER_LEDGER")
    require(owner.get("task_start_monotonic") == START
            and owner.get("cumulative_budget_seconds") == TOTAL
            and owner.get("attempt") == NATIVE_ATTEMPT and owner.get("native_attempts_before") == 2
            and owner.get("prior_debit_seconds") == PRIOR_DEBIT
            and owner.get("entry_cap_seconds") == ENTRY_SECONDS
            and owner.get("recovery_reserve_seconds") == RECOVERY_RESERVE
            and PRIOR_DEBIT + ENTRY_SECONDS + RECOVERY_RESERVE == TOTAL,
            "SAME_TASK_600_CONTINUATION_CLOCK")
    require(owner.get("serotine_session") is None
            and owner.get("separate_from_closed_five_target_scope") is True,
            "NO_BORROWED_SESSION_OR_OLD_SCOPE")
    pin_shape(owner["runtime_record_identity"], "owner runtime record")
    pin_shape(owner["materializer_result_identity"], "owner materializer result")
    input_path = strict_regular(Path(args.bundle))
    require(input_path.stat().st_size <= 4194304, "INPUT_BUNDLE_SIZE_BOUND")
    raw = input_path.read_bytes()
    require(re.fullmatch(r"[0-9a-f]{64}", args.bundle_sha256) is not None
            and hashlib.sha256(raw).hexdigest() == args.bundle_sha256, "INPUT_BUNDLE_SHA256")
    bundle = unique_json(raw)
    driver_path = strict_regular(Path(__file__))
    driver = driver_path.read_bytes()
    exact(driver, pin_shape(bundle["driver_identity"], "driver"), "driver")
    work = Path(args.workdir).absolute()
    require(not work.exists() and not work.is_symlink(), "FRESH_DRIVER_DIRECTORY_REQUIRED")
    work.mkdir(parents=True, exist_ok=False)
    ROOT = work.resolve(strict=True)
    LOCK = (ROOT / "TASK_ENTERED_ONCE.lock").open("x")
    fcntl.flock(LOCK, fcntl.LOCK_EX | fcntl.LOCK_NB)
    R.update({"started_utc": utc(), "task_start_monotonic": START,
              "program_start_monotonic": PROGRAM_START,
              "setup_before_driver_seconds": PROGRAM_START - START,
              "cumulative_budget_seconds": TOTAL, "work_cutoff_seconds": WORK_SECONDS,
              "outer_hard_exit_seconds": HARD_SECONDS,
              "owner": owner, "owner_record_identity": ident(owner_raw),
              "bundle_identity": ident(raw), "driver_identity": ident(driver),
              "directory_lock_scope": "LOCAL_DUPLICATE_ENTRY_GUARD_NOT_EXTERNAL_AUTHENTICATION"})
    save()
    for name, body in (("INPUT_BUNDLE.json", raw), ("OWNER_RECORD.json", owner_raw),
                       ("execute_serial.py", driver)):
        install(ROOT / name, body, ident(body))
    for original, pin in ((input_path, ident(raw)), (owner_path, ident(owner_raw)),
                          (driver_path, ident(driver))):
        TRACKED[str(original.resolve(strict=True))] = pin
    files = static_check(bundle)
    for name, item in files.items():
        install(ROOT / rel(name), item["body"].encode(), item["identity"])
    install(ROOT / "STANDARD_MANIFEST.json", bundle["stdlib_manifest_body"].encode(),
            bundle["stdlib_manifest_identity"])
    lean_root, checker = verify_runtime(bundle, args, owner)
    provider_root = verify_materialized_providers(bundle, args, owner)
    stage_combined_object_root(bundle, provider_root)
    restore_admitted_prefix(bundle)
    stdlib(bundle, lean_root, "preflight")
    preflight = {"status": "ALL_EXACT", "task": TASK, "source_nodes": 265,
                 "project_edges": 428, "external_edges": 8,
                 "provider_modules": 250, "provider_files": 500,
                 "combined_provider_object_copies": 250,
                 "selected_targets": 15, "new_proof_gates": 39,
                 "inherited_targets": 2, "inherited_gates": 6,
                 "inherited_object_copies": 2, "combined_import_objects": 252,
                 "full_examples": 80, "explicit_arguments": 394, "axiom_queries": 80,
                 "runtime_files": 4, "fresh_checker_outputs": 1, "standard_files": 1471,
                 "tracked": tracked("preflight"), "proof_commands": 0,
                 "elapsed_seconds": time.monotonic() - START}
    write_json(ROOT / "PREFLIGHT.json", preflight)
    R["status"] = "EXECUTING"
    save()
    env = {"PATH": str(lean_root / "bin") + ":/usr/bin:/bin",
           "LEAN_PATH": str(ROOT / "lib") + ":" + str(lean_root / "lib/lean"),
           "LEAN_SYSROOT": str(lean_root), "OMP_NUM_THREADS": "1",
           "OPENBLAS_NUM_THREADS": "1", "LC_ALL": "C.UTF-8"}
    lean = str(lean_root / "bin/lean")
    for target in bundle["targets"][2:]:
        module = target["module"]
        obj = ROOT / "lib" / rel(module.replace(".", "/") + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        require(not obj.exists() and not obj.is_symlink(), "TARGET_OBJECT_ALREADY_PRESENT")
        tr = {"order": target["order"], "module": module, "source": target["source"],
              "audit": target["audit"], "entry_classification": target["entry_classification"],
              "status": "STRICT_PENDING", "entered": True,
              "prior_native_disposition": ("ATTEMPT2_MEASURED_STRICT_FAILURE_REPAIRED_SOURCE"
                    if target["order"] == 3 else "ATTEMPT2_UNENTERED")}
        R["targets"].append(tr)
        save()
        run_stage("01-strict", module,
                  [lean] + FLAGS + ["-o", str(obj), module.replace(".", "/") + ".lean"], env)
        strict_regular(obj)
        tr["object_after_strict"] = file_id(obj)
        TRACKED[str(obj)] = tr["object_after_strict"]
        tr["status"] = "OFFICIAL_REPLAY_PENDING"
        save()
        replay, text = run_stage("02-official-replay", module,
                                [str(checker), "--verbose", module], env)
        require("replaying " + module in [line.strip() for line in text.splitlines()],
                "OFFICIAL_REPLAY_TARGET_MARKER_MISSING")
        replay["target_replayed"] = True
        tr["status"] = "FULL_AUDIT_PENDING"
        save()
        audit, text = run_stage("03-full-audit", module,
                               [lean] + FLAGS + [str(ROOT / target["audit_path"])], env)
        audit["axiom_results"] = check_axioms(text, target)
        tr["object_after_all_gates"] = file_id(obj, tr["object_after_strict"])
        tr["status"] = "ALL_THREE_GATES_PASS_NOT_ADOPTED"
        ack = {"schema": "P196_ORIGINAL7_TARGET_ACK_V1", "task": TASK, "attempt": NATIVE_ATTEMPT,
               "order": target["order"], "module": module,
               "entry_classification": target["entry_classification"],
               "source": target["source"], "audit": target["audit"],
               "full_examples": target["full_examples"],
               "explicit_arguments": target["explicit_arguments"],
               "object": tr["object_after_all_gates"], "object_path": str(obj),
               "stages": R["stages"][-3:], "status": tr["status"], "adopted": False,
               "elapsed_from_original_setup_seconds": time.monotonic() - START,
               "prior_debit_seconds": PRIOR_DEBIT,
               "remaining_original_600_seconds": max(0.0, TOTAL - PRIOR_DEBIT - (time.monotonic() - START)),
               "owner_record_identity": ident(owner_raw), "bundle_identity": ident(raw),
               "fresh_checker_output": R["runtime"]["checker_output"]["identity"]}
        ack_path = ROOT / "target_acks" / ("module%02d.json" % target["order"])
        tr["durable_ack"] = {"path": str(ack_path), "identity": write_json(ack_path, ack)}
        save()
        tr["object_capture"] = capture(obj, module)
        save()
    stdlib(bundle, lean_root, "final")
    R["final_tracked"] = tracked("final")
    budget(1.0)
    expected = [(target["module"], kind) for target in bundle["targets"][2:]
                for kind in ("01-strict", "02-official-replay", "03-full-audit")]
    require([(stage["module"], stage["kind"]) for stage in R["stages"]] == expected
            and len(R["targets"]) == 13 and len(R["inherited_targets"]) == 2
            and len(R["inherited_stages"]) == 6
            and all(target["status"] == "ALL_THREE_GATES_PASS_NOT_ADOPTED"
                    for target in R["targets"]), "EXACT_39_NEW_PLUS_6_INHERITED_GATE_SEQUENCE")
    R["status"] = "ALL_39_NEW_PLUS_6_INHERITED_GATES_PASS_NOT_ADOPTED"
    R["finished_utc"] = utc()
    save()

def terminal_hard_alarm(_signum, _frame):
    # The enclosing owner subreaper is responsible for every descendant session.
    # This driver also kills the presently tracked native session before exit.
    if CURRENT is not None and CURRENT.poll() is None:
        try:
            os.killpg(CURRENT.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    os._exit(124)

def preserve_failure_products():
    products = []
    for directory in (ROOT / "lib", ROOT / "sources", ROOT / "audits"):
        if not directory.exists():
            continue
        for path in sorted(directory.rglob("*")):
            if time.monotonic() >= HARD_DEADLINE - 1.0:
                R["product_inventory_truncated_by_hard_deadline"] = True
                return products
            if (path.is_file() and path.suffix in (".olean", ".ilean")
                    and str(path) not in COPIED_PROVIDER_PATHS):
                item = {"path": str(path), "bytes": path.stat().st_size,
                        "classification": "RAW_PARTIAL_OR_PASSED_PRODUCT_NOT_AN_ADMISSION"}
                try:
                    if left() > 1.0:
                        item["identity"] = file_id(strict_regular(path))
                    else:
                        item["identity_status"] = "WORK_BUDGET_EXPIRED_ORIGINAL_BYTES_RETAINED"
                except StopRun:
                    item["identity_status"] = "HASH_INTERRUPTED_ORIGINAL_BYTES_RETAINED"
                products.append(item)
    return products

try:
    main()
except BaseException as exc:
    signal.signal(signal.SIGALRM, terminal_hard_alarm)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, HARD_DEADLINE - time.monotonic()))
    kill_current()
    R["status"] = "FAILED_OR_BLOCKED"
    R["failure"] = {"type": type(exc).__name__, "message": str(exc), "utc": utc(),
                    "elapsed_seconds": time.monotonic() - START}
    if ROOT is not None:
        try:
            R["preserved_products_including_partial"] = preserve_failure_products()
        except Exception as capture_error:
            R["partial_inventory_error"] = {"type": type(capture_error).__name__,
                                             "message": str(capture_error)}
            R["raw_product_paths_remain_in_driver_tree"] = True
        R["unentered_targets"] = "All selected targets absent from the explicit targets list"
        save()
    print(json.dumps({"task": TASK, "status": R["status"], "failure": R["failure"],
                      "adopted": False}), flush=True)
    sys.exit(1)
else:
    signal.signal(signal.SIGALRM, terminal_hard_alarm)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, HARD_DEADLINE - time.monotonic()))
    print(json.dumps({"task": TASK, "status": R["status"],
                      "elapsed_seconds": time.monotonic() - START,
                      "targets": len(R["targets"]), "adopted": False}), flush=True)
