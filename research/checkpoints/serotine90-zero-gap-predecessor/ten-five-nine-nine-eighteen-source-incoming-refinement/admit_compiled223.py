#!/usr/bin/env python3
"""Authenticate original235 and preserve eleven compiled sets; all eighteen FIRSTs remain mandatory."""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
sys.dont_write_bytecode = True

SPEC = json.loads(r'''{
  "schema": "p196-original235-eleven-compiled-admission-spec-v1",
  "status": "BOUND_ORIGINAL235_ELEVEN_COMPILED_ONLY_CURRENT_EIGHTEEN_BASE_NULL",
  "packet": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement",
  "runtime": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement",
  "project": "serotine90_ten_five_nine_nine_eighteen_source_incoming_refinement",
  "workflow": ".github/workflows/research-serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement.yml",
  "original223": {
    "status": "BOUND_ORIGINAL223_FAILED_THREE_COMPILED_ONLY",
    "source_commit": "9925838a716b3d5154344f5681b5e842a964b348",
    "source_tree": "00250b9d1004d45620edf3bb8d0afba952052078",
    "base_commit": "d3b9d003f71f2f03e7304500c70fb48d23a25932",
    "run_id": 51917189506,
    "job_id": 160515730305,
    "run_attempt": 1,
    "artifact": {
      "id": 17901211101,
      "name": "serotine90-ten-five-nine-nine-combined-incoming-refinement-evidence-51917189506-1",
      "bytes": 1681770143,
      "sha256": "071f4246dfebf0222e761b359151d7c354f2b60ab1ae1f64e6c7e64364658112"
    },
    "binding_pin": {
      "bytes": 9655280,
      "computed_git_blob": "2a3dd8c855f69eee602b10c4c5d3f1a78cd72713",
      "sha256": "9e97cad7fa2e10c6191bb58e46ecd4639bbe921be0aa7a5715b2e04eb8b396dc"
    },
    "expected_bound_payloads": 20983,
    "expected_missing": [
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.trace",
      "serotine90-ten-five-nine-nine-combined-incoming-refinement-acceptance.json",
      "serotine90-ten-five-nine-nine-combined-incoming-refinement-compiled-prefix-after.json",
      "serotine90-ten-five-nine-nine-combined-incoming-refinement-full-imported-audits.json"
    ],
    "expected_custody_errors": [],
    "raw_receipt_pins": {
      "artifact-bindings.json": {
        "bytes": 9655280,
        "computed_git_blob": "2a3dd8c855f69eee602b10c4c5d3f1a78cd72713",
        "sha256": "9e97cad7fa2e10c6191bb58e46ecd4639bbe921be0aa7a5715b2e04eb8b396dc"
      },
      "lean/.lake/kernel-replay-ok.json": {
        "bytes": 7514,
        "computed_git_blob": "32788c91bf6b1744dcfbd3671b64cac0702b2ddc",
        "sha256": "1e840d022c12606d2ba7515f13d3f4f4abe9a69bca5002c7c2928525933f88ca"
      },
      "serotine90-ten-five-nine-nine-combined-incoming-refinement-compiled-prefix-intake.json": {
        "bytes": 11496436,
        "computed_git_blob": "4983ff93ae89bcfc4a7604e1b5b2802b619e6468",
        "sha256": "928bd48861f1b1b06c585af06323e4c4897096de6cfa97081e18887b98d35047"
      },
      "serotine90-ten-five-nine-nine-combined-incoming-refinement-compiled-prefix-preparation.json": {
        "bytes": 11334914,
        "computed_git_blob": "0ed66563b149629228ca9361693baac5b002301b",
        "sha256": "83f1ee2342ca3d1b6bba6c4f6601021b5d74d27bea7b1c67110e4bef84e905c8"
      },
      "serotine90-ten-five-nine-nine-combined-incoming-refinement-intake.json": {
        "bytes": 18799020,
        "computed_git_blob": "2c4f502a1da4c062b9632cc745f86b20eda3e80d",
        "sha256": "e503ec9c61a1982329c6d9e7e6ae5f2fa2119a0ae8f97e0ddf15749de06ac9e2"
      },
      "serotine90-ten-five-nine-nine-combined-incoming-refinement-verification.json": {
        "bytes": 831884,
        "computed_git_blob": "ed218cf939dc601c3ec840ef2ee68fa2f8555072",
        "sha256": "7037567024a68efa2a5c6f1d5acbda23aa84877b2dbec84dc783055f2d5dbfc8"
      }
    },
    "diagnostic_report": "serotine90-ten-five-nine-nine-combined-incoming-refinement-verification.json",
    "original218_view": "original/compiled215-carrier/",
    "original215_view": "original/compiled215-carrier/original/compiled211-carrier/",
    "original211_view": "original/compiled215-carrier/original/compiled211-carrier/original/carrier211/",
    "original208_view": "original/compiled215-carrier/original/compiled211-carrier/original/carrier211/original/continuation202/",
    "native_acceptance": false,
    "native_outcomes_required": false
  },
  "original218": {
    "source_commit": "5f1175fbb7bab78a6f8c0b3e811119cfe7e98340",
    "base_commit": "9fff0e6d37ab84b32be41250bfd895c51da44ba5",
    "run_id": 51910873293,
    "job_id": 160495629929,
    "run_attempt": 1,
    "artifact": {
      "id": 17898011368,
      "name": "serotine90-actual-four-incoming-prefix-exclusions-evidence-51910873293-1",
      "bytes": 1646821518,
      "sha256": "dcb0095ef0de6fbf25bab47a119e6b316e5289a05bee542ebc1c59759e795ca2"
    },
    "binding_pin": {
      "bytes": 8952130,
      "computed_git_blob": "444c700c68c6519877ff75a4683461c13c607101",
      "sha256": "d69720a3e48208328b56c40ee0a7ee651237e8a5f03379f42f824e74712e0b70"
    },
    "expected_bound_payloads": 20482,
    "expected_missing": [
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualOuterTenNecessaryPrefixes.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualOuterTenNecessaryPrefixes.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroEighteenFourIncoming.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroEighteenFourIncoming.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroEighteenFourIncoming.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroEighteenFourIncoming.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.c.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualOuterTenNecessaryPrefixes.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualOuterTenNecessaryPrefixes.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualOuterTenNecessaryPrefixes.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualOuterTenNecessaryPrefixes.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualOuterTenNecessaryPrefixes.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroEighteenFourIncoming.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroEighteenFourIncoming.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroEighteenFourIncoming.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroEighteenFourIncoming.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroEighteenFourIncoming.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroEighteenFourIncoming.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroEighteenFourIncoming.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroEighteenFourIncoming.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroEighteenFourIncoming.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroEighteenFourIncoming.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.trace",
      "serotine90-actual-four-incoming-prefix-exclusions-acceptance.json",
      "serotine90-actual-four-incoming-prefix-exclusions-compiled-prefix-after.json",
      "serotine90-actual-four-incoming-prefix-exclusions-compiled-prefix-intake.json",
      "serotine90-actual-four-incoming-prefix-exclusions-full-imported-audits.json",
      "serotine90-actual-four-incoming-prefix-exclusions-verification.json",
      "serotine90-actual-four-incoming-prefix-exclusions-verification.log"
    ],
    "expected_custody_errors": [],
    "original215_view": "original/compiled211-carrier/",
    "original211_view": "original/compiled211-carrier/original/carrier211/",
    "original208_view": "original/compiled211-carrier/original/carrier211/original/continuation202/",
    "native_outcomes_required": false,
    "raw_receipt_pins": {
      "artifact-bindings.json": {
        "bytes": 8952130,
        "computed_git_blob": "444c700c68c6519877ff75a4683461c13c607101",
        "sha256": "d69720a3e48208328b56c40ee0a7ee651237e8a5f03379f42f824e74712e0b70"
      },
      "lean/.lake/kernel-replay-ok.json": {
        "bytes": 7514,
        "computed_git_blob": "32788c91bf6b1744dcfbd3671b64cac0702b2ddc",
        "sha256": "1e840d022c12606d2ba7515f13d3f4f4abe9a69bca5002c7c2928525933f88ca"
      },
      "serotine90-actual-four-incoming-prefix-exclusions-compiled-prefix-preparation.json": {
        "bytes": 11334157,
        "computed_git_blob": "eff46196780661ff98b53d1a3d9e16f7eaaf661e",
        "sha256": "7628fe7fc7014ece77ac229507b9793252a9c088f8e877072164a59bf5c42116"
      },
      "serotine90-actual-four-incoming-prefix-exclusions-intake.json": {
        "bytes": 18800414,
        "computed_git_blob": "4b9bac92e81741fc94b3cfc956e6095c898d982e",
        "sha256": "5f83b2d5c47cf4c0338d70369f67ef3c04fe827d84dd57eea63095da796bff13"
      }
    },
    "directory_name": "serotine90-ten-five-nine-nine-combined-incoming-refinement-compiled215-carrier-donor",
    "status": "BOUND_ORIGINAL218_FAILED_TRANSPORT_ONLY"
  },
  "original215": {
    "status": "BOUND_ORIGINAL215_FAILED_TWO_COMPILED_ONLY",
    "source_commit": "aed25f1cd1591b672d8a5a9f11f0df3a4e99aab5",
    "source_tree": "8173cb688c6e79af3560a05daf94e4979e85fe92",
    "base_commit": "9a366e209fa6c08ee27b9b180337ebf222f05961",
    "run_id": 51906645026,
    "job_id": 160482146385,
    "run_attempt": 1,
    "artifact": {
      "id": 17896725404,
      "name": "serotine90-ten-five-nine-nine-six-source-incoming-refinement-evidence-51906645026-1",
      "bytes": 1613919611,
      "sha256": "abbadd766b9d660985eb1e9734b4a7a469b55ed4837cc361184a6a7e278920a9"
    },
    "binding_pin": {
      "bytes": 8259148,
      "computed_git_blob": "d32dd3f3b0d787d58176a327456982be24178507",
      "sha256": "5bff584a02d73323b366ad01d205d7b954aea7f81ff777e0121e80b96f529992"
    },
    "expected_bound_payloads": 19954,
    "expected_missing": [
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.trace",
      "serotine90-ten-five-nine-nine-six-source-incoming-refinement-acceptance.json",
      "serotine90-ten-five-nine-nine-six-source-incoming-refinement-full-imported-audits.json"
    ],
    "expected_custody_errors": [],
    "original211_view": "original/carrier211/",
    "original208_view": "original/carrier211/original/continuation202/",
    "raw_receipt_pins": {
      "artifact-bindings.json": {
        "bytes": 8259148,
        "computed_git_blob": "d32dd3f3b0d787d58176a327456982be24178507",
        "sha256": "5bff584a02d73323b366ad01d205d7b954aea7f81ff777e0121e80b96f529992"
      },
      "lean/.lake/kernel-replay-ok.json": {
        "bytes": 7514,
        "computed_git_blob": "32788c91bf6b1744dcfbd3671b64cac0702b2ddc",
        "sha256": "1e840d022c12606d2ba7515f13d3f4f4abe9a69bca5002c7c2928525933f88ca"
      },
      "serotine90-ten-five-nine-nine-six-source-incoming-refinement-intake.json": {
        "bytes": 18787205,
        "computed_git_blob": "e800931316c9e27de6173c193b635aa2f3329dff",
        "sha256": "087bcc17609cc88cc8138d123fc70a7c1533ee8ad8496a291f008ce72741f354"
      },
      "serotine90-ten-five-nine-nine-six-source-incoming-refinement-verification.json": {
        "bytes": 832939,
        "computed_git_blob": "9e086d1ec27588389c15c233db77e3dfa7980b84",
        "sha256": "ff6cdeedd8da1482e5474fcf818976a84263bc80348a8077fb37d9a456f95dca"
      }
    },
    "diagnostic_report": "serotine90-ten-five-nine-nine-six-source-incoming-refinement-verification.json",
    "provider_locator_git_blob": "418113a798217d7e33ce43865404b80aee5a90b8"
  },
  "original211": {
    "status": "BOUND_ORIGINAL211_FAILED_TRANSPORT_CARRIER_ONLY",
    "source_commit": "65eaba2e39b3b30f590d1f5d0dcf8eadc802b5ae",
    "base_commit": "8fa565ca7d64d1a69a51e7928ae36b5e6520344d",
    "run_id": 51901881711,
    "job_id": 160467011697,
    "run_attempt": 1,
    "artifact": {
      "id": 17894378096,
      "name": "serotine90-actual-four-incoming-prefix-exclusions-evidence-51901881711-1",
      "bytes": 1583817843,
      "sha256": "3e13712e1367a282b017ccd0b441455c940632769b91beecad98e4e459dfcd88"
    },
    "binding_pin": {
      "bytes": 7756877,
      "computed_git_blob": "5d87239a9219f7bf0935b2024d6d129c2236aed2",
      "sha256": "abcfeed32efbb6e316757b2fe986c3f3b051a01da24ba07b5ddae38e27609ee5"
    },
    "expected_bound_payloads": 19474,
    "expected_missing": [
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.c.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.trace",
      "serotine90-actual-four-incoming-prefix-exclusions-acceptance.json",
      "serotine90-actual-four-incoming-prefix-exclusions-full-imported-audits.json"
    ],
    "expected_custody_errors": [],
    "original208_view": "original/continuation202/",
    "native_outcomes_required": false,
    "excluded_native_modules": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenZeroIncomingReturn",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroEighteenFourIncoming",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualOuterTenNecessaryPrefixes",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroNineIncomingReturn",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroNineIncomingReturn",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenNineNineIncomingReturn",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenNineNineIncomingReturn"
    ],
    "raw_receipt_pins": {
      "artifact-bindings.json": {
        "bytes": 7756877,
        "computed_git_blob": "5d87239a9219f7bf0935b2024d6d129c2236aed2",
        "sha256": "abcfeed32efbb6e316757b2fe986c3f3b051a01da24ba07b5ddae38e27609ee5"
      },
      "lean/.lake/kernel-replay-ok.json": {
        "bytes": 7514,
        "computed_git_blob": "32788c91bf6b1744dcfbd3671b64cac0702b2ddc",
        "sha256": "1e840d022c12606d2ba7515f13d3f4f4abe9a69bca5002c7c2928525933f88ca"
      },
      "serotine90-actual-four-incoming-prefix-exclusions-intake.json": {
        "bytes": 18790431,
        "computed_git_blob": "7c620d1c87eeabb694cd4bb325cc49fdfa057011",
        "sha256": "7f33ac18efcb340f31d64a9ccae393fb790a38cf805812803832974746d07496"
      },
      "serotine90-actual-four-incoming-prefix-exclusions-verification.json": {
        "bytes": 834998,
        "computed_git_blob": "5a88cc18637ab1ad653c16b05588226b24a42fb1",
        "sha256": "79b1e4912344660b090171ed5264c7ab96e45fb3c866c1f83385ef25b130abb5"
      }
    },
    "diagnostic_report": "serotine90-actual-four-incoming-prefix-exclusions-verification.json",
    "saved_original_log": {
      "git_blob": "a1134e01af685799e8897b775c4761ebd01fe1af",
      "bytes": 1425706,
      "acquisition_by": "root",
      "new_original_log_acquisitions": 0
    },
    "authority_scope": "Transport only. No outer211 fresh product, key, ledger, proof, replay or audit is admitted. Complete nested208 is independently authenticated by unchanged reader and validator.",
    "metadata_provenance": "Root terminal metadata plus exact saved original211 log stdout. No provider/archive acquisition by this author."
  },
  "original208": {
    "status": "BOUND_ORIGINAL208_SUCCESS_RAW_RUNTIME_VALIDATION_REQUIRED",
    "source_commit": "5b99425ec1064006ba4aa759ca8544fc74bec0e5",
    "base_commit": "c01b53f781e51e0a4bbe6446c59b8735d429688c",
    "run_id": 51898600920,
    "job_id": 160456502120,
    "run_attempt": 1,
    "artifact": {
      "id": 17892881541,
      "name": "serotine90-actual-incoming-prefix-exclusions-original202-continuation-evidence-51898600920-1",
      "bytes": 1553711256,
      "sha256": "b41f709beec04edf4f154ed220d91385510579f0fb98dca5408199d866fd0eeb"
    },
    "expected_bound_payloads": 18964,
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions",
    "runtime": "serotine90-actual-incoming-prefix-exclusions-original202-continuation",
    "manifest": "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-inputs.json",
    "intake": "serotine90-actual-incoming-prefix-exclusions-original202-continuation-intake.json",
    "imported": "serotine90-actual-incoming-prefix-exclusions-original202-continuation-full-imported-audits.json",
    "acceptance": "serotine90-actual-incoming-prefix-exclusions-original202-continuation-acceptance.json",
    "raw_receipt_pins": {
      "artifact-bindings.json": {
        "bytes": 7168630,
        "computed_git_blob": "61ba55c7a0bc912592eb99de5495b1ab5cc85f3b",
        "sha256": "8292cd8e3b30d72ef951f687657f58b8fa96053082273525a7d53265a454deb9"
      },
      "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-inputs.json": {
        "bytes": 43406,
        "sha256": "0ed577c039d279c4d140fe68a14522a85d384f75a213c4242d0154740c737162",
        "computed_git_blob": "807cb3c59dab8026d03482f2272ce501a8423c4c"
      },
      "serotine90-actual-incoming-prefix-exclusions-original202-continuation-intake.json": {
        "bytes": 344663,
        "computed_git_blob": "ac00d3d8c29e235a1d428cda85a8741c3c88fe7a",
        "sha256": "8de6e50881e04fcd5049664337952bf12b6ce2de8c03abcf1b1c8e29a050cd7b"
      },
      "serotine90-actual-incoming-prefix-exclusions-original202-continuation-full-imported-audits.json": {
        "bytes": 255867,
        "computed_git_blob": "4458a7c576cd1674282f0189da658355bb41d5f1",
        "sha256": "3d6cb0acc9d03127525135d6327cbca091d86c5f9ede5158170b50d290b282e0"
      },
      "serotine90-actual-incoming-prefix-exclusions-original202-continuation-acceptance.json": {
        "bytes": 398029,
        "computed_git_blob": "8af71f05851d4685b7101e75c6ce5d25a194bbe4",
        "sha256": "d8b853360cd48d8b69242ec64da04899563b0fe767fe622661feec0564ed6d90"
      }
    },
    "original_first_replay_keys": {
      "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes": "a145de632575859ec563b1888845a0c3eb3081b83055f6ff2b9a117c40b5728b",
      "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenFourteenNineEighteenNumeric": "5b7b1f0bf72efa920ae0680ef72e48dc697201896a00ac27c266ecc3abf4c0a5",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth": "4ad0bee266f23c76b0efa2cae5eecdb54a133b4236835996eec7db687b69aa69",
      "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth": "41d57ce8255c39261f99f34ba46385c01299957dfe1880ed6883e6063a1ae020",
      "P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingComposition": "de1ff56bb9cfc0910772f1a56be4f6e5831c04008de026eab20516156e003799",
      "P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingNumeric": "43c716a20b5df89530a910a5d41b1024bfa28b7f0141018c399b19e771a4326c",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineEighteenTwoIncoming": "d0fbe6cb30465da7e6e07dabb3900307a49d2906dbde8a54c98f25d2b57a9d19"
    },
    "original202_source_commit": "0f076d732ed86cbfed47ad161256fac0dbdc4fbe",
    "original202_run_id": 51890937196,
    "original202_artifact_id": 17889833128,
    "original202_view": "original/original205/original/original202/",
    "ledger_pin": {
      "bytes": 7514,
      "computed_git_blob": "32788c91bf6b1744dcfbd3671b64cac0702b2ddc",
      "sha256": "1e840d022c12606d2ba7515f13d3f4f4abe9a69bca5002c7c2928525933f88ca"
    },
    "compiled_source_modules": 7,
    "original_first_official_replays": 7,
    "source_axiom_endpoints": 20,
    "original_imported_examples": 5,
    "continuation_imported_examples": 15,
    "complete_imported_examples": 20,
    "explicit_arguments": 188,
    "current_continuation_source_compilations": 0,
    "current_continuation_official_replays": 0,
    "protected_products": 315,
    "fixed_source_files": {
      "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continue_original202.py": "a98c4482e1e198ae16debbeccdb4aefd1d226fc7",
      "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continue_imported_audits.py": "0f22befed682b47c3c3d02d3bf097646db5ab331",
      "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-workflow.yml": "65da3c4c10d4d46503d64a36a8910d5aa7ca6afb",
      "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-audits/Audit2.lean.txt": "06c14a43c24dc0eadcfb570f81f43b7620c46ad8"
    },
    "recovery_carrier205_source_commit": "9d908cba568326b4c3e2d90ac2be5fc074889db4",
    "recovery_carrier205_artifact_id": 17891790786
  },
  "historical_core": {
    "path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/restore_inputs.py",
    "git_blob": "36a9156cbab80556a08c5dc31c94b6dd4092ffb1",
    "target_path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/target_constants.py",
    "target_git_blob": "cf3c333dc0d8ab38b03f2c436500a275325beef2",
    "bound_manifest_git_blob": "93942db47c59f577b45249eb763faefddbd8fb4e",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement",
    "runtime": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement",
    "project": "serotine90_ten_five_nine_nine_eighteen_source_incoming_refinement"
  },
  "historical215_admission": {
    "path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-combined-incoming-refinement/admit_compiled215.py",
    "git_blob": "d6fefab25aa893aeb2caf22cfcec292993acbf04",
    "runner_path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-combined-incoming-refinement/resume_compiled215.py",
    "runner_git_blob": "f4ddd4ef9712684e01a23c30e70744560942a47e",
    "reviewed_index": "ef6aab5f2c41cc56823cac7c2d1e8c6644ea7716"
  },
  "reader_authority": {
    "path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-six-source-incoming-refinement/restore_inputs.py",
    "git_blob": "e36cd329194fd37247323802c77e99751f751b97",
    "target_path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-six-source-incoming-refinement/target_constants.py",
    "target_git_blob": "87005d099b76527cd6761045a9ef3cfc1ed6790e",
    "source_only_author_index": "1972784ecfd848f92e7bee103b5197d7d700c2ec",
    "native_success_required": false
  },
  "current_core": {
    "git_blob": "c45f102b76910c1f090bbfe1fc8bbd1bc7026ddf",
    "target_git_blob": "3fb33afcb1284ce86336a11ee69f8db337ae6213",
    "registry_git_blob": "f3084b243543120b45b4df92bf8bffa17a2ccbee"
  },
  "original_fixed_files": {
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/restore_inputs.py": "36a9156cbab80556a08c5dc31c94b6dd4092ffb1",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/target_constants.py": "cf3c333dc0d8ab38b03f2c436500a275325beef2",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/candidate-inputs.json": "93942db47c59f577b45249eb763faefddbd8fb4e",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/admit_compiled223.py": "331b28065a27ec5f4ead19e80eaafc1320cd0abc",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/resume_compiled223.py": "1633cf26667a0f4be1a0bc347eeeb7353bb7900c",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/check.py": "31809c3e2369869860f277e409266a2e1814cd9e",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/collect_evidence.py": "8e7b8a34cf018f62a7977dc4a04cca4aa4202dca",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/compiled223-admission-spec.json": "b1a0edaa9d63d150a2320429520fe6a6e2b06222",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/registry.json": "f3084b243543120b45b4df92bf8bffa17a2ccbee",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/preflight.py": "43036a31c598ce81105a15a1ae7e958536de011b",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/run_imported_audits.py": "3a44c12eb0730a77924d4185f4f0f7ad5a699311",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/workflow.yml": "e61363daa61a210e6c235ce7d9543b03b565fbf0",
    ".github/workflows/research-serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement.yml": "e61363daa61a210e6c235ce7d9543b03b565fbf0",
    "lean/registry.d/serotine90_ten_five_nine_nine_eighteen_source_incoming_refinement.json": "f3084b243543120b45b4df92bf8bffa17a2ccbee",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.lean": "664565342f2e866ed8baae5ecfdd45bd2e8277a3",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTenFiveNineNineIncomingCases.lean.txt": "664565342f2e866ed8baae5ecfdd45bd2e8277a3",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.lean": "a721abf6a487bf1b5b31e2ccbb5b186e5252f22d",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapActualTenFiveNineNineIncomingCases.lean.txt": "a721abf6a487bf1b5b31e2ccbb5b186e5252f22d",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.lean": "3d66c0a81043ccf8b7ace5e75cc9f54ab3d4a463",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTwoElevenFourIncomingFourth.lean.txt": "3d66c0a81043ccf8b7ace5e75cc9f54ab3d4a463",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.lean": "51674ac49fd926b3cdd62649a6c601e46b3fb310",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapActualTwoElevenFourIncomingFourth.lean.txt": "51674ac49fd926b3cdd62649a6c601e46b3fb310",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.lean": "53629bf6c72724c50148567a94ea3bcc69752fb7",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTenFiveNineNineFourIncomingRefinement.lean.txt": "53629bf6c72724c50148567a94ea3bcc69752fb7",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.lean": "93571cdfdd2c058bfae6f67f18a2ed3760f8d21f",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapActualTenFiveNineNineFourIncomingRefinement.lean.txt": "93571cdfdd2c058bfae6f67f18a2ed3760f8d21f",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean": "5207a3b59edc247497c92b80195729de356335ed",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTwoElevenIncomingClock.lean.txt": "5207a3b59edc247497c92b80195729de356335ed",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean": "592998463bf78db2cf24dadb191c16ffbb95f2d3",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTenFiveNineNineFourIncomingReturn.lean.txt": "592998463bf78db2cf24dadb191c16ffbb95f2d3",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.lean": "aa9491c08507011e66ab3bc598e81cdfc8b4dfde",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapActualTenFiveNineNineFourIncomingReturn.lean.txt": "aa9491c08507011e66ab3bc598e81cdfc8b4dfde",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.lean": "953e2a9c29e662ca596912aa62629669be44cda3",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTenFourEighteenNineIncomingProfile.lean.txt": "953e2a9c29e662ca596912aa62629669be44cda3",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.lean": "d227c29e8c35dca0dee762da684d0b71e40367e7",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTenFourEighteenNineFourIncomingReturn.lean.txt": "d227c29e8c35dca0dee762da684d0b71e40367e7",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.lean": "9def1a1d05539485c0b9be0ab77c56e2e12e5493",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapActualTenFourEighteenNineFourIncomingReturn.lean.txt": "9def1a1d05539485c0b9be0ab77c56e2e12e5493",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.lean": "50864499c100ec0ca70d3ef40dcf54af139a8561",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTenThirteenIncomingProfiles.lean.txt": "50864499c100ec0ca70d3ef40dcf54af139a8561",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.lean": "4975cb965943f3c305bd7b04fd1bb3029e382500",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTenFourEighteenNineFifthColumnReturn.lean.txt": "4975cb965943f3c305bd7b04fd1bb3029e382500",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.lean": "0703376415dc82db585cc9b5b186ca1dfcf58f00",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapActualTenFourEighteenNineFifthColumnReturn.lean.txt": "0703376415dc82db585cc9b5b186ca1dfcf58f00",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.lean": "32885609cf557582f50fb1f4a6770f9d04a38284",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTenFourEighteenNineSixthColumnReturn.lean.txt": "32885609cf557582f50fb1f4a6770f9d04a38284",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.lean": "10c43612104c212b8f13d577a6d68b7f6c7e110a",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTenFourEighteenNineFiniteControls.lean.txt": "10c43612104c212b8f13d577a6d68b7f6c7e110a",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.lean": "bc23388c86253756654f3a700f5020d77d2904ce",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/ZeroGapTenFourEighteenNineIncomingNumeric.lean.txt": "bc23388c86253756654f3a700f5020d77d2904ce",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTenFiveNineNineIncomingCases.lean.txt": "04638cc88502ae6fe37c3a1510f53cbc68f4eaa8",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapActualTenFiveNineNineIncomingCases.lean.txt": "5a8d4d809a62c957fc46894eb2736386f7dbe5c8",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTwoElevenFourIncomingFourth.lean.txt": "fae9fb6a3a5b473fd57a91f1629a8c663bc0ca01",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapActualTwoElevenFourIncomingFourth.lean.txt": "6f0a54707cbbce973636cb6e054fb90200613796",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTenFiveNineNineFourIncomingRefinement.lean.txt": "07794c33036fe32b8fe01e443e2fb6e20d321004",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapActualTenFiveNineNineFourIncomingRefinement.lean.txt": "12d61edd7f5c45b364638ebec2bf1ba7f8f02b90",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTwoElevenIncomingClock.lean.txt": "b7b7f77ed07dd32bf82a457e7a04bbf610d06658",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTenFiveNineNineFourIncomingReturn.lean.txt": "59ca59e3d1adcc2c5411453a299fd31f1ae72b74",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapActualTenFiveNineNineFourIncomingReturn.lean.txt": "c3aff3e6baf5635ae898b10e50bc683ac7a5a527",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTenFourEighteenNineIncomingProfile.lean.txt": "44217db861dfacb28c91dfe86d2ce7b529624a55",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTenFourEighteenNineFourIncomingReturn.lean.txt": "db2f06d163d17755ed07b4609b52b046eafd0135",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapActualTenFourEighteenNineFourIncomingReturn.lean.txt": "c68bc3bfa1f24c3e24dc9f6b81bd691ec49e54e8",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTenThirteenIncomingProfiles.lean.txt": "1e82405c5ee161d0047a2190393bd74a3ccd95f2",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTenFourEighteenNineFifthColumnReturn.lean.txt": "d26c00939d748e8f2fd06866404310e9aface0bc",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapActualTenFourEighteenNineFifthColumnReturn.lean.txt": "63e7c7fbe175a70c7bdff1175604cc57fccee3d1",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTenFourEighteenNineSixthColumnReturn.lean.txt": "149635228b70f6a9599638a937f85803cbc56d8a",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTenFourEighteenNineFiniteControls.lean.txt": "02f989d293ff8219fd568ffcba0ce56c68c49693",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/imported_audits/ZeroGapTenFourEighteenNineIncomingNumeric.lean.txt": "a6d8bdd8aa6ee72d7ede5939f1a6a5a65f11e225"
  },
  "modules": [
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFifthColumnReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric"
  ],
  "original_modules": [
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFifthColumnReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric"
  ],
  "original_source_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases": "664565342f2e866ed8baae5ecfdd45bd2e8277a3",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases": "a721abf6a487bf1b5b31e2ccbb5b186e5252f22d",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth": "3d66c0a81043ccf8b7ace5e75cc9f54ab3d4a463",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth": "51674ac49fd926b3cdd62649a6c601e46b3fb310",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement": "53629bf6c72724c50148567a94ea3bcc69752fb7",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement": "93571cdfdd2c058bfae6f67f18a2ed3760f8d21f",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock": "5207a3b59edc247497c92b80195729de356335ed",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn": "592998463bf78db2cf24dadb191c16ffbb95f2d3",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn": "aa9491c08507011e66ab3bc598e81cdfc8b4dfde",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile": "953e2a9c29e662ca596912aa62629669be44cda3",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn": "d227c29e8c35dca0dee762da684d0b71e40367e7",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn": "9def1a1d05539485c0b9be0ab77c56e2e12e5493",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles": "50864499c100ec0ca70d3ef40dcf54af139a8561",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn": "4975cb965943f3c305bd7b04fd1bb3029e382500",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFifthColumnReturn": "0703376415dc82db585cc9b5b186ca1dfcf58f00",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn": "32885609cf557582f50fb1f4a6770f9d04a38284",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls": "10c43612104c212b8f13d577a6d68b7f6c7e110a",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric": "bc23388c86253756654f3a700f5020d77d2904ce"
  },
  "current_source_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases": "664565342f2e866ed8baae5ecfdd45bd2e8277a3",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases": "a721abf6a487bf1b5b31e2ccbb5b186e5252f22d",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth": "3d66c0a81043ccf8b7ace5e75cc9f54ab3d4a463",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth": "51674ac49fd926b3cdd62649a6c601e46b3fb310",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement": "53629bf6c72724c50148567a94ea3bcc69752fb7",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement": "93571cdfdd2c058bfae6f67f18a2ed3760f8d21f",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock": "5207a3b59edc247497c92b80195729de356335ed",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn": "b5d408f8a0363e0c9214bf73bd27c507666208b2",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn": "aa9491c08507011e66ab3bc598e81cdfc8b4dfde",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile": "953e2a9c29e662ca596912aa62629669be44cda3",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn": "d9d1b930c997cff1b16d0fdfd2bed1e2713266f6",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn": "9def1a1d05539485c0b9be0ab77c56e2e12e5493",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles": "50864499c100ec0ca70d3ef40dcf54af139a8561",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn": "4975cb965943f3c305bd7b04fd1bb3029e382500",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFifthColumnReturn": "0703376415dc82db585cc9b5b186ca1dfcf58f00",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn": "32885609cf557582f50fb1f4a6770f9d04a38284",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls": "10c43612104c212b8f13d577a6d68b7f6c7e110a",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric": "bc23388c86253756654f3a700f5020d77d2904ce"
  },
  "imports": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases": [
      "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes",
      "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases",
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement",
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile",
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth",
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
      "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn": [
      "P196.Foundations.LychrelDigitSums",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFifthColumnReturn": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn": [
      "P196.Foundations.LychrelDigitSums",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile"
    ]
  },
  "current_imports": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases": [
      "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes",
      "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases",
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement",
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile",
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth",
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
      "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn": [
      "P196.Foundations.LychrelDigitSums",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFifthColumnReturn": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn": [
      "P196.Foundations.LychrelDigitSums",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile"
    ]
  },
  "source_repairs": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn",
      "original_source": "592998463bf78db2cf24dadb191c16ffbb95f2d3",
      "current_source": "b5d408f8a0363e0c9214bf73bd27c507666208b2",
      "reviewed_index": "bdfdf3ecc60dceb12b027745edd0186e44a98523",
      "author_index": "01cff3db2547377b6822a54159deda6bc6c16758"
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn",
      "original_source": "d227c29e8c35dca0dee762da684d0b71e40367e7",
      "current_source": "d9d1b930c997cff1b16d0fdfd2bed1e2713266f6",
      "reviewed_index": "98569e9f175196f0e3b82da0774d24a45c002d23",
      "author_index": "d1d9f2d4e3f008dbab0e4f7ef92126997e160362"
    }
  ],
  "selected_modules": [
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric"
  ],
  "selected_product_paths": [
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.c.hash"
  ],
  "rejected_partial_product_paths": [
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.ilean"
  ],
  "missing_original_products": [
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.trace"
  ],
  "missing_original_receipts": [
    "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-acceptance.json",
    "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-after.json",
    "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-full-imported-audits.json"
  ],
  "accepted_scope": {
    "modules": 45,
    "products": 315,
    "installed_with_ledger": 316,
    "owners": 24,
    "actual_imports": 3,
    "genuine_ledger_bytes": 7514
  },
  "historical223_scope": {
    "modules": 10,
    "prior_compiled_modules": 2,
    "prior_compiled_products": 14,
    "remaining_build_plan": 8,
    "first_replay_plan": 10,
    "audit_plan": 15,
    "explicit_arguments": 174,
    "original_first_replays": 0,
    "original_full_imported_examples": 0
  },
  "continuation_scope": {
    "reused_compiled_modules": 11,
    "reused_compiled_products": 77,
    "remaining_build_modules": 7,
    "remaining_build_products": 49,
    "first_official_replays": 18,
    "source_audit_endpoints": 29,
    "imported_examples": 29,
    "imported_files": 18,
    "explicit_arguments": 321,
    "before_products": 392,
    "final_products": 441
  },
  "future_carrier": {
    "status": "BOUND_ORIGINAL235_FAILED_ELEVEN_COMPILED_ONLY",
    "source_commit": "f8ceef77b16bcad28a312f9a39c077e96d349caa",
    "source_tree": "d88b462eaac652973c2a2ddfb6e60a34176a7876",
    "base_commit": "d467792281e45ec36cc0ee0ff427fa8423a23973",
    "run_id": 51931218188,
    "job_id": 160560451804,
    "run_attempt": 1,
    "artifact": {
      "id": 17906271179,
      "name": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-evidence-51931218188-1",
      "bytes": 1728940939,
      "sha256": "46c5197b268dc6ceeef46e5897d8e129ad6c8bcf5621694afa83632224398603"
    },
    "binding_pin": {
      "bytes": 11083171,
      "computed_git_blob": "246d9299b904ca4ce1b8a535f54d621cbfd795f6",
      "sha256": "85cae746bfab7518f944df784758c2ba8f84f96f3cdb4140220b83b5ff2124a4"
    },
    "expected_bound_payloads": 21867,
    "expected_missing": [
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.c.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.trace",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-acceptance.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-after.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-full-imported-audits.json"
    ],
    "expected_custody_errors": [],
    "raw_receipt_pins": {
      "artifact-bindings.json": {
        "bytes": 11083171,
        "computed_git_blob": "246d9299b904ca4ce1b8a535f54d621cbfd795f6",
        "sha256": "85cae746bfab7518f944df784758c2ba8f84f96f3cdb4140220b83b5ff2124a4"
      },
      "lean/.lake/kernel-replay-ok.json": {
        "bytes": 7514,
        "computed_git_blob": "32788c91bf6b1744dcfbd3671b64cac0702b2ddc",
        "sha256": "1e840d022c12606d2ba7515f13d3f4f4abe9a69bca5002c7c2928525933f88ca"
      },
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-intake.json": {
        "bytes": 23452060,
        "computed_git_blob": "308bc4ba8906d922e735c4090429b95340c44860",
        "sha256": "e93f337db5f59489967eebe6195c2d970e1fbb047c7f632cb9d6eb1b5b50ae3c"
      },
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-preparation.json": {
        "bytes": 23301668,
        "computed_git_blob": "3af45d14ddcb873014241c8593757a1e49f20b9a",
        "sha256": "47cc51ede7c7ab43ba14277c319152224df135bf2eb6ab400b8f4c9343229c5f"
      },
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-intake.json": {
        "bytes": 18856931,
        "computed_git_blob": "aded1fb92531522e12b5b0ea6b738781f4de8161",
        "sha256": "ba78f10767e023a374931236dc876ff5359d8503cfc76df1f16e884051f9bd13"
      },
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.json": {
        "bytes": 833875,
        "computed_git_blob": "841c923d338c3d4d2ec32c1e566534baf0928a3c",
        "sha256": "d407d8d50a25f2fd2279a9f2e2f13c155b2bcca892350e2a5664eee97175f2ed"
      }
    },
    "diagnostic_report": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.json",
    "original231_view": "original/compiled231-carrier/",
    "native_acceptance": false,
    "native_outcomes_required": false,
    "original223_view": "original/compiled231-carrier/original/compiled223-carrier/",
    "original218_view": "original/compiled231-carrier/original/compiled223-carrier/original/compiled215-carrier/",
    "original215_view": "original/compiled231-carrier/original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/",
    "original211_view": "original/compiled231-carrier/original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211/",
    "original208_view": "original/compiled231-carrier/original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211/original/continuation202/",
    "directory_name": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled235-carrier-donor"
  },
  "report_review": {
    "status": "EXACT_RAW_ORIGINAL235_RECOVERED_FROM_SAVED_JOB_LOG_NO_NEW_ACQUISITION",
    "raw_report_pin": {
      "bytes": 833875,
      "computed_git_blob": "841c923d338c3d4d2ec32c1e566534baf0928a3c",
      "sha256": "d407d8d50a25f2fd2279a9f2e2f13c155b2bcca892350e2a5664eee97175f2ed"
    },
    "full_raw_body_reviewed": true,
    "known_build_phase": {
      "diagnostic_tail": "erexample may satisfy the constraints\n  b ≥ 2\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - 3))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:357:19: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (2 + 1)))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:372:57: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  b ≥ 2\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - 4))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:377:26: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (3 + 1)))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:383:26: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (3 + 1)))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:399:57: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  d ≥ 2\n  0 ≤ b ≤ 1\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(c 3 + 0) / 10\n d := ↑(carry c (C - 4))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:407:28: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  d ≥ 1\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (3 + 1)))\n d := ↑(carry c 4)\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:409:28: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (3 + 1)))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:422:57: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  b ≥ 2\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - 4))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:425:24: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  d ≥ 1\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (3 + 1)))\n d := ↑(carry c 4)\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:520:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn.four_incoming_ten_five_nine_nine_return' depends on axioms: [propext,\n sorryAx,\n Classical.choice,\n Quot.sound]\nerror: Lean exited with code 1\nℹ [10/19] Built P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.lean:136:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement.four_reverse_add_ten_five_nine_nine_refinement' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.lean:137:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement.actual196_ten_five_nine_nine_refinement' depends on axioms: [propext,\n Quot.sound]\nℹ [12/19] Replayed P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.lean:163:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile.ten_four_eighteen_nine_incoming_profile' depends on axioms: [propext,\n Quot.sound]\n✖ [13/21] Building P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn\ntrace: .> LEAN_PATH=././.lake/build/lib/lean /home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.lean -R ./././. -o ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean -i ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.ilean -c ././.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c --json\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.lean:403:21: unknown identifier 'hClock'\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.lean:403:29: unknown identifier 'haProfile'\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.lean:405:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn.four_incoming_ten_four_eighteen_nine_return' depends on axioms: [propext,\n sorryAx,\n Classical.choice,\n Quot.sound]\nerror: Lean exited with code 1\nℹ [14/21] Replayed P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.lean:95:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth.two_reverse_add_two_eleven_four_fourth_cases' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.lean:96:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth.actual196_two_eleven_four_fourth_cases' depends on axioms: [propext,\n Quot.sound]\nℹ [18/22] Built P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.lean:307:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls.fixed_four_step_ten_four_eighteen_nine_control' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.lean:308:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls.specified_central_digit_change_misses_ten_four_eighteen_nine' depends on axioms: [propext,\n Quot.sound]\nℹ [20/22] Built P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.lean:97:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric.one_reverse_add_ten_four_eighteen_nine_incoming_profile' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.lean:98:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric.actual196_ten_four_eighteen_nine_incoming_profile' depends on axioms: [propext,\n Quot.sound]\nℹ [22/22] Built P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.lean:196:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.growing_outer_ten_second_le_nine' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.lean:197:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.outer_ten_large_second_forces_nongrowth' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.lean:198:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.ten_thirteen_five_fourteen_incoming_profile' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\nSome required builds logged failures:\n- P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn\n- P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn\nerror: build failed\n",
      "returncode": 1,
      "status": "failed"
    },
    "known_build_phase_source": "841c923d338c3d4d2ec32c1e566534baf0928a3c",
    "review_git_blob": "e53305152b39fc65322d90934adedede1fdc66ea",
    "observed_projection": {
      "schema": 1,
      "status": "failed",
      "source_commit": "f8ceef77b16bcad28a312f9a39c077e96d349caa",
      "mode": "changed",
      "base": "d467792281e45ec36cc0ee0ff427fa8423a23973",
      "toolchain": "leanprover/lean4:v4.19.0",
      "verification_script_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
      "verification_support_sha256": {
        "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
      },
      "allowed_axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "requested_build_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFifthColumnReturn",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"
      ],
      "requested_audit_projects": [
        "serotine90_ten_five_nine_nine_eighteen_source_incoming_refinement"
      ],
      "phases": {
        "build": {
          "diagnostic_tail": "erexample may satisfy the constraints\n  b ≥ 2\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - 3))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:357:19: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (2 + 1)))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:372:57: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  b ≥ 2\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - 4))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:377:26: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (3 + 1)))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:383:26: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (3 + 1)))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:399:57: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  d ≥ 2\n  0 ≤ b ≤ 1\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(c 3 + 0) / 10\n d := ↑(carry c (C - 4))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:407:28: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  d ≥ 1\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (3 + 1)))\n d := ↑(carry c 4)\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:409:28: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (3 + 1)))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:422:57: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  b ≥ 2\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - 4))\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:425:24: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  d ≥ 1\n  0 ≤ b ≤ 1\n  a ≥ 5\nwhere\n a := ↑C\n b := ↑(carry c (C - (3 + 1)))\n d := ↑(carry c 4)\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean:520:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn.four_incoming_ten_five_nine_nine_return' depends on axioms: [propext,\n sorryAx,\n Classical.choice,\n Quot.sound]\nerror: Lean exited with code 1\nℹ [10/19] Built P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.lean:136:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement.four_reverse_add_ten_five_nine_nine_refinement' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.lean:137:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement.actual196_ten_five_nine_nine_refinement' depends on axioms: [propext,\n Quot.sound]\nℹ [12/19] Replayed P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.lean:163:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile.ten_four_eighteen_nine_incoming_profile' depends on axioms: [propext,\n Quot.sound]\n✖ [13/21] Building P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn\ntrace: .> LEAN_PATH=././.lake/build/lib/lean /home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.lean -R ./././. -o ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean -i ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.ilean -c ././.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c --json\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.lean:403:21: unknown identifier 'hClock'\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.lean:403:29: unknown identifier 'haProfile'\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.lean:405:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn.four_incoming_ten_four_eighteen_nine_return' depends on axioms: [propext,\n sorryAx,\n Classical.choice,\n Quot.sound]\nerror: Lean exited with code 1\nℹ [14/21] Replayed P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.lean:95:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth.two_reverse_add_two_eleven_four_fourth_cases' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.lean:96:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth.actual196_two_eleven_four_fourth_cases' depends on axioms: [propext,\n Quot.sound]\nℹ [18/22] Built P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.lean:307:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls.fixed_four_step_ten_four_eighteen_nine_control' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.lean:308:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls.specified_central_digit_change_misses_ten_four_eighteen_nine' depends on axioms: [propext,\n Quot.sound]\nℹ [20/22] Built P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.lean:97:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric.one_reverse_add_ten_four_eighteen_nine_incoming_profile' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.lean:98:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric.actual196_ten_four_eighteen_nine_incoming_profile' depends on axioms: [propext,\n Quot.sound]\nℹ [22/22] Built P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.lean:196:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.growing_outer_ten_second_le_nine' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.lean:197:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.outer_ten_large_second_forces_nongrowth' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.lean:198:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles.ten_thirteen_five_fourteen_incoming_profile' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\nSome required builds logged failures:\n- P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn\n- P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn\nerror: build failed\n",
          "returncode": 1,
          "status": "failed"
        },
        "rules": {
          "errors": [],
          "status": "passed"
        }
      },
      "errors": [
        "lake build failed"
      ],
      "endpoint_audits": {}
    },
    "selected_product_records": {
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.c.hash": null
    },
    "original_pending_module_keys": {
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric": null
    },
    "diagnostic_retention": "The exact failed canonical report retains its actual last8000-character diagnostic tail only. No discarded stdout or earlier diagnostic is reconstructed.",
    "raw_report_export": {
      "member": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.json",
      "raw_chunk_bytes": 49152,
      "chunks": 17,
      "required_raw_identity": {
        "bytes": 833875,
        "computed_git_blob": "841c923d338c3d4d2ec32c1e566534baf0928a3c",
        "sha256": "d407d8d50a25f2fd2279a9f2e2f13c155b2bcca892350e2a5664eee97175f2ed"
      },
      "successor_mode": "PRESERVE_ALREADY_RECOVERED_REPORT_WITHOUT_REPEATED_BASE64_EXPORT"
    },
    "recovery_source": {
      "whole_log_git_blob": "fad5e0f844f9f5913c4378768eb41d654f62a86c",
      "raw_report_git_blob": "841c923d338c3d4d2ec32c1e566534baf0928a3c",
      "recovery_git_blob": "e53305152b39fc65322d90934adedede1fdc66ea",
      "raw_bytes": 833875,
      "chunks": 17,
      "new_archive_acquisitions": 0
    }
  },
  "original215_validation": "Execute the pinned source-only historical admission reader on the already materialized nested218 view, then retain its exact live validated context. Never run its main or any old proof.",
  "original223_prefix_validation": "Validate original315 restoration and original14 prefix preparation/intake against their exact raw pins, the original ten manifest and the live authenticated nested215 result. Compare all original223 top-level fourteen carried products byte-for-byte with their original215 objects before adding the seven complete953 products.",
  "resources": {
    "restore_wall_seconds": 300,
    "native_wall_seconds": 1800,
    "native_cpu_seconds": 1800,
    "virtual_memory_kib": 8388608,
    "imported_audit_wall_seconds": 900,
    "audit_file_wall_seconds": 60,
    "lean_num_threads": 1
  },
  "base_commit": null,
  "execution": {
    "native": 0,
    "provider": 0,
    "archive": 0,
    "ref": 0,
    "ledger_synthesis": 0
  },
  "original231": {
    "status": "BOUND_ORIGINAL231_FAILED_BEFORE_INSTALLATION_OR_NATIVE",
    "source_commit": "4b0f59162f32f1c4a60604573d4a81b6cb100675",
    "source_tree": "49ba990b161b9419ab7326eefadfed5870069104",
    "base_commit": "a7e0321635c1bd8fb0244f1de06334f34c2e72e5",
    "run_id": 51926415481,
    "job_id": 160545310905,
    "run_attempt": 1,
    "artifact": {
      "id": 17904017415,
      "name": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-evidence-51926415481-1",
      "bytes": 1687265583,
      "sha256": "414f27a1ad24674432253f190784cd80b376119d24ca13abb79d3ac12061e2e3"
    },
    "binding_pin": {
      "bytes": 10361817,
      "computed_git_blob": "d14ffe77597c2216e58c2fc462e9e77e86fa641d",
      "sha256": "0547adce66c6b2921ea2d0a9c4ee4b1e018fc5656aade9d5e5be91cb38a4c73c"
    },
    "expected_bound_payloads": 21211,
    "expected_missing": [
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.c.hash",
      "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c",
      "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.trace",
      "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean",
      "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean",
      "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean.hash",
      "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.trace",
      "lean/.lake/kernel-replay-ok.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-acceptance.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-after.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-intake.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-preparation.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-full-imported-audits.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-intake.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.log"
    ],
    "expected_custody_errors": [],
    "raw_receipt_pins": {
      "artifact-bindings.json": {
        "bytes": 10361817,
        "computed_git_blob": "d14ffe77597c2216e58c2fc462e9e77e86fa641d",
        "sha256": "0547adce66c6b2921ea2d0a9c4ee4b1e018fc5656aade9d5e5be91cb38a4c73c"
      },
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-failure.json": {
        "bytes": 403,
        "computed_git_blob": "62a389adb6e80ba7e332927202419bec124bf32d",
        "sha256": "5147a892c586b27ed4c0fe435db773f0b910cde1dfed92002f93593b1fba51c8"
      }
    },
    "failure_receipt": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-failure.json",
    "expected_failure": {
      "schema": "p196-original223-three-compiled-continuation-failure-v1",
      "status": "FAILED_CLOSED",
      "source_commit": "4b0f59162f32f1c4a60604573d4a81b6cb100675",
      "mode": "prepare_restore_admit",
      "failure": {
        "type": "RuntimeError",
        "message": "Missing regular file: research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continue_imported_audits.py"
      }
    },
    "original223_view": "original/compiled223-carrier/",
    "original218_view": "original/compiled223-carrier/original/compiled215-carrier/",
    "original215_view": "original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/",
    "original211_view": "original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211/",
    "original208_view": "original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211/original/continuation202/",
    "native_acceptance": false,
    "native_outcomes_required": false,
    "observed_stopped_stage": "AUTHENTICATED_NESTED208_CURRENT_SOURCE_COMPARISON_BEFORE_INSTALLATION",
    "historical_sparse_checkout_omissions": {
      "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continue_imported_audits.py": "0f22befed682b47c3c3d02d3bf097646db5ab331",
      "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-workflow.yml": "65da3c4c10d4d46503d64a36a8910d5aa7ca6afb",
      "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-audits/Audit2.lean.txt": "06c14a43c24dc0eadcfb570f81f43b7620c46ad8"
    }
  },
  "original231_fixed_files": {
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/restore_inputs.py": "d55b800d1a90c4f3736f02826d9bf9a61c36c2b8",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/target_constants.py": "cf3c333dc0d8ab38b03f2c436500a275325beef2",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/admit_compiled223.py": "a608a8a476af63eba48a6ffd3d093ec67f1e48c5",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/resume_compiled223.py": "6d29880712a03ef18992e48005d412b5f041dfa5",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/check.py": "ed34cfff93bdc5933c43abe531bb636f6e395c06",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/collect_evidence.py": "f5374b4d1d16ce07e98f5dfd4a51473bfd9f806b",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/compiled223-admission-spec.json": "ce0d81a3165544d10f6636d8a2af3baddb858393",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/registry.json": "f3084b243543120b45b4df92bf8bffa17a2ccbee",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/preflight.py": "881b4b57f4c45264a0fb3e37ef0e78de407b188c",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/run_imported_audits.py": "3a44c12eb0730a77924d4185f4f0f7ad5a699311",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/workflow.yml": "0979e72e91d2033eba3703a0774b8021d9c32db0",
    ".github/workflows/research-serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement.yml": "0979e72e91d2033eba3703a0774b8021d9c32db0",
    "lean/registry.d/serotine90_ten_five_nine_nine_eighteen_source_incoming_refinement.json": "f3084b243543120b45b4df92bf8bffa17a2ccbee",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.lean": "664565342f2e866ed8baae5ecfdd45bd2e8277a3",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.lean": "a721abf6a487bf1b5b31e2ccbb5b186e5252f22d",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.lean": "3d66c0a81043ccf8b7ace5e75cc9f54ab3d4a463",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.lean": "51674ac49fd926b3cdd62649a6c601e46b3fb310",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.lean": "53629bf6c72724c50148567a94ea3bcc69752fb7",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.lean": "93571cdfdd2c058bfae6f67f18a2ed3760f8d21f",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean": "5207a3b59edc247497c92b80195729de356335ed",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.lean": "592998463bf78db2cf24dadb191c16ffbb95f2d3",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.lean": "aa9491c08507011e66ab3bc598e81cdfc8b4dfde",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.lean": "953e2a9c29e662ca596912aa62629669be44cda3",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.lean": "d227c29e8c35dca0dee762da684d0b71e40367e7",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.lean": "9def1a1d05539485c0b9be0ab77c56e2e12e5493",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.lean": "50864499c100ec0ca70d3ef40dcf54af139a8561",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.lean": "4975cb965943f3c305bd7b04fd1bb3029e382500",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.lean": "0703376415dc82db585cc9b5b186ca1dfcf58f00",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.lean": "32885609cf557582f50fb1f4a6770f9d04a38284",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.lean": "10c43612104c212b8f13d577a6d68b7f6c7e110a",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.lean": "bc23388c86253756654f3a700f5020d77d2904ce"
  },
  "historical235_carrier": {
    "status": "BOUND_ORIGINAL231_FAILED_BEFORE_INSTALLATION_OR_NATIVE",
    "source_commit": "4b0f59162f32f1c4a60604573d4a81b6cb100675",
    "source_tree": "49ba990b161b9419ab7326eefadfed5870069104",
    "base_commit": "a7e0321635c1bd8fb0244f1de06334f34c2e72e5",
    "run_id": 51926415481,
    "job_id": 160545310905,
    "run_attempt": 1,
    "artifact": {
      "id": 17904017415,
      "name": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-evidence-51926415481-1",
      "bytes": 1687265583,
      "sha256": "414f27a1ad24674432253f190784cd80b376119d24ca13abb79d3ac12061e2e3"
    },
    "binding_pin": {
      "bytes": 10361817,
      "computed_git_blob": "d14ffe77597c2216e58c2fc462e9e77e86fa641d",
      "sha256": "0547adce66c6b2921ea2d0a9c4ee4b1e018fc5656aade9d5e5be91cb38a4c73c"
    },
    "expected_bound_payloads": 21211,
    "expected_missing": [
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.c.hash",
      "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c",
      "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenUniformAncestryCentralOne.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourHistory.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNinePrefixFourNongrowth.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingRefinement.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineIncomingCases.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualThirteenFiveNineFourthNine.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineAncestryExclusion.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNineNumericExclusion.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenZeroNineNinePredecessorCases.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingComposition.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveColumnIncomingNumeric.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingCentralOne.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenGrowingFourEightSevenFive.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenMinimumGapHistoryControl.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryCentralOne.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineZeroFourPredecessor.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenFourteenNineEighteenNumeric.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPrefixStructure.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSmallPrefixDescent.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineEighteenTwoIncoming.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingRefinement.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroTwoIncomingNongrowth.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFiniteControls.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingNumeric.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneEighteenExclusion.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenIncomingProfiles.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineFourRowEntry.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineIncomingClock.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNineNongrowthAncestry.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenAfterFourExit.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFirstExit.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenFourMarkerTransport.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenGrowthPredecessor.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenLongStripControl.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenNineContinuation.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenSixthContinuation.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.trace",
      "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean",
      "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean",
      "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean.hash",
      "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.trace",
      "lean/.lake/kernel-replay-ok.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-acceptance.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-after.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-intake.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-preparation.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-full-imported-audits.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-intake.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.log"
    ],
    "expected_custody_errors": [],
    "raw_receipt_pins": {
      "artifact-bindings.json": {
        "bytes": 10361817,
        "computed_git_blob": "d14ffe77597c2216e58c2fc462e9e77e86fa641d",
        "sha256": "0547adce66c6b2921ea2d0a9c4ee4b1e018fc5656aade9d5e5be91cb38a4c73c"
      },
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-failure.json": {
        "bytes": 403,
        "computed_git_blob": "62a389adb6e80ba7e332927202419bec124bf32d",
        "sha256": "5147a892c586b27ed4c0fe435db773f0b910cde1dfed92002f93593b1fba51c8"
      }
    },
    "failure_receipt": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-failure.json",
    "expected_failure": {
      "schema": "p196-original223-three-compiled-continuation-failure-v1",
      "status": "FAILED_CLOSED",
      "source_commit": "4b0f59162f32f1c4a60604573d4a81b6cb100675",
      "mode": "prepare_restore_admit",
      "failure": {
        "type": "RuntimeError",
        "message": "Missing regular file: research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continue_imported_audits.py"
      }
    },
    "original223_view": "original/compiled223-carrier/",
    "original218_view": "original/compiled223-carrier/original/compiled215-carrier/",
    "original215_view": "original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/",
    "original211_view": "original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211/",
    "original208_view": "original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211/original/continuation202/",
    "native_acceptance": false,
    "native_outcomes_required": false,
    "observed_stopped_stage": "AUTHENTICATED_NESTED208_CURRENT_SOURCE_COMPARISON_BEFORE_INSTALLATION",
    "historical_sparse_checkout_omissions": {
      "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continue_imported_audits.py": "0f22befed682b47c3c3d02d3bf097646db5ab331",
      "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-workflow.yml": "65da3c4c10d4d46503d64a36a8910d5aa7ca6afb",
      "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-audits/Audit2.lean.txt": "06c14a43c24dc0eadcfb570f81f43b7620c46ad8"
    },
    "directory_name": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled231-carrier-donor"
  },
  "historical223_core": {
    "path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-combined-incoming-refinement/restore_inputs.py",
    "git_blob": "a4f84d03f736e38bfe771db989d166e3ab0b0fcf",
    "target_path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-combined-incoming-refinement/target_constants.py",
    "target_git_blob": "4a0072fde9e41e49bf5881f3a713680550a9fa5f",
    "bound_manifest_git_blob": "ddd8598408c122aa5701fe6cccf8249e17785baa",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-combined-incoming-refinement",
    "runtime": "serotine90-ten-five-nine-nine-combined-incoming-refinement",
    "project": "serotine90_ten_five_nine_nine_combined_incoming_refinement"
  },
  "historical223_source_repairs": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases",
      "original_source": "8f156d132be561a302c7b55f4e4432a89765aaf2",
      "current_source": "664565342f2e866ed8baae5ecfdd45bd2e8277a3",
      "reviewed_index": "0950ac3b8785317e0a7e3c5b3a812102b6f3b420"
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
      "original_source": "f4de3950ad419966cf4a3fd31883364412727d14",
      "current_source": "5207a3b59edc247497c92b80195729de356335ed",
      "reviewed_index": "49bf2677258487dc8b3574186ccb1cf3022db394"
    }
  ],
  "historical223_report_review": {
    "status": "EXACT_RAW_ORIGINAL223_REPORT_RECOVERED_FROM_SAVED231_LOG_NO_NEW_ACQUISITION",
    "raw_report_pin": {
      "bytes": 831884,
      "computed_git_blob": "ed218cf939dc601c3ec840ef2ee68fa2f8555072",
      "sha256": "7037567024a68efa2a5c6f1d5acbda23aa84877b2dbec84dc783055f2d5dbfc8"
    },
    "full_raw_body_reviewed": true,
    "known_build_phase": {
      "diagnostic_tail": "ound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5277:0: 'DecimalUnboundedMass.digitSum_unbounded_after' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5278:0: 'DecimalUnboundedMass.not_eventually_bounded_digitSum' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5279:0: 'DecimalUnboundedMass.digitSum_196_unbounded_after' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5483:0: 'DecimalQuantitativeMass.decimalLength_of_canonical' depends on axioms: [propext, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5484:0: 'DecimalQuantitativeMass.bounded_prefix_time' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5485:0: 'DecimalQuantitativeMass.digitSum_escape' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5486:0: 'DecimalQuantitativeMass.digitSum_escape_coarse' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5487:0: 'DecimalQuantitativeMass.runningMax_attained' depends on axioms: [propext, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5488:0: 'DecimalQuantitativeMass.runningMax_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]\nℹ [2/12] Replayed P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.lean:264:0: 'P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes.growing_ten_five_zero_impossible' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.lean:265:0: 'P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes.all_clock_ten_fourteen_nine_eighteen_impossible' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.lean:266:0: 'P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes.growing_outer_ten_eight_prefix_restriction' depends on axioms: [propext,\n Quot.sound]\nℹ [3/12] Replayed P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.lean:43:0: 'P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth.growing_five_two_impossible' depends on axioms: [propext,\n Quot.sound]\nℹ [4/12] Replayed P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.lean:270:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth.two_incoming_two_eleven_four_fourth_cases' depends on axioms: [propext,\n Quot.sound]\n✖ [5/13] Building P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases\ntrace: .> LEAN_PATH=././.lake/build/lib/lean /home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.lean -R ./././. -o ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean -i ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean -c ././.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c --json\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.lean:201:42: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  e ≥ 0\n  0 ≤ d ≤ 1\n  0 ≤ c ≤ 1\n  -6 ≤ 10*b - d ≤ 3\n  0 ≤ a ≤ 1\n  1 ≤ 10*a + 10*b - d ≤ 8\n  -6 ≤ 10*a + 10*b + c - 11*d ≤ 3\nwhere\n a := ↑(q 3 + 0) / 10\n b := ↑(3 + carry q (L - 3)) / 10\n c := ↑(carry q (L - 4))\n d := ↑(q 3 + carry q (L - 4)) / 10\n e := ↑(L - 4)\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.lean:208:42: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  e ≥ 0\n  0 ≤ d ≤ 1\n  0 ≤ c ≤ 1\n  3 ≤ 10*b - d ≤ 12\n  0 ≤ a ≤ 1\n  11 ≤ 10*a + 10*b - d ≤ 18\n  4 ≤ 10*a + 10*b + c - 11*d ≤ 13\nwhere\n a := ↑(q 3 + 1) / 10\n b := ↑(12 + carry q (L - 3)) / 10\n c := ↑(carry q (L - 4))\n d := ↑(q 3 + carry q (L - 4)) / 10\n e := ↑(L - 4)\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.lean:356:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases.two_incoming_ten_five_nine_nine_cases' depends on axioms: [propext,\n sorryAx,\n Quot.sound]\nerror: Lean exited with code 1\n✖ [9/14] Building P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock\ntrace: .> LEAN_PATH=././.lake/build/lib/lean /home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean -R ./././. -o ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean -i ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean -c ././.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c --json\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:95:6: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:111:50: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  b ≥ 0\n  -1 ≤ b ≤ 0\n  a ≥ 2\nwhere\n a := ↑(nextWidth q L)\n b := ↑(carry q 1)\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:131:4: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:162:4: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:174:4: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:195:4: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:211:6: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:218:6: no goals to be solved\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:268:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock.all_clock_eleven_eighteen_impossible' depends on axioms: [propext,\n sorryAx,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:269:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock.two_incoming_two_eleven_clock' depends on axioms: [propext,\n sorryAx,\n Classical.choice,\n Quot.sound]\nerror: Lean exited with code 1\nℹ [12/14] Replayed P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.lean:95:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth.two_reverse_add_two_eleven_four_fourth_cases' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.lean:96:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth.actual196_two_eleven_four_fourth_cases' depends on axioms: [propext,\n Quot.sound]\nℹ [14/14] Built P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.lean:163:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile.ten_four_eighteen_nine_incoming_profile' depends on axioms: [propext,\n Quot.sound]\nSome required builds logged failures:\n- P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases\n- P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock\nerror: build failed\n",
      "returncode": 1,
      "status": "failed"
    },
    "known_build_phase_source": "a3f1b15edb2a01d437a0641b6ecbdb510eec4719",
    "review_git_blob": "fadb5f2ea23cecdc306d901019893a77a2aeee5d",
    "observed_projection": {
      "schema": 1,
      "status": "failed",
      "source_commit": "9925838a716b3d5154344f5681b5e842a964b348",
      "mode": "changed",
      "base": "d3b9d003f71f2f03e7304500c70fb48d23a25932",
      "toolchain": "leanprover/lean4:v4.19.0",
      "verification_script_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
      "verification_support_sha256": {
        "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
      },
      "allowed_axioms": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ],
      "requested_build_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingRefinement",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"
      ],
      "requested_audit_projects": [
        "serotine90_ten_five_nine_nine_combined_incoming_refinement"
      ],
      "phases": {
        "build": {
          "diagnostic_tail": "ound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5277:0: 'DecimalUnboundedMass.digitSum_unbounded_after' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5278:0: 'DecimalUnboundedMass.not_eventually_bounded_digitSum' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5279:0: 'DecimalUnboundedMass.digitSum_196_unbounded_after' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5483:0: 'DecimalQuantitativeMass.decimalLength_of_canonical' depends on axioms: [propext, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5484:0: 'DecimalQuantitativeMass.bounded_prefix_time' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5485:0: 'DecimalQuantitativeMass.digitSum_escape' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5486:0: 'DecimalQuantitativeMass.digitSum_escape_coarse' depends on axioms: [propext, Classical.choice, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5487:0: 'DecimalQuantitativeMass.runningMax_attained' depends on axioms: [propext, Quot.sound]\ninfo: ././././P196/Foundations/LychrelDigitSums.lean:5488:0: 'DecimalQuantitativeMass.runningMax_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]\nℹ [2/12] Replayed P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.lean:264:0: 'P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes.growing_ten_five_zero_impossible' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.lean:265:0: 'P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes.all_clock_ten_fourteen_nine_eighteen_impossible' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapOuterTenIncomingPrefixes.lean:266:0: 'P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes.growing_outer_ten_eight_prefix_restriction' depends on axioms: [propext,\n Quot.sound]\nℹ [3/12] Replayed P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.lean:43:0: 'P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth.growing_five_two_impossible' depends on axioms: [propext,\n Quot.sound]\nℹ [4/12] Replayed P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.lean:270:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth.two_incoming_two_eleven_four_fourth_cases' depends on axioms: [propext,\n Quot.sound]\n✖ [5/13] Building P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases\ntrace: .> LEAN_PATH=././.lake/build/lib/lean /home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.lean -R ./././. -o ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.olean -i ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.ilean -c ././.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.c --json\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.lean:201:42: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  e ≥ 0\n  0 ≤ d ≤ 1\n  0 ≤ c ≤ 1\n  -6 ≤ 10*b - d ≤ 3\n  0 ≤ a ≤ 1\n  1 ≤ 10*a + 10*b - d ≤ 8\n  -6 ≤ 10*a + 10*b + c - 11*d ≤ 3\nwhere\n a := ↑(q 3 + 0) / 10\n b := ↑(3 + carry q (L - 3)) / 10\n c := ↑(carry q (L - 4))\n d := ↑(q 3 + carry q (L - 4)) / 10\n e := ↑(L - 4)\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.lean:208:42: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  e ≥ 0\n  0 ≤ d ≤ 1\n  0 ≤ c ≤ 1\n  3 ≤ 10*b - d ≤ 12\n  0 ≤ a ≤ 1\n  11 ≤ 10*a + 10*b - d ≤ 18\n  4 ≤ 10*a + 10*b + c - 11*d ≤ 13\nwhere\n a := ↑(q 3 + 1) / 10\n b := ↑(12 + carry q (L - 3)) / 10\n c := ↑(carry q (L - 4))\n d := ↑(q 3 + carry q (L - 4)) / 10\n e := ↑(L - 4)\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineIncomingCases.lean:356:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases.two_incoming_ten_five_nine_nine_cases' depends on axioms: [propext,\n sorryAx,\n Quot.sound]\nerror: Lean exited with code 1\n✖ [9/14] Building P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock\ntrace: .> LEAN_PATH=././.lake/build/lib/lean /home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean -R ./././. -o ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean -i ././.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean -c ././.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c --json\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:95:6: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:111:50: omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  b ≥ 0\n  -1 ≤ b ≤ 0\n  a ≥ 2\nwhere\n a := ↑(nextWidth q L)\n b := ↑(carry q 1)\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:131:4: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:162:4: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:174:4: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:195:4: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:211:6: no goals to be solved\nerror: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:218:6: no goals to be solved\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:268:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock.all_clock_eleven_eighteen_impossible' depends on axioms: [propext,\n sorryAx,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean:269:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock.two_incoming_two_eleven_clock' depends on axioms: [propext,\n sorryAx,\n Classical.choice,\n Quot.sound]\nerror: Lean exited with code 1\nℹ [12/14] Replayed P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.lean:95:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth.two_reverse_add_two_eleven_four_fourth_cases' depends on axioms: [propext,\n Quot.sound]\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.lean:96:0: 'P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth.actual196_two_eleven_four_fourth_cases' depends on axioms: [propext,\n Quot.sound]\nℹ [14/14] Built P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile\ninfo: ././././P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.lean:163:0: 'P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile.ten_four_eighteen_nine_incoming_profile' depends on axioms: [propext,\n Quot.sound]\nSome required builds logged failures:\n- P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases\n- P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock\nerror: build failed\n",
          "returncode": 1,
          "status": "failed"
        },
        "rules": {
          "errors": [],
          "status": "passed"
        }
      },
      "errors": [
        "lake build failed"
      ],
      "endpoint_audits": {}
    },
    "selected_product_records": {
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenFourIncomingFourth.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenFourIncomingFourth.c.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.olean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.olean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.ilean": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.ilean.hash": null,
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.trace": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.c": null,
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineIncomingProfile.c.hash": null
    },
    "original_pending_module_keys": {
      "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth": null,
      "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile": null
    },
    "diagnostic_retention": "The canonical report retains only its actual diagnostic_tail. Earlier discarded compiler output is not reconstructed. Exact raw bytes are authenticated and exported from the one required original223 intake.",
    "raw_report_export": {
      "member": "serotine90-ten-five-nine-nine-combined-incoming-refinement-verification.json",
      "raw_chunk_bytes": 49152,
      "chunks": 17,
      "required_raw_identity": {
        "bytes": 831884,
        "computed_git_blob": "ed218cf939dc601c3ec840ef2ee68fa2f8555072",
        "sha256": "7037567024a68efa2a5c6f1d5acbda23aa84877b2dbec84dc783055f2d5dbfc8"
      },
      "interpretation": "VERIFY_RAW_IDENTITY_BEFORE_PARSING; NO_RECONSTRUCTION_OF_DISCARDED_STDOUT",
      "successor_mode": "PRESERVE_ALREADY_RECOVERED_REPORT_WITHOUT_REPEATED_BASE64_EXPORT"
    },
    "recovery_source": {
      "whole_log_git_blob": "c9cf707a97a1a1216dad9ed3bc43fd1072ca1639",
      "export_index_git_blob": "c48dccf3dfd401c1236fa066bf83094492b9c7c4",
      "raw_report_git_blob": "ed218cf939dc601c3ec840ef2ee68fa2f8555072",
      "root_recovery_verifier_git_blob": "83069ffcb86feb285da70ef5c192b88192160652",
      "raw_bytes": 831884,
      "chunks": 17,
      "new_archive_acquisitions": 0
    }
  },
  "original235": {
    "status": "BOUND_ORIGINAL235_FAILED_ELEVEN_COMPILED_ONLY",
    "source_commit": "f8ceef77b16bcad28a312f9a39c077e96d349caa",
    "source_tree": "d88b462eaac652973c2a2ddfb6e60a34176a7876",
    "base_commit": "d467792281e45ec36cc0ee0ff427fa8423a23973",
    "run_id": 51931218188,
    "job_id": 160560451804,
    "run_attempt": 1,
    "artifact": {
      "id": 17906271179,
      "name": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-evidence-51931218188-1",
      "bytes": 1728940939,
      "sha256": "46c5197b268dc6ceeef46e5897d8e129ad6c8bcf5621694afa83632224398603"
    },
    "binding_pin": {
      "bytes": 11083171,
      "computed_git_blob": "246d9299b904ca4ce1b8a535f54d621cbfd795f6",
      "sha256": "85cae746bfab7518f944df784758c2ba8f84f96f3cdb4140220b83b5ff2124a4"
    },
    "expected_bound_payloads": 21867,
    "expected_missing": [
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.c.hash",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.c",
      "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.c.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveNineNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFifthColumnReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourEighteenNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveNineNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFifthColumnReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineFourIncomingReturn.trace",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.ilean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.ilean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.olean",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.olean.hash",
      "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourEighteenNineSixthColumnReturn.trace",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-acceptance.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-after.json",
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-full-imported-audits.json"
    ],
    "expected_custody_errors": [],
    "raw_receipt_pins": {
      "artifact-bindings.json": {
        "bytes": 11083171,
        "computed_git_blob": "246d9299b904ca4ce1b8a535f54d621cbfd795f6",
        "sha256": "85cae746bfab7518f944df784758c2ba8f84f96f3cdb4140220b83b5ff2124a4"
      },
      "lean/.lake/kernel-replay-ok.json": {
        "bytes": 7514,
        "computed_git_blob": "32788c91bf6b1744dcfbd3671b64cac0702b2ddc",
        "sha256": "1e840d022c12606d2ba7515f13d3f4f4abe9a69bca5002c7c2928525933f88ca"
      },
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-intake.json": {
        "bytes": 23452060,
        "computed_git_blob": "308bc4ba8906d922e735c4090429b95340c44860",
        "sha256": "e93f337db5f59489967eebe6195c2d970e1fbb047c7f632cb9d6eb1b5b50ae3c"
      },
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-preparation.json": {
        "bytes": 23301668,
        "computed_git_blob": "3af45d14ddcb873014241c8593757a1e49f20b9a",
        "sha256": "47cc51ede7c7ab43ba14277c319152224df135bf2eb6ab400b8f4c9343229c5f"
      },
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-intake.json": {
        "bytes": 18856931,
        "computed_git_blob": "aded1fb92531522e12b5b0ea6b738781f4de8161",
        "sha256": "ba78f10767e023a374931236dc876ff5359d8503cfc76df1f16e884051f9bd13"
      },
      "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.json": {
        "bytes": 833875,
        "computed_git_blob": "841c923d338c3d4d2ec32c1e566534baf0928a3c",
        "sha256": "d407d8d50a25f2fd2279a9f2e2f13c155b2bcca892350e2a5664eee97175f2ed"
      }
    },
    "diagnostic_report": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.json",
    "original231_view": "original/compiled231-carrier/",
    "native_acceptance": false,
    "native_outcomes_required": false,
    "original223_view": "original/compiled231-carrier/original/compiled223-carrier/",
    "original218_view": "original/compiled231-carrier/original/compiled223-carrier/original/compiled215-carrier/",
    "original215_view": "original/compiled231-carrier/original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/",
    "original211_view": "original/compiled231-carrier/original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211/",
    "original208_view": "original/compiled231-carrier/original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211/original/continuation202/"
  },
  "historical223_admission": {
    "path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/admit_compiled223.py",
    "git_blob": "331b28065a27ec5f4ead19e80eaafc1320cd0abc",
    "runner_path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/resume_compiled223.py",
    "runner_git_blob": "1633cf26667a0f4be1a0bc347eeeb7353bb7900c",
    "spec_path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/compiled223-admission-spec.json",
    "spec_git_blob": "b1a0edaa9d63d150a2320429520fe6a6e2b06222",
    "reviewed_index": "8fabd82623d5b052a20e078a94d7e0067065b3d5"
  },
  "original235_fixed_files": {
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/restore_inputs.py": "36a9156cbab80556a08c5dc31c94b6dd4092ffb1",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/target_constants.py": "cf3c333dc0d8ab38b03f2c436500a275325beef2",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/candidate-inputs.json": "93942db47c59f577b45249eb763faefddbd8fb4e",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/admit_compiled223.py": "331b28065a27ec5f4ead19e80eaafc1320cd0abc",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/resume_compiled223.py": "1633cf26667a0f4be1a0bc347eeeb7353bb7900c",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/check.py": "31809c3e2369869860f277e409266a2e1814cd9e",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/collect_evidence.py": "8e7b8a34cf018f62a7977dc4a04cca4aa4202dca",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/compiled223-admission-spec.json": "b1a0edaa9d63d150a2320429520fe6a6e2b06222",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/registry.json": "f3084b243543120b45b4df92bf8bffa17a2ccbee",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/preflight.py": "43036a31c598ce81105a15a1ae7e958536de011b",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/run_imported_audits.py": "3a44c12eb0730a77924d4185f4f0f7ad5a699311",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement/workflow.yml": "e61363daa61a210e6c235ce7d9543b03b565fbf0",
    ".github/workflows/research-serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement.yml": "e61363daa61a210e6c235ce7d9543b03b565fbf0",
    "lean/registry.d/serotine90_ten_five_nine_nine_eighteen_source_incoming_refinement.json": "f3084b243543120b45b4df92bf8bffa17a2ccbee"
  },
  "historical235_scope": {
    "modules": 18,
    "prior_compiled_modules": 3,
    "prior_compiled_products": 21,
    "remaining_build_plan": 15,
    "first_replay_plan": 18,
    "audit_plan": 29,
    "explicit_arguments": 321,
    "before_products": 336,
    "original_first_replays": 0,
    "original_full_imported_examples": 0,
    "complete_pending_sets": 11,
    "complete_pending_products": 77,
    "partial_products_rejected": 2
  },
  "original235_prefix_validation": "Execute the unchanged archived331b reader from the authenticated original235 packet without main or proof execution. Validate its nested original231/223/218/215/211/208 authority and original235 exact preparation/intake336. Preserve all315 accepted and21 prior pending products. Admit only11 complete original235 sets77; reject both partial ilean files. Current392 fingerprints are a separate epoch; no historical after336 is invented."
}''')

RECEIPT_SCHEMA = "p196-original235-eleven-compiled-admission-v1"
SNAPSHOT_SCHEMA = "p196-original235-eleven-compiled-current392-snapshot-v1"

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def _valid_pin(pin):
    return (isinstance(pin, dict) and set(pin) == {"bytes", "sha256", "computed_git_blob"}
            and isinstance(pin["bytes"], int) and not isinstance(pin["bytes"], bool)
            and pin["bytes"] > 0
            and isinstance(pin["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
            and isinstance(pin["computed_git_blob"], str)
            and re.fullmatch(r"[0-9a-f]{40}", pin["computed_git_blob"]))

def require_bound_admission():
    carrier, original, reviewed = SPEC["future_carrier"], SPEC["original235"], SPEC["report_review"]
    require(carrier == {**original, "directory_name": SPEC["runtime"] + "-compiled235-carrier-donor"},
            "Only the exact original235 physical carrier is allowed")
    require((carrier["source_commit"], carrier["source_tree"], carrier["base_commit"]) == (
                "f8ceef77b16bcad28a312f9a39c077e96d349caa",
                "d88b462eaac652973c2a2ddfb6e60a34176a7876",
                "d467792281e45ec36cc0ee0ff427fa8423a23973")
            and (carrier["run_id"], carrier["job_id"], carrier["run_attempt"]) ==
                (51931218188, 160560451804, 1),
            "Actual original235 source/run identity differs")
    require(carrier["artifact"] == {
                "id": 17906271179,
                "name": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-evidence-51931218188-1",
                "bytes": 1728940939,
                "sha256": "46c5197b268dc6ceeef46e5897d8e129ad6c8bcf5621694afa83632224398603"},
            "Only the unconsumed original235 carrier artifact is permitted")
    require(_valid_pin(carrier["binding_pin"])
            and carrier["expected_bound_payloads"] == 21867
            and carrier["expected_missing"] == sorted(set(carrier["expected_missing"]))
            and len(carrier["expected_missing"]) == 50
            and carrier["expected_custody_errors"] == []
            and carrier["original231_view"] == "original/compiled231-carrier/"
            and all(carrier[key] == carrier["original231_view"] + SPEC["historical235_carrier"][key]
                    for key in ("original223_view", "original218_view", "original215_view",
                                "original211_view", "original208_view"))
            and carrier["native_acceptance"] is False
            and carrier["native_outcomes_required"] is False,
            "Original235 complete carrier identity or nested views differ")
    expected_receipts = {"artifact-bindings.json", "lean/.lake/kernel-replay-ok.json",
                         SPEC["runtime"] + "-compiled-prefix-preparation.json",
                         SPEC["runtime"] + "-compiled-prefix-intake.json",
                         SPEC["runtime"] + "-intake.json", SPEC["runtime"] + "-verification.json"}
    require(set(carrier["raw_receipt_pins"]) == expected_receipts
            and carrier["raw_receipt_pins"]["artifact-bindings.json"] == carrier["binding_pin"]
            and all(_valid_pin(pin) for pin in carrier["raw_receipt_pins"].values()),
            "Original235 exact raw receipt identities differ")
    require(reviewed["raw_report_pin"] == carrier["raw_receipt_pins"][carrier["diagnostic_report"]]
            and reviewed["full_raw_body_reviewed"] is True
            and reviewed["review_git_blob"] == "e53305152b39fc65322d90934adedede1fdc66ea"
            and reviewed["observed_projection"]["phases"]["build"] == reviewed["known_build_phase"]
            and reviewed["observed_projection"]["status"] == "failed"
            and set(reviewed["observed_projection"]["phases"]) == {"rules", "build"}
            and reviewed["known_build_phase"]["status"] == "failed"
            and reviewed["known_build_phase"]["returncode"] == 1,
            "Original235 failed-build status cannot supply replay or audit acceptance")
    require(SPEC["original_modules"] == SPEC["modules"]
            and len(SPEC["modules"]) == 18
            and len(SPEC["selected_modules"]) == 11
            and len(SPEC["selected_product_paths"]) == 77
            and len(SPEC["missing_original_products"]) == 47
            and len(SPEC["missing_original_receipts"]) == 3
            and len(SPEC["rejected_partial_product_paths"]) == 2
            and set(carrier["expected_missing"]) ==
                set(SPEC["missing_original_products"]) | set(SPEC["missing_original_receipts"]),
            "Original235 exact complete77/partial2/missing47+3 partition differs")
    require(set(reviewed["selected_product_records"]) == set(SPEC["selected_product_paths"])
            and set(reviewed["original_pending_module_keys"]) == set(SPEC["selected_modules"])
            and all(value is None for value in reviewed["selected_product_records"].values())
            and all(value is None for value in reviewed["original_pending_module_keys"].values()),
            "Unobserved raw compiled-product identities or pending keys were fabricated")
    require(SPEC["current_core"]["git_blob"] == "c45f102b76910c1f090bbfe1fc8bbd1bc7026ddf"
            and SPEC["current_core"]["target_git_blob"] == "3fb33afcb1284ce86336a11ee69f8db337ae6213"
            and SPEC["historical223_admission"]["git_blob"] == "331b28065a27ec5f4ead19e80eaafc1320cd0abc",
            "Current source and archived authority selection differs")

def _load_exact(root, name, pin, module_name):
    root = Path(root).resolve(strict=True)
    path = root / name
    require(path.is_file() and not path.is_symlink()
            and path.resolve(strict=True).relative_to(root).as_posix() == name,
            "Immutable helper is not a canonical regular file: " + name)
    require(git_blob(path.read_bytes()) == pin, "Immutable helper bytes differ: " + name)
    loader = importlib.util.spec_from_file_location(module_name, path)
    require(loader is not None and loader.loader is not None, "Exact helper loader unavailable")
    module = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(module)
    require(module.__name__ != "__main__", "Historical helper main cannot be selected")
    return module

def load_reader_authority(root):
    row = SPEC["reader_authority"]
    root = Path(root).resolve(strict=True)
    target = root / row["target_path"]
    require(target.is_file() and not target.is_symlink()
            and target.resolve(strict=True).relative_to(root).as_posix() == row["target_path"]
            and git_blob(target.read_bytes()) == row["target_git_blob"],
            "Frozen six-source reader constants changed")
    t = _load_exact(root, row["path"], row["git_blob"], "immutable_six_source_carrier_reader")
    require(t.CARRIER211 == SPEC["original211"]
            and t.CONTINUATION_PRODUCER == SPEC["original208"]
            and t.TARGET_CONSTANTS_BLOB == row["target_git_blob"],
            "Frozen reader original identities changed")
    return t


def _read_bound_directory(directory, reader, descriptor, expected_views, label,
                          acquisition_carrier=None):
    t, p = reader, descriptor
    directory = Path(directory)
    require(directory.is_dir() and not directory.is_symlink(), label + " directory required")
    directory = directory.resolve(strict=True)
    raw = t.regular_bytes(directory, "artifact-bindings.json")
    t.check_pin(raw, p["binding_pin"], label + " complete binding")
    binding = t.parse_json(raw, label + " binding")
    files = binding["files"]
    require(binding["source_commit"] == p["source_commit"]
            and str(binding["run_id"]) == str(p["run_id"])
            and str(binding["run_attempt"]) == str(p["run_attempt"])
            and binding["missing"] == p["expected_missing"]
            and binding["custody_errors"] == p["expected_custody_errors"]
            and binding["preserved_original_view_prefixes"] == expected_views
            and isinstance(files, dict) and len(files) == p["expected_bound_payloads"]
            and "artifact-bindings.json" not in files
            and not (set(files) & set(binding["missing"]))
            and not any(name.startswith(prefix) for name in binding["missing"]
                        for prefix in expected_views.values()),
            label + " identity, inventory or nested views differ")
    if acquisition_carrier is not None:
        require(binding["acquisition_carrier"] == acquisition_carrier,
                label + " historical transport descriptor differs")
    disk = set()
    for path in directory.rglob("*"):
        require(not path.is_symlink(), "Symlink in " + label)
        if path.is_file():
            disk.add(path.relative_to(directory).as_posix())
        else:
            require(path.is_dir(), "Special member in " + label)
    require(disk == set(files) | {"artifact-bindings.json"},
            label + " has an unbound or absent member")
    for name, pin in files.items():
        require(isinstance(name, str) and name == Path(name).as_posix()
                and not Path(name).is_absolute() and ".." not in Path(name).parts
                and isinstance(pin, dict) and set(pin) == {"bytes", "sha256"},
                label + " noncanonical member")
        require(t._c.stream_record(t.safe_path(directory, name)) == pin,
                label + " member bytes differ: " + name)
    for name, pin in p["raw_receipt_pins"].items():
        t.check_pin(t.regular_bytes(directory, name), pin, label + " exact raw receipt: " + name)
    return directory, binding, raw


def read_future_carrier(directory, checkout, reader):
    require_bound_admission()
    t, p = reader, SPEC["future_carrier"]
    directory, binding, raw = _read_bound_directory(directory, t, p, {
        "compiled231_carrier": p["original231_view"],
        "original223": p["original223_view"],
        "original218": p["original218_view"],
        "original215": p["original215_view"],
        "original211": p["original211_view"],
        "continuation202": p["original208_view"],
    }, "Original235 complete transport")
    for name, pin in SPEC["original235_fixed_files"].items():
        require(t.git_blob(t.regular_bytes(directory, name)) == pin,
                "Original235 preserved runtime source differs: " + name)
    row = SPEC["historical223_admission"]
    historical = _load_exact(directory, row["path"], row["git_blob"],
                             "immutable_archived_original235_admission")
    require(historical.SPEC == t.parse_json(t.regular_bytes(directory, row["spec_path"]),
                                          "Immutable original235 admission spec")
            and historical.SPEC["future_carrier"] == SPEC["historical235_carrier"]
            and historical.SPEC["current_core"] == {
                "git_blob": SPEC["historical_core"]["git_blob"],
                "target_git_blob": SPEC["historical_core"]["target_git_blob"],
                "registry_git_blob": SPEC["current_core"]["registry_git_blob"]}
            and historical.SPEC["current_source_blobs"] == SPEC["original_source_blobs"],
            "Archived original235 reader authority was retargeted")
    for name in ("original231", "original223", "original218", "original215",
                 "original211", "original208", "reader_authority"):
        require(historical.SPEC[name] == SPEC[name],
                "Historical original authority differs: " + name)
    nested = historical.read_future_carrier(
        t.safe_path(directory, p["original231_view"].rstrip("/")), checkout, reader)
    prefix = p["original231_view"]
    require({name for name in binding["files"] if name.startswith(prefix)} ==
                {prefix + name for name in nested["carrier_binding"]["files"]}
                | {prefix + "artifact-bindings.json"},
            "The whole original231 carrier subtree was not preserved")
    for name, pin in nested["carrier_binding"]["files"].items():
        require(binding["files"][prefix + name] == pin,
                "Original235 changed a nested original231 member")
    require(nested["carrier"] == directory / p["original231_view"].rstrip("/")
            and nested["directory"] == directory / p["original223_view"].rstrip("/")
            and all(nested[key] == directory / p[view].rstrip("/")
                    for key, view in (("inner218", "original218_view"), ("inner215", "original215_view"),
                                      ("inner211", "original211_view"), ("inner208", "original208_view"))),
            "The nested historical views moved inside original235")
    prior_core = historical.load_original223_core(nested)
    prior = historical.validate_original223(nested, prior_core)
    return {**nested, "directory": directory, "binding": binding, "raw_binding": raw,
            "carrier": directory, "carrier_binding": binding, "carrier_raw_binding": raw,
            "inner231": nested["carrier"], "inner231_binding": nested["carrier_binding"],
            "inner223": nested["directory"], "inner223_binding": nested["binding"],
            "historical223_bundle": nested, "historical223_admission": historical,
            "historical223_core": prior_core, "historical223_validated": prior}

def load_original235_core(bundle):
    directory = bundle["directory"]
    row = SPEC["historical_core"]
    target = directory / row["target_path"]
    require(target.is_file() and not target.is_symlink()
            and git_blob(target.read_bytes()) == row["target_git_blob"],
            "Original235 target constants changed")
    old = _load_exact(directory, row["path"], row["git_blob"], "immutable_original235_eighteen_source")
    require(old.TARGET_CONSTANTS_BLOB == row["target_git_blob"]
            and old.APPLICATION_BLOBS == SPEC["original_source_blobs"]
            and old.APPLICATION_MODULES == SPEC["original_modules"]
            and old.CONTINUATION_PRODUCER == SPEC["original208"]
            and old.CARRIER211 == SPEC["original211"]
            and len(old.APPLICATION_ACCEPTED_MODULES) == 45
            and len(old.APPLICATION_IMPORTED_MODULES) == 3
            and len(old.APPLICATION_OWNER_PINS) == 24
            and len(old.APPLICATION_AUDITS) == 29
            and sum(old.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 321,
            "Immutable original235 source and authority scopes were retargeted")
    prior_core = bundle["historical223_core"]
    for name in (
        "APPLICATION_ACCEPTED_MODULES", "APPLICATION_ACCEPTED_KEYS", "APPLICATION_ACCEPTED_SOURCE_BLOBS",
        "APPLICATION_ACCEPTED_IMPORTS", "APPLICATION_IMPORTED_MODULES", "APPLICATION_IMPORTED_KEYS",
        "APPLICATION_MODULE_DONORS", "APPLICATION_ACCEPTANCE_AUTHORITIES", "APPLICATION_OWNER_PINS",
        "APPLICATION_OWNER_DONORS", "APPLICATION_SUPPORT_FILES", "APPLICATION_KNOWN_ABSENT_KEYS",
        "APPLICATION_RETAINED_NOT_IMPORTED_MODULES", "APPLICATION_PROVENANCE_ONLY_MODULES",
        "CONTINUATION_PRODUCER", "CARRIER211", "CONTROLS", "CONTROL_PINS", "TOOLCHAIN", "LEDGER",
    ):
        require(getattr(old, name) == getattr(prior_core, name),
                "Historical235 and223 accepted authority differs: " + name)
    old.require_application_target_pins()
    return old

def require_current_core(current, old):
    path = Path(current.__file__)
    require(current is not old and current.__name__ != "__main__"
            and path.is_file() and not path.is_symlink()
            and git_blob(path.read_bytes()) == SPEC["current_core"]["git_blob"],
            "Current original235 successor core is not the exact selected source")
    require(current.TARGET_CONSTANTS_BLOB == SPEC["current_core"]["target_git_blob"]
            and current.REGISTRY_BLOB == SPEC["current_core"]["registry_git_blob"]
            and current.APPLICATION_MODULES == SPEC["modules"]
            and current.APPLICATION_BLOBS == SPEC["current_source_blobs"]
            and current.APPLICATION_IMPORTS == SPEC["current_imports"]
            and current.APPLICATION_PACKET == SPEC["packet"]
            and current.APPLICATION_RUNTIME == SPEC["runtime"]
            and current.APPLICATION_PROJECT == SPEC["project"]
            and current.APPLICATION_WORKFLOW == SPEC["workflow"]
            and len(current.APPLICATION_AUDITS) == 29
            and sum(current.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 321,
            "Current exact eighteen-target/full29 source interface differs")
    for name in (
        "PARENT_PACKET", "PARENT_HELPER", "PARENT_HELPER_BLOB", "CONTINUATION_PRODUCER", "CARRIER211",
        "APPLICATION_ACCEPTED_MODULES", "APPLICATION_ACCEPTED_KEYS",
        "APPLICATION_ACCEPTED_SOURCE_BLOBS", "APPLICATION_ACCEPTED_IMPORTS",
        "APPLICATION_IMPORTED_MODULES", "APPLICATION_IMPORTED_KEYS", "APPLICATION_MODULE_DONORS",
        "APPLICATION_ACCEPTANCE_AUTHORITIES", "APPLICATION_OWNER_PINS", "APPLICATION_OWNER_DONORS",
        "APPLICATION_SUPPORT_FILES", "APPLICATION_KNOWN_ABSENT_KEYS", "APPLICATION_RETAINED_NOT_IMPORTED_MODULES",
        "APPLICATION_PROVENANCE_ONLY_MODULES", "PRODUCER_TAGS", "CONTROLS", "CONTROL_PINS",
        "TOOLCHAIN", "LEDGER", "FOUNDATION", "AXIOMS",
    ):
        require(getattr(current, name) == getattr(old, name), "Preserved historical interface changed: " + name)
    require(all(SPEC["current_source_blobs"][module] == SPEC["original_source_blobs"][module]
                for module in SPEC["selected_modules"]), "A reused original235 compiled source changed")
    current.require_application_target_pins()

def report_projection(report):
    names = ("schema", "status", "source_commit", "mode", "base", "toolchain",
             "verification_script_sha256", "verification_support_sha256", "allowed_axioms",
             "requested_build_modules", "requested_audit_projects", "phases", "errors")
    result = {name: copy.deepcopy(report[name]) for name in names}
    result["endpoint_audits"] = copy.deepcopy(report.get("endpoint_audits", {}))
    return result

def validate_original235_report(old, directory, report):
    expected, reviewed = SPEC["original235"], SPEC["report_review"]
    phases = report["phases"]
    require(report_projection(report) == reviewed["observed_projection"],
            "The recovered exact original235 report projection changed")
    require(report["schema"] == 1 and report["status"] == "failed"
            and report["source_commit"] == expected["source_commit"]
            and report["mode"] == "changed" and report["base"] == expected["base_commit"]
            and report["toolchain"] == old.TOOLCHAIN
            and report["verification_script_sha256"] == old.CONTROL_PINS["tools/verify.py"]
            and report["verification_support_sha256"]["lean_source.py"] ==
                old.CONTROL_PINS["tools/lean_source.py"]
            and set(report["allowed_axioms"]) == old.AXIOMS
            and report["requested_build_modules"] == sorted(SPEC["original_modules"])
            and report["requested_audit_projects"] == [SPEC["historical_core"]["project"]]
            and set(phases) == {"rules", "build"}
            and phases["rules"]["status"] == "passed"
            and phases["rules"].get("errors", []) == []
            and phases["build"] == reviewed["known_build_phase"]
            and report["errors"] == ["lake build failed"]
            and not report.get("endpoint_audits"),
            "Original235 is not the pinned failed build before official replay and audit")
    for module in SPEC["original_modules"] + old.APPLICATION_IMPORTED_MODULES:
        raw = old.regular_bytes(directory, old.source_path(module))
        require(report["source_modules_sha256"][module] == old.sha(raw),
                "Original235 report/source binding differs: " + module)
    return {"status": "COMPILED_ONLY_NO_OFFICIAL_FIRST_REPLAY_OR_AUDIT_ACCEPTANCE",
            "original_first_replays": 0, "original_full_source_audits": 0,
            "original_full_imported_examples": 0,
            "build_phase": copy.deepcopy(phases["build"]),
            "raw_report_pinned_before_parse": True,
            "full_raw_body_first_read_during_required_carrier_intake": False,
            "full_raw_body_recovered_before_current_intake": reviewed["review_git_blob"],
            "observed_report_projection": report_projection(report),
            "known_build_phase_source": reviewed["known_build_phase_source"],
            "diagnostic_retention": "FAILED_CANONICAL_REPORT_RETAINS_COMBINED_LAST8000_CHARACTERS_ONLY",
            "earlier_diagnostics_reconstructed": False}

def validate_original235_intake(bundle, old, parent, selected, manifest, intake):
    directory, inner = bundle["directory"], bundle["inner208"]
    raw_manifest = old.regular_bytes(directory, SPEC["historical_core"]["packet"] + "/candidate-inputs.json")
    expected = {
        "schema": "p196-ten-five-nine-nine-eighteen-source-incoming-refinement-application",
        "status": old.APPLICATION_SUCCESS,
        "carrier_commit": SPEC["original235"]["source_commit"],
        "candidate_base_commit": SPEC["original235"]["base_commit"],
        "candidate_manifest": old.record(raw_manifest),
        "target_modules": old.APPLICATION_MODULES,
        "requested_new_audits": old.APPLICATION_AUDITS,
        "explicit_endpoint_argument_counts": old.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
        "complete_source_public_types": old.APPLICATION_PUBLIC_TYPES,
        "public_result_types": old.APPLICATION_RESULT_TYPES,
        "accepted_module_keys": old.APPLICATION_ACCEPTED_KEYS,
        "imported_module_keys": old.APPLICATION_IMPORTED_KEYS,
        "retained_not_imported_modules": old.APPLICATION_RETAINED_NOT_IMPORTED_MODULES,
        "dependency_donors": old.APPLICATION_MODULE_DONORS,
        "acceptance_authorities": old.APPLICATION_ACCEPTANCE_AUTHORITIES,
        "acquisition_carrier": old.carrier_metadata(),
        "carrier_binding": old.record(old.regular_bytes(bundle["inner211"], "artifact-bindings.json")),
        "carrier_raw_receipts": {
            name: old.record(old.regular_bytes(bundle["inner211"], name))
            for name in old.CARRIER211["raw_receipt_pins"]},
        "carrier_original208_view": old.CARRIER211["original208_view"],
        "producers": {"continuation202": old.producer_receipt("continuation202")},
        "original_producer_histories": {"continuation202": old.original_producer_history(parent)},
        "original_bindings": {"continuation202": old.record(old.regular_bytes(inner, "artifact-bindings.json"))},
        "original_raw_receipts": {"continuation202": {
            name: old.record(old.regular_bytes(inner, name))
            for name in old.CONTINUATION_PRODUCER["raw_receipt_pins"]}},
        "used_original_files": {"continuation202": {
            **copy.deepcopy(bundle["inner208_binding"]["files"]),
            "artifact-bindings.json": old.record(old.regular_bytes(inner, "artifact-bindings.json"))}},
        "dependency_original_files": {
            module: {name: old.application_input_path(module, name)
                     for name in [old.source_path(module), *old.build_paths(module)]}
            for module in old.APPLICATION_ACCEPTED_MODULES},
        "known_absent_accepted_ledger_keys": old.APPLICATION_KNOWN_ABSENT_KEYS,
        "provenance_only_modules": old.APPLICATION_PROVENANCE_ONLY_MODULES,
        "target_products_absent": [name for module in SPEC["original_modules"] for name in old.build_paths(module)],
        "target_ledger_entry_absent": True,
    }
    for name, value in expected.items():
        require(intake[name] == value, "Historical original235 intake differs: " + name)
    for name in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                 "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[name] == 0, "Historical restoration executed forbidden work: " + name)
    install = {name: old.record(selected[module][name])
               for module in old.APPLICATION_ACCEPTED_MODULES for name in old.build_paths(module)}
    install[old.LEDGER] = old.record(parent["ledger_raw"])
    require(len(install) == 316 and intake["validated_install_plan"] == intake["installed_original_files"] == install
            and len(intake["installed_dependency_fingerprints"]) == 315
            and set(intake["installed_dependency_fingerprints"]) == set(install) - {old.LEDGER},
            "Historical original235 restored315/316 scope differs")
    for module in old.APPLICATION_ACCEPTED_MODULES:
        for name in [old.source_path(module), *old.build_paths(module)]:
            require(old.regular_bytes(directory, name) == selected[module][name],
                    "Original235 changed an accepted source/product: " + name)
        for name in old.build_paths(module):
            old._c.check_fingerprint(old._t, old.regular_bytes(directory, name),
                                     intake["installed_dependency_fingerprints"][name], name)
    require(old.regular_bytes(directory, old.LEDGER) == parent["ledger_raw"]
            and len(parent["ledger_raw"]) == 7514
            and all(module not in parent["ledger"] for module in SPEC["original_modules"]),
            "Original235 genuine ledger changed or contains a fresh key")
    membership = old.observed_ledger_membership(parent["ledger"])
    absent = [module for module in old.APPLICATION_ACCEPTED_MODULES if not membership[module]["present"]]
    require(intake["observed_ledger_membership"] == membership
            and intake["absent_accepted_ledger_keys"] == absent
            and intake["separately_accepted_keys_absent_from_live_ledger"] ==
                {module: old.APPLICATION_ACCEPTED_KEYS[module] for module in absent}
            and intake["foundation_entry_present_in_original_ledger"] == (old.FOUNDATION in parent["ledger"])
            and intake["live_ledger"] == {
                "donor": "continuation202", "path": old.LEDGER,
                **old.record(parent["ledger_raw"]), "entries_synthesized": 0}
            and intake["preserved_original_ledgers"] == {
                "continuation202": {"path": old.LEDGER,
                                   **old.record(parent["ledger_raw"]), "installed_live": True}},
            "Historical original235 ledger membership differs")
    helper_records = {}
    for tag, row in old.APPLICATION_AUTHORITY_HELPERS.items():
        raw = old.regular_bytes(directory, row["path"])
        require(old.git_blob(raw) == row["git_blob"], "Historical authority helper changed")
        helper_records[tag] = {"path": row["path"], "git_blob": row["git_blob"], **old.record(raw)}
    require(intake["authority_helpers"] == helper_records, "Historical helper receipt differs")
    protected = intake["protected_checkout_files"]
    mandatory = set(old.CONTROLS) | set(old.APPLICATION_OWNER_PINS) | set(old.APPLICATION_SUPPORT_FILES)
    mandatory |= {row["path"] for row in old.APPLICATION_AUTHORITY_HELPERS.values()}
    mandatory |= {old.source_path(module) for module in old.APPLICATION_ACCEPTED_MODULES}
    mandatory |= set(SPEC["original_fixed_files"])
    mandatory |= {row["path"] for row in manifest["imported_audit_inputs"]}
    mandatory |= {row["source_path"] for row in manifest["targets"]}
    mandatory |= {row["source_checkpoint_path"] for row in manifest["targets"]}
    require(mandatory <= set(protected) and set(protected) <= set(bundle["binding"]["files"]),
            "Original235 protected-source coverage has an unrecorded omission")
    for name, identity in protected.items():
        old.check_record(old.regular_bytes(directory, name), identity, "Original235 protected source: " + name)
    require(isinstance(intake["protected_absent_agents_files"], list),
            "Original235 absent-instruction record differs")
    return install


def validate_original235_prefix(bundle, old, manifest, intake, prior):
    directory, historical = bundle["directory"], bundle["historical223_admission"]
    runtime = SPEC["historical_core"]["runtime"]
    manifest_raw = old.regular_bytes(directory, SPEC["historical_core"]["packet"] + "/candidate-inputs.json")
    intake_raw = old.regular_bytes(directory, runtime + "-intake.json")
    prep_name, prefix_name = runtime + "-compiled-prefix-preparation.json", runtime + "-compiled-prefix-intake.json"
    prep_raw, prefix_raw = old.regular_bytes(directory, prep_name), old.regular_bytes(directory, prefix_name)
    for name, raw in ((prep_name, prep_raw), (prefix_name, prefix_raw)):
        old.check_pin(raw, SPEC["original235"]["raw_receipt_pins"][name], "Original235 exact prefix receipt: " + name)
    prepared = old.parse_json(prep_raw, "Original235 historical preparation")
    prefix = old.parse_json(prefix_raw, "Original235 historical twenty-one-object admission")
    helper_pins = {
        "restore_inputs.py": SPEC["historical_core"]["git_blob"],
        "admit_compiled223.py": SPEC["historical223_admission"]["git_blob"],
        "target_constants.py": SPEC["historical_core"]["target_git_blob"],
    }
    original_path = Path(prepared["carrier_directory"])
    carrier = SPEC["historical235_carrier"]
    require(original_path.is_absolute() and ".." not in original_path.parts
            and str(original_path).startswith("/home/runner/work/")
            and original_path.name == carrier["directory_name"],
            "Historical preparation directory is not its recorded GitHub-hosted original231 transport")
    expected_preparation = {
        "schema": "p196-original223-three-compiled-preparation-v1",
        "status": "EXACT_ORIGINAL223_AND_NESTED_AUTHORITIES_AUTHENTICATED",
        "source_commit": SPEC["original235"]["source_commit"],
        "current_manifest": old.record(manifest_raw),
        "immutable_helpers": helper_pins,
        "future_carrier": carrier,
        "future_binding": old.record(prior["bundle"]["carrier_raw_binding"]),
        "original223_binding": prior["receipt"]["original223_binding"],
        "original218_binding": prior["receipt"]["original218_binding"],
        "original215_binding": prior["receipt"]["original215_binding"],
        "original211_binding": prior["receipt"]["original211_binding"],
        "original208_binding": prior["receipt"]["original208_binding"],
        "carrier_directory": str(original_path),
        "original223_directory": str(original_path / carrier["original223_view"].rstrip("/")),
        "original218_directory": str(original_path / carrier["original218_view"].rstrip("/")),
        "original215_directory": str(original_path / carrier["original215_view"].rstrip("/")),
        "original211_directory": str(original_path / carrier["original211_view"].rstrip("/")),
        "logical208_directory": str(original_path / carrier["original208_view"].rstrip("/")),
        "logical208_view": carrier["original208_view"],
        "original_admission": prior["receipt"],
        "accepted_modules": 45, "accepted_products": 315,
        "compiled_pending_modules": 3, "compiled_pending_products": 21,
        "first_replays_pending": 18, "full_source_audits_pending": 29,
        "archive_acquisitions_by_helper": 0, "archive_zip_hash_checked_by_helper": False,
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "kernel_replay_invocations": 0,
    }
    require(prepared == expected_preparation, "Original235 historical preparation semantics differ")
    expected_prefix = {
        "schema": "p196-original223-three-compiled-continuation-intake-v1",
        "status": "THREE_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_EIGHTEEN_FIRST_REPLAYS_PENDING",
        "source_commit": SPEC["original235"]["source_commit"],
        "current_manifest": old.record(manifest_raw),
        "current_accepted_intake": old.record(intake_raw),
        "preparation_receipt": old.record(prep_raw),
        "immutable_helpers": helper_pins,
        "admission": prior["receipt"],
        "copy_plan_records": prior["receipt"]["original_product_records"],
        "original_pending_module_keys": prior["receipt"]["original_pending_module_keys"],
        "snapshot": prefix["snapshot"], "before": prefix["before"], "copied_products": 21,
        "compiler_invocations": 0, "kernel_replay_invocations": 0,
        "ledger_entries_synthesized": 0, "source_overwrites": 0,
    }
    require(prefix == expected_prefix, "Original235 historical twenty-one-object intake differs")
    snapshot = prefix["snapshot"]
    pending = snapshot["installed_pending_fingerprints"]
    expected_snapshot = {
        "schema": historical.SNAPSHOT_SCHEMA, "status": "EXACT336_FINGERPRINTS_BEFORE_NATIVE",
        "current_source_commit": SPEC["original235"]["source_commit"],
        "current_base_commit": SPEC["original235"]["base_commit"],
        "current_manifest_record": old.record(manifest_raw),
        "original223_binding": prior["receipt"]["original223_binding"],
        "future_transport_binding": prior["receipt"]["future_transport_binding"],
        "original_pending_module_keys": prior["receipt"]["original_pending_module_keys"],
        "original_product_records": prior["receipt"]["original_product_records"],
        "accepted_product_fingerprints": intake["installed_dependency_fingerprints"],
        "installed_pending_fingerprints": pending,
        "protected_checkout_files": snapshot["protected_checkout_files"],
        "protected_absent_agents_files": intake["protected_absent_agents_files"],
        "genuine_ledger": old.record(prior["ledger_raw"]),
        "expected_final_new_modules": SPEC["original_modules"],
        "historical_original223_after336_claimed": False,
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }
    require(snapshot == expected_snapshot and len(pending) == 21
            and set(pending) == set(prior["selected_products"]),
            "Original235 historical336 before-snapshot differs")
    for name, fingerprint in pending.items():
        raw = old.regular_bytes(directory, name)
        require(raw == prior["selected_products"][name],
                "Original235 regenerated or changed an original223 compiled product: " + name)
        old._c.check_fingerprint(old._t, raw, fingerprint, name)
    protected = snapshot["protected_checkout_files"]
    require(set(intake["protected_checkout_files"]) <= set(protected)
            and set(protected) <= set(bundle["binding"]["files"]),
            "Original235 prefix protected-source coverage differs")
    for name, identity in intake["protected_checkout_files"].items():
        require(protected[name] == identity, "Historical prefix changed an intake source identity")
    for name, identity in protected.items():
        old.check_record(old.regular_bytes(directory, name), identity, "Original235 historical protected source")
    require(prefix["before"] == {
        "status": "ORIGINAL336_PRESERVATION_PASSED_BEFORE",
        "preserved_accepted_products": 315, "preserved_compiled_pending_products": 21,
        "original_pending_module_keys": prior["receipt"]["original_pending_module_keys"],
        "final_new_module_keys": {}, "final_product_records": {},
        "genuine_baseline_ledger": old.record(prior["ledger_raw"]),
        "current_ledger": old.record(prior["ledger_raw"]),
        "first_replay_and_full_audit_acceptance": "CURRENT_CANONICAL_AND_FULL_IMPORTED_AUDITS_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }, "Original235 historical before-preservation result differs")
    return {"preparation": old.record(prep_raw), "intake": old.record(prefix_raw),
            "prior223_admission": prior["receipt"],
            "original223_products_identical_in_original235": 21,
            "historical_before_fingerprints_validated": 336,
            "historical_after336_stats_claimed": False,
            "historical_first_replays_or_audit_acceptance_claimed": False}

def validate_original235(bundle, old):
    directory = bundle["directory"]
    checkout = bundle["checkout"]
    for name, pin in SPEC["original_fixed_files"].items():
        require(old.git_blob(old.regular_bytes(directory, name)) == pin,
                "Original235 fixed source/registry route differs: " + name)
    manifest_raw = old.regular_bytes(directory, SPEC["historical_core"]["packet"] + "/candidate-inputs.json")
    manifest = old.parse_json(manifest_raw, "Original235 complete bound manifest")
    require(old.git_blob(manifest_raw) == SPEC["historical_core"]["bound_manifest_git_blob"]
            and manifest == old.expected_manifest(SPEC["historical_core"]["git_blob"],
                                              SPEC["original235"]["base_commit"]),
            "Original235 historical manifest changed")
    for name in old.CONTROLS:
        require(old.regular_bytes(directory, name) == old.regular_bytes(checkout, name),
                "Original235/current canonical control differs: " + name)
    prior = bundle["historical223_validated"]
    parent = prior["parent"]
    old.load_authorities(directory)
    parser = old.load_pinned_parser(directory)
    selected_old = prior["selected_old"]
    intake_name = SPEC["historical_core"]["runtime"] + "-intake.json"
    intake_raw = old.regular_bytes(directory, intake_name)
    old.check_pin(intake_raw, SPEC["original235"]["raw_receipt_pins"][intake_name],
                  "Original235 exact restoration receipt")
    intake = old.parse_json(intake_raw, "Original235 successful restoration")
    install_records = validate_original235_intake(bundle, old, parent, selected_old, manifest, intake)
    prefix_authority = validate_original235_prefix(bundle, old, manifest, intake, prior)
    selected_sources = {}
    for row in manifest["targets"]:
        module = row["module"]
        raw = old.regular_bytes(directory, row["source_path"])
        require(old.git_blob(raw) == SPEC["original_source_blobs"][module]
                and raw == old.regular_bytes(directory, row["source_checkpoint_path"])
                and parser.imports(raw.decode("utf-8")) == SPEC["imports"][module]
                and old.declared_audits(module, raw) == old.APPLICATION_SOURCE_AUDITS[module],
                "Original235 source/checkpoint/import/print differs: " + module)
        old.require_application_audit_contract(manifest, module, raw)
        if module in SPEC["selected_modules"]:
            selected_sources[row["source_path"]] = raw
            require(all(dep not in SPEC["original_modules"] or dep in SPEC["selected_modules"]
                        for dep in SPEC["imports"][module]),
                    "A selected compiled object depends on a failed original235 target")
    for row in manifest["imported_audit_inputs"]:
        require(old.git_blob(old.regular_bytes(directory, row["path"])) == row["git_blob"],
                "Original235 complete imported-example source changed")
    for name, pin in {**old.APPLICATION_OWNER_PINS, **old.APPLICATION_SUPPORT_FILES}.items():
        raw = old.regular_bytes(directory, name)
        require(old.git_blob(raw) == pin and raw == old.regular_bytes(bundle["inner208"], name),
                "Original235 retained ownership/support differs: " + name)
    report_name = SPEC["original235"]["diagnostic_report"]
    report_raw = old.regular_bytes(directory, report_name)
    old.check_pin(report_raw, SPEC["report_review"]["raw_report_pin"], "Exact reviewed original235 report")
    report = old.parse_json(report_raw, "Original235 failed canonical report")
    failed = validate_original235_report(old, directory, report)
    all_fresh = {name for module in SPEC["original_modules"] for name in old.build_paths(module)}
    present = set(bundle["binding"]["files"]) & all_fresh
    require(present == set(SPEC["selected_product_paths"]) | set(SPEC["rejected_partial_product_paths"])
            and set(SPEC["missing_original_products"]) == all_fresh - present
            and set(SPEC["missing_original_receipts"]).isdisjoint(bundle["binding"]["files"]),
            "Original235 complete77/rejected2/missing47 partition differs")
    products, pending_keys = {}, {}
    for module in SPEC["selected_modules"]:
        for name in old.build_paths(module):
            raw = old.regular_bytes(directory, name)
            old.check_record(raw, bundle["binding"]["files"][name],
                             "Original235 exact compiled pending product: " + name)
            products[name] = raw
        stem = old.object_stem(module)
        pending_keys[module] = old.replay_key(products[stem + ".olean"], products[stem + ".trace"])
    for module, key in prior["receipt"]["original_pending_module_keys"].items():
        require(pending_keys[module] == key, "An original223 pending same-object key changed in235")
    require(len(products) == 77 and len(pending_keys) == 11 and len(selected_sources) == 11
            and set(products) == set(SPEC["selected_product_paths"])
            and not (set(products) & set(SPEC["rejected_partial_product_paths"]))
            and all(module not in parent["ledger"] for module in SPEC["modules"]),
            "Original235 pending admission count or genuine-ledger scope differs")
    observed_records = {name: old.record(raw) for name, raw in products.items()}
    for name, pinned in SPEC["report_review"]["selected_product_records"].items():
        require(name in observed_records and (pinned is None or observed_records[name] == pinned),
                "A separately reviewed compiled-product identity differs")
    for module, pinned in SPEC["report_review"]["original_pending_module_keys"].items():
        require(module in pending_keys and (pinned is None or pending_keys[module] == pinned),
                "A separately reviewed pending same-object key differs")
    receipt = {
        "schema": RECEIPT_SCHEMA,
        "status": "ELEVEN_ORIGINAL_COMPILED_SETS_AUTHENTICATED_ALL_EIGHTEEN_FIRST_REPLAYS_PENDING",
        "future_transport": copy.deepcopy(SPEC["future_carrier"]),
        "future_transport_binding": old.record(bundle["carrier_raw_binding"]),
        "original231_failure": {**old.record(bundle["original231_failure_raw"]),
                                "computed_git_blob": old.git_blob(bundle["original231_failure_raw"])},
        "original231_native_started": False,
        "original235": copy.deepcopy(SPEC["original235"]),
        "original235_binding": old.record(old.regular_bytes(directory, "artifact-bindings.json")),
        "original231_binding": old.record(old.regular_bytes(bundle["inner231"], "artifact-bindings.json")),
        "original223_binding": old.record(old.regular_bytes(bundle["inner223"], "artifact-bindings.json")),
        "original218_binding": old.record(old.regular_bytes(bundle["inner218"], "artifact-bindings.json")),
        "original215_binding": old.record(old.regular_bytes(bundle["inner215"], "artifact-bindings.json")),
        "historical223_prefix_authority": prefix_authority,
        "original211_binding": old.record(old.regular_bytes(bundle["inner211"], "artifact-bindings.json")),
        "original208_binding": old.record(old.regular_bytes(bundle["inner208"], "artifact-bindings.json")),
        "original_report": old.record(report_raw),
        "original_report_review": SPEC["report_review"]["review_git_blob"],
        "original_report_first_raw_validation": failed["raw_report_pinned_before_parse"],
        "original_restore_receipt": old.record(intake_raw),
        "original_failure": failed,
        "original_intake_histories": copy.deepcopy(intake["original_producer_histories"]),
        "selected_modules": list(SPEC["selected_modules"]),
        "selected_source_git_blobs": {module: SPEC["original_source_blobs"][module]
                                      for module in SPEC["selected_modules"]},
        "selected_source_records": {name: old.record(raw) for name, raw in selected_sources.items()},
        "original_product_records": observed_records,
        "original_pending_module_keys": pending_keys,
        "rejected_partial_products": {
            name: old.record(old.regular_bytes(directory, name))
            for name in SPEC["rejected_partial_product_paths"]},
        "all_original_missing_paths": list(bundle["binding"]["missing"]),
        "first_replay_required_modules": list(SPEC["modules"]),
        "accepted_module_keys_added": {},
        "genuine_ledger": {"path": old.LEDGER, **old.record(parent["ledger_raw"])},
        "historical_after315_stat_claimed": False,
        "historical_after336_stat_claimed": False,
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "kernel_replay_invocations": 0,
    }
    return {"receipt": receipt, "bundle": bundle, "manifest": manifest, "intake": intake,
            "report": report, "parent": parent, "parser": parser,
            "ledger": parent["ledger"], "ledger_raw": parent["ledger_raw"],
            "selected_sources": selected_sources, "selected_products": products,
            "selected_old": selected_old, "original_install_records": install_records}


def check_current_restore(root, validated, current_intake, current_manifest, old, current, after_native=False):
    root = Path(root).resolve(strict=True)
    require_current_core(current, old)
    manifest_raw = current.regular_bytes(root, SPEC["packet"] + "/candidate-inputs.json")
    require(current_manifest == current.parse_json(manifest_raw, "Current continuation manifest")
            and isinstance(current_manifest["base_commit"], str)
            and re.fullmatch(r"[0-9a-f]{40}", current_manifest["base_commit"])
            and current_manifest == current.expected_manifest(
                SPEC["current_core"]["git_blob"], current_manifest["base_commit"]),
            "Current complete manifest is not bound to the selected core")
    changed_fields = {
        "base_commit", "targets", "registry_path", "registry_key", "workflow_path", "endpoints",
        "imported_audit_inputs", "audit_explicit_argument_counts", "audit_public_types",
        "audit_result_types", "source_audit_declarations", "fresh_module_dependencies",
        "expected_fresh_modules", "expected_fresh_replays", "expected_audited_endpoints",
        "authority_helper_blobs", "source_peer_indexes", "restorer_source_git_blob",
    }
    require(set(current_manifest) == set(validated["manifest"])
            and len(current_manifest) == 39,
            "Current/historical manifest field coverage differs")
    for name in set(current_manifest) - changed_fields:
        require(current_manifest[name] == validated["manifest"][name],
                "Current manifest changed an original custody/resource field: " + name)
    expected_current = {
        "target_modules": current.APPLICATION_MODULES,
        "requested_new_audits": current.APPLICATION_AUDITS,
        "explicit_endpoint_argument_counts": current.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
        "complete_source_public_types": current.APPLICATION_PUBLIC_TYPES,
        "public_result_types": current.APPLICATION_RESULT_TYPES,
        "target_products_absent": [name for module in SPEC["modules"] for name in current.build_paths(module)],
    }
    for name, value in expected_current.items():
        require(current_intake[name] == value, "Current exact target/type receipt differs: " + name)
    require(current_intake["schema"] == "p196-ten-five-nine-nine-eighteen-source-incoming-refinement-application"
            and current_intake["status"] == current.APPLICATION_SUCCESS
            and current_intake["carrier_commit"] == os.environ["GITHUB_SHA"]
            and current_intake["candidate_base_commit"] == current_manifest["base_commit"]
            and current_intake["candidate_manifest"] == current.record(manifest_raw),
            "Current315 restoration identity differs")
    for name in (
        "accepted_module_keys",
        "imported_module_keys", "retained_not_imported_modules", "dependency_donors",
        "acceptance_authorities", "producers", "original_producer_histories", "original_bindings",
        "original_raw_receipts", "used_original_files", "dependency_original_files",
        "known_absent_accepted_ledger_keys", "observed_ledger_membership",
        "absent_accepted_ledger_keys", "separately_accepted_keys_absent_from_live_ledger",
        "preserved_original_ledgers", "foundation_entry_present_in_original_ledger",
        "live_ledger", "target_ledger_entry_absent", "provenance_only_modules",
        "acquisition_carrier", "carrier_binding", "carrier_raw_receipts", "carrier_original208_view",
    ):
        require(current_intake[name] == validated["intake"][name],
                "Current restoration changed historical authority/full type: " + name)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(current_intake[counter] == 0, "Current restoration performed forbidden work")
    require(current_intake["validated_install_plan"] == current_intake["installed_original_files"]
            == validated["original_install_records"]
            and set(current_intake["installed_dependency_fingerprints"]) ==
                set(validated["intake"]["installed_dependency_fingerprints"])
            and len(current_intake["installed_dependency_fingerprints"]) == 315,
            "Current315 restoration records differ")
    require(isinstance(after_native, bool), "The explicit ledger phase must be boolean")
    ledger_raw = old.regular_bytes(root, old.LEDGER)
    if not after_native:
        require(ledger_raw == validated["ledger_raw"],
                "The exact genuine7514 ledger changed before native")
    else:
        current_ledger = old.parse_json(ledger_raw, "Current post-native ledger")
        new_keys = {
            module: old.replay_key(old.regular_bytes(root, old.object_stem(module) + ".olean"),
                                   old.regular_bytes(root, old.object_stem(module) + ".trace"))
            for module in SPEC["modules"]}
        require(len(new_keys) == 18 and not (set(validated["ledger"]) & set(new_keys))
                and current_ledger == {**validated["ledger"], **new_keys}
                and all(new_keys[module] == key for module, key
                        in validated["receipt"]["original_pending_module_keys"].items()),
                "Post-native ledger is not genuine7514 plus eighteen same-object keys")
    for name, fingerprint in current_intake["installed_dependency_fingerprints"].items():
        require(old.installed_file_fingerprint(root, name) == fingerprint,
                "A current restored original product changed: " + name)
        old.check_record(old.regular_bytes(root, name), validated["original_install_records"][name], name)
    helper_records = {}
    for tag, row in current.APPLICATION_AUTHORITY_HELPERS.items():
        raw = current.regular_bytes(root, row["path"])
        require(current.git_blob(raw) == row["git_blob"], "Current authority helper differs")
        helper_records[tag] = {"path": row["path"], "git_blob": row["git_blob"], **current.record(raw)}
    require(current_intake["authority_helpers"] == helper_records, "Current helper receipt differs")
    protected = current_intake["protected_checkout_files"]
    required = set(current.CONTROLS) | set(current.APPLICATION_OWNER_PINS) | set(current.APPLICATION_SUPPORT_FILES)
    required |= {row["path"] for row in current.APPLICATION_AUTHORITY_HELPERS.values()}
    required |= {current.source_path(module) for module in current.APPLICATION_ACCEPTED_MODULES}
    required |= {row["source_path"] for row in current_manifest["targets"]}
    required |= {row["source_checkpoint_path"] for row in current_manifest["targets"]}
    required |= {row["path"] for row in current_manifest["imported_audit_inputs"]}
    required |= {current_manifest["registry_path"], current_manifest["workflow_path"],
                 SPEC["packet"] + "/restore_inputs.py", SPEC["packet"] + "/candidate-inputs.json"}
    require(required <= set(protected), "Current protected-source coverage is incomplete")
    for name, identity in protected.items():
        current.check_record(current.regular_bytes(root, name), identity, "Current protected source: " + name)
    for name in current_intake["protected_absent_agents_files"]:
        require(not current.safe_path(root, name).exists() and not current.safe_path(root, name).is_symlink(),
                "Current instruction absence changed")
    for row in current_manifest["targets"]:
        module = row["module"]
        raw = current.regular_bytes(root, row["source_path"])
        require(current.git_blob(raw) == SPEC["current_source_blobs"][module]
                and raw == current.regular_bytes(root, row["source_checkpoint_path"])
                and validated["parser"].imports(raw.decode("utf-8")) == current.APPLICATION_IMPORTS[module]
                and current.declared_audits(module, raw) == current.APPLICATION_SOURCE_AUDITS[module],
                "Current repaired source/checkpoint/import/print differs")
        current.require_application_audit_contract(current_manifest, module, raw)
    for row in current_manifest["imported_audit_inputs"]:
        require(current.git_blob(current.regular_bytes(root, row["path"])) == row["git_blob"],
                "Current full imported-example input changed")
    registry_raw = current.regular_bytes(root, current_manifest["registry_path"])
    require(current.git_blob(registry_raw) == SPEC["current_core"]["registry_git_blob"],
            "The exact current full18/29 registry differs")
    registry = current.parse_json(registry_raw, "Current eighteen-source incoming registry")
    require(list(registry) == [SPEC["project"]], "Current registry owner differs")
    entry = registry[SPEC["project"]]
    require(entry["roots"] == entry["modules"] == SPEC["modules"]
            and entry["endpoints"] == current.APPLICATION_AUDITS
            and entry["endpoint_modules"] == {
                endpoint: module for module in SPEC["modules"]
                for endpoint in current.APPLICATION_ENDPOINTS[module]},
            "Current full29 registry endpoints differ")
    return True

def validate_copy_plan(root, validated, current_intake, current_manifest, old, current):
    check_current_restore(root, validated, current_intake, current_manifest, old, current)
    for module in SPEC["modules"]:
        for name in old.build_paths(module):
            require(not old.safe_path(root, name).exists() and not old.safe_path(root, name).is_symlink(),
                    "Fresh target path exists before original77 admission: " + name)
    require(set(validated["selected_products"]) == set(SPEC["selected_product_paths"])
            and len(validated["selected_products"]) == 77
            and old.LEDGER not in validated["selected_products"]
            and not (set(validated["selected_products"]) & set(SPEC["rejected_partial_product_paths"])),
            "Copy plan is not exactly eleven complete original235 product sets")
    return {"status": "EXACT77_COPY_PLAN_READY_NO_FILES_WRITTEN",
            "files": dict(validated["selected_products"]),
            "records": dict(validated["receipt"]["original_product_records"]),
            "original_pending_module_keys": dict(validated["receipt"]["original_pending_module_keys"]),
            "rejected_partial_paths": list(SPEC["rejected_partial_product_paths"]),
            "ledger_write_permitted": False, "source_write_permitted": False,
            "first_replays_pending": list(SPEC["modules"])}

def snapshot_preservation(root, validated, current_intake, current_manifest, old, current):
    root = Path(root).resolve(strict=True)
    check_current_restore(root, validated, current_intake, current_manifest, old, current)
    pending = {}
    for name, raw in validated["selected_products"].items():
        require(old.regular_bytes(root, name) == raw, "Original77 installed bytes differ")
        pending[name] = old.installed_file_fingerprint(root, name)
    require(len(pending) == 77 and len(current_intake["installed_dependency_fingerprints"]) == 315,
            "Current392 snapshot scope differs")
    remaining = [name for module in SPEC["modules"] if module not in SPEC["selected_modules"]
                 for name in old.build_paths(module)]
    require(len(remaining) == 49, "Exactly seven remaining seven-product sets are required")
    for name in remaining:
        require(not old.safe_path(root, name).exists() and not old.safe_path(root, name).is_symlink(),
                "A failed or unbuilt target product was admitted")
    protected = dict(current_intake["protected_checkout_files"])
    for path in (root / SPEC["packet"]).rglob("*"):
        require(not path.is_symlink(), "Current packet contains a symlink")
        if path.is_file():
            protected[path.relative_to(root).as_posix()] = old.record(path.read_bytes())
    return {
        "schema": SNAPSHOT_SCHEMA, "status": "EXACT392_FINGERPRINTS_BEFORE_NATIVE",
        "current_source_commit": current_intake["carrier_commit"],
        "current_base_commit": current_manifest["base_commit"],
        "current_manifest_record": current.record(current.regular_bytes(root, SPEC["packet"] + "/candidate-inputs.json")),
        "original235_binding": validated["receipt"]["original235_binding"],
        "future_transport_binding": validated["receipt"]["future_transport_binding"],
        "original_pending_module_keys": dict(validated["receipt"]["original_pending_module_keys"]),
        "original_product_records": dict(validated["receipt"]["original_product_records"]),
        "accepted_product_fingerprints": dict(current_intake["installed_dependency_fingerprints"]),
        "installed_pending_fingerprints": pending,
        "protected_checkout_files": protected,
        "protected_absent_agents_files": list(current_intake["protected_absent_agents_files"]),
        "genuine_ledger": old.record(validated["ledger_raw"]),
        "expected_final_new_modules": list(SPEC["modules"]),
        "historical_original235_after336_claimed": False,
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }


def validate_preservation(root, validated, snapshot, old, current, after=False):
    root = Path(root).resolve(strict=True)
    require_current_core(current, old)
    accepted, pending = snapshot["accepted_product_fingerprints"], snapshot["installed_pending_fingerprints"]
    require(snapshot["schema"] == SNAPSHOT_SCHEMA
            and snapshot["status"] == "EXACT392_FINGERPRINTS_BEFORE_NATIVE"
            and snapshot["current_source_commit"] == os.environ["GITHUB_SHA"]
            and isinstance(snapshot["current_base_commit"], str)
            and re.fullmatch(r"[0-9a-f]{40}", snapshot["current_base_commit"])
            and snapshot["current_manifest_record"] ==
                old.record(old.regular_bytes(root, SPEC["packet"] + "/candidate-inputs.json"))
            and snapshot["original235_binding"] == validated["receipt"]["original235_binding"]
            and snapshot["future_transport_binding"] == validated["receipt"]["future_transport_binding"]
            and snapshot["original_pending_module_keys"] == validated["receipt"]["original_pending_module_keys"]
            and snapshot["original_product_records"] == validated["receipt"]["original_product_records"]
            and snapshot["genuine_ledger"] == old.record(validated["ledger_raw"])
            and set(accepted) == set(validated["intake"]["installed_dependency_fingerprints"])
            and len(accepted) == 315 and len(pending) == 77
            and set(pending) == set(SPEC["selected_product_paths"])
            and not (set(accepted) & set(pending))
            and snapshot["expected_final_new_modules"] == SPEC["modules"]
            and snapshot["historical_original235_after336_claimed"] is False
            and snapshot["source_overwrites"] == snapshot["ledger_entries_synthesized"] == 0,
            "Current392 preservation snapshot differs")
    for name, fingerprint in {**accepted, **pending}.items():
        require(old.installed_file_fingerprint(root, name) == fingerprint,
                "An accepted or reused compiled product was regenerated: " + name)
        identity = (validated["receipt"]["original_product_records"][name] if name in pending
                    else validated["original_install_records"][name])
        old.check_record(old.regular_bytes(root, name), identity, "Preserved original product: " + name)
    for name, identity in snapshot["protected_checkout_files"].items():
        old.check_record(old.regular_bytes(root, name), identity, "Preserved current source/control: " + name)
    for name in snapshot["protected_absent_agents_files"]:
        require(not old.safe_path(root, name).exists() and not old.safe_path(root, name).is_symlink(),
                "Continuation created an instruction file")
    baseline = validated["ledger"]
    raw = old.regular_bytes(root, old.LEDGER)
    final = old.parse_json(raw, "Current genuine ledger")
    final_products = {}
    if not after:
        require(raw == validated["ledger_raw"] and final == baseline
                and all(module not in baseline for module in SPEC["modules"]),
                "The genuine7514 ledger changed before native")
        for module in SPEC["modules"]:
            if module not in SPEC["selected_modules"]:
                for name in old.build_paths(module):
                    require(not old.safe_path(root, name).exists() and not old.safe_path(root, name).is_symlink(),
                            "A remaining source product appeared before native")
        new_keys = {}
    else:
        for module in old.APPLICATION_ACCEPTED_MODULES + SPEC["modules"]:
            for name in old.build_paths(module):
                final_products[name] = old.record(old.regular_bytes(root, name))
        require(len(final_products) == 441, "Final315 plus126 product coverage differs")
        new_keys = {
            module: old.replay_key(old.regular_bytes(root, old.object_stem(module) + ".olean"),
                                   old.regular_bytes(root, old.object_stem(module) + ".trace"))
            for module in SPEC["modules"]}
        for module, key in validated["receipt"]["original_pending_module_keys"].items():
            require(new_keys[module] == key, "A reused original pending same-object key changed")
        require(set(final) == set(baseline) | set(new_keys)
                and not (set(baseline) & set(new_keys))
                and all(final[module] == key for module, key in baseline.items())
                and all(final[module] == key for module, key in new_keys.items()),
                "Final ledger is not genuine7514 plus exactly eighteen FIRST keys")
    return {
        "status": "ORIGINAL392_PRESERVATION_PASSED_AFTER" if after else "ORIGINAL392_PRESERVATION_PASSED_BEFORE",
        "preserved_accepted_products": 315, "preserved_compiled_pending_products": 77,
        "original_pending_module_keys": dict(validated["receipt"]["original_pending_module_keys"]),
        "final_new_module_keys": new_keys, "final_product_records": final_products,
        "genuine_baseline_ledger": old.record(validated["ledger_raw"]), "current_ledger": old.record(raw),
        "first_replay_and_full_audit_acceptance": "CURRENT_CANONICAL_AND_FULL_IMPORTED_AUDITS_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }

def validate_canonical_completion(root, validated, snapshot, manifest, report, log_text, old, current):
    after = validate_preservation(root, validated, snapshot, old, current, after=True)
    current.validate_report(report, snapshot["current_source_commit"])
    require(report["source_commit"] == snapshot["current_source_commit"]
            and report["source_commit"] != SPEC["original235"]["source_commit"]
            and manifest == current.parse_json(
                current.regular_bytes(root, SPEC["packet"] + "/candidate-inputs.json"), "Current bound manifest")
            and report["mode"] == "changed"
            and report["base"] == manifest["base_commit"] == snapshot["current_base_commit"]
            and report["requested_build_modules"] == sorted(SPEC["modules"])
            and report["requested_audit_projects"] == [SPEC["project"]]
            and report["phases"]["build"]["selected_module_count"] == 18,
            "Current canonical original235 continuation identity/scope differs")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 18
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == after["final_new_module_keys"]
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 29,
            "All eighteen FIRST replays and twenty-nine full source audits are required")
    audit = report["endpoint_audits"][SPEC["project"]]
    require(audit["requested"] == current.APPLICATION_AUDITS
            and set(audit["observed_axioms"]) == set(current.APPLICATION_AUDITS)
            and all(isinstance(axioms, list) and set(axioms) <= current.AXIOMS
                    for axioms in audit["observed_axioms"].values()),
            "Current complete29 axiom results differ")
    for module in SPEC["modules"] + current.APPLICATION_IMPORTED_MODULES:
        require(report["source_modules_sha256"][module] ==
                current.sha(current.regular_bytes(root, current.source_path(module))),
                "Current canonical source binding differs")
    require(isinstance(log_text, str), "Current canonical log text is required")
    verbs = ("Built ", "Rebuilt ", "Building ", "Compiling ")
    compiled_lines = [line for line in log_text.splitlines() if any(verb in line for verb in verbs)]
    def has_module(line, module):
        return re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_.])", line)
    repeated = [line for line in compiled_lines
                if any(has_module(line, module)
                       for module in current.APPLICATION_ACCEPTED_MODULES + SPEC["selected_modules"])]
    require(not repeated, "An accepted or reused compiled original was compiled again")
    remaining = [module for module in SPEC["modules"] if module not in SPEC["selected_modules"]]
    require(len(remaining) == 7
            and len(after["final_product_records"]) == 441,
            "Seven initially absent complete product sets must be produced by the successful canonical build")
    # tools/verify.py displays at most4000 characters per captured stream.
    # Missing log lines are not substituted for the full pre/post product evidence.
    observed_new_builds = [module for module in remaining
                          if any(has_module(line, module) for line in compiled_lines)]
    return {
        "schema": "p196-original235-eleven-compiled-canonical-continuation-v1",
        "status": "ELEVEN_ORIGINAL_BUILDS_PRESERVED_EIGHTEEN_FIRST_REPLAYS_PASSED",
        "source_commit": report["source_commit"],
        "original_source_commit": SPEC["original235"]["source_commit"],
        "original_run_id": SPEC["original235"]["run_id"],
        "preservation": after, "reused_source_builds": 11, "remaining_source_builds": 7,
        "first_official_replays": 18, "full_source_audits": 29, "explicit_arguments": 321,
        "unexpected_original_compilations": repeated,
        "observed_new_compilation_modules_in_displayed_log": observed_new_builds,
        "remaining_build_authority": "ALL49_ABSENT_BEFORE_SUCCESSFUL_CANONICAL_BUILD_AND_PRESENT_AFTER",
        "displayed_build_log_may_be_truncated": True,
        "full_imported_example_acceptance": "EIGHTEEN_FILES_TWENTYNINE_FULL_EXAMPLES_STILL_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }
