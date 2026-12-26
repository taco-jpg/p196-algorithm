#!/usr/bin/env python3
"""Read-only admission of four compiled modules from the exact failed original194.

Only the28 products of four complete original builds may be copied by the host.
All13 FIRST official replays and20 full endpoint audits remain mandatory.
This module performs no installation, compilation, replay, ledger mutation,
provider request, workflow activation or ref operation.

Original abd7/bcf5 authority is loaded from a separately authenticated historical
directory. The current wrapper selects only the separately pinned source repair overlay.
Unknown original product records/keys are derived from authenticated raw bytes
at runtime; their null metadata is never an acceptance or a synthetic identity.
"""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import re

SPEC = json.loads(r'''{
  "schema": "p196-original194-compiled-four-authority-v1",
  "original_core_git_blob": "abd7dce82b600aa6356788c468af240f616b0060",
  "current_core_git_blob": "f18dcb2edadc2cf77ada05a39c506521bb8a01d4",
  "original_core_path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/restore_inputs.py",
  "original_targets_git_blob": "bcf5a160a70fb00386b12ee91273a24274956710",
  "current_targets_git_blob": "1e851b0cfbacb8cc3a2301cdc843719eb13851b6",
  "source_commit": "0a6e30063abfc331bfc95bf48b8fde196e8e4e3e",
  "tree": null,
  "base_commit": "0eedd6fe98e8bd13d1cf82836ef49da244efc323",
  "run_id": 51881813141,
  "job_id": 160402665523,
  "run_attempt": 1,
  "artifact": {
    "id": 17887531874,
    "name": "serotine90-nine-fifteen-outer-five-second-growth-exclusion-evidence-51881813141-1",
    "bytes": 1524872168,
    "sha256": "fbe2aa14962c3a2e3341be19452c3ed375507380bbbe06fd9b9f8e06ebd3b63a"
  },
  "packet": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion",
  "runtime": "serotine90-nine-fifteen-outer-five-second-growth-exclusion",
  "project": "Actual196ZeroGapOuterFiveSecondGrowthExclusion",
  "workflow": ".github/workflows/research-serotine90-nine-fifteen-outer-five-second-growth-exclusion.yml",
  "report": "serotine90-nine-fifteen-outer-five-second-growth-exclusion-verification.json",
  "intake": "serotine90-nine-fifteen-outer-five-second-growth-exclusion-intake.json",
  "acceptance": "serotine90-nine-fifteen-outer-five-second-growth-exclusion-acceptance.json",
  "full_imported_audits": "serotine90-nine-fifteen-outer-five-second-growth-exclusion-full-imported-audits.json",
  "raw_receipt_pins": {
    "artifact-bindings.json": {
      "bytes": 6260627,
      "computed_git_blob": "064c4686ae40da03da33d9c9ce191a8fa7294fcc",
      "sha256": "83c753203a243cdb0239505d45aba4755d690c8e3e30dc7e037d5710a10dff82"
    },
    "lean/.lake/kernel-replay-ok.json": {
      "bytes": 6535,
      "computed_git_blob": "4e6549d572829c80184a6505df0ac37a6a87938a",
      "sha256": "42fb48f8d6a7d313b31b86114e5502da47d7e8d0798556293b7af4edace7a972"
    },
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-intake.json": {
      "bytes": 18823192,
      "computed_git_blob": "bd529f6c8246319d8640da82623b2f81574c4b64",
      "sha256": "c1bd8e77caa3c79380b861e590654b0809fb6d2c34805acde9a5b7884387c791"
    },
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-verification.json": {
      "bytes": 832258,
      "computed_git_blob": "7d8c54a2389e9e186a3a237401ee37307deb79e9",
      "sha256": "70b7f0a5dbf0fabe60bf68b5953603eb9bbc00d884c261a07102720e4bedc0b8"
    }
  },
  "fixed_files": {
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/restore_inputs.py": "abd7dce82b600aa6356788c468af240f616b0060",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/target_constants.py": "bcf5a160a70fb00386b12ee91273a24274956710",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/candidate-inputs.json": "43052b81464cb5904989e95e3c317388c83f60dd",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/preflight.py": "4d023c17da7de61b886d8237126defbe02348367",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/check.py": "1f6f733c070242df2558d6acb76c58bd725abeb2",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/collect_evidence.py": "11f199f902c56049611fb326a6074cc9842bafe5",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/run_imported_audits.py": "6251cff0482fb2ea8a38b91f05da0d0f80dae1c4",
    "lean/registry.d/Actual196ZeroGapOuterFiveSecondGrowthExclusion.json": "f2be64e5a8374d42ce9c5471db4205a0fd569f74",
    ".github/workflows/research-serotine90-nine-fifteen-outer-five-second-growth-exclusion.yml": "8182e0e6d155ba5f94b25c703285f1e53edc74aa",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/uniform_authority.py": "d01c2f0bf12c7e0b9961de35c187d222ad8b8eeb",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/history_authority.py": "de57acd31876a8848f430c828fb913920aa6f504",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/prefix_authority.py": "29669c967b10018b902b630efaf36e2d460505d7",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/prepare_pending_core.py": "f0fb369888482bba759cefe47fd62e77902c6ce4",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/pending_original_authority.py": "334519f1f7d59aa3a6d62e01468044d39176100d",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/authority_centralone_restore.py": "a4ba5e14a2b01ba2912f7850bd3df2de289f53a1",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/authority_actual1359_restore.py": "d42e22c4810cc75ebe89d204e182019a331dafa9",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/admit_actual1359.py": "41abf702088991b589464ce82e07d11343171f6d"
  },
  "view_prefixes": {
    "centralone": "original/centralone/",
    "uniform": "original/centralone/original/uniform/",
    "history": "original/centralone/original/history/",
    "actual1359": "original/actual1359/"
  },
  "expected_bound_payloads": 18305,
  "exact_missing": [
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.trace",
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-acceptance.json",
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-full-imported-audits.json"
  ],
  "missing_products": [
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenNongrowingBClock.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenOuterFiveIncomingSupport.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenResidualFiveRowClock.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenSecondGrowthFourthFour.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthResidualExclusion.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowResidualExclusion.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.trace"
  ],
  "missing_receipts": [
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-acceptance.json",
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-full-imported-audits.json"
  ],
  "modules": [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenGrowingFiveRowSupport",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowResidualExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenResidualFiveRowClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthGeometry",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthCertificates",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthResidualExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenNongrowingBClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveTwoOneIncoming",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenOuterFiveIncomingSupport",
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveSecondGrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenSecondGrowthFourthFour"
  ],
  "source_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenGrowingFiveRowSupport": "cdc48d052b4be0e6fb5536ba6f4be95ac78b4889",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry": "ea4012b96675e27403b6cdb61553cc9f2f7bcc42",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates": "d1e1080391f20019a0775a395f358e123d3f0d9c",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowResidualExclusion": "5fc6a8e23113124a1c72613eb2de425809ddd84a",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenResidualFiveRowClock": "521cec310521fd25951414e4ad04fcdb59e76d53",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthGeometry": "feb16ddf6b8e450faddb664f55e033895ee58117",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthCertificates": "b45151f75c59cdb8b591e70616d9cb2ed7b6f3f5",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthResidualExclusion": "91af757d7d369c413fa7dfe091aca3320a09ce5d",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenNongrowingBClock": "bd8fe8c47f24180fa35939d34ef4817cd6d92c7a",
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveTwoOneIncoming": "76ef6652cc6f6a71e9bd8000e73cde0c3d58c9a0",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenOuterFiveIncomingSupport": "cb8d823a65bccd3d6668d604b71ee0d2e8c24780",
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveSecondGrowth": "53bdc5c26fb6e6d8322705b5bc275ea931ea3687",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenSecondGrowthFourthFour": "a9c0408dc9dc4928558a988eae2da317598cec3e"
  },
  "selected_modules": [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenGrowingFiveRowSupport",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthGeometry",
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveTwoOneIncoming"
  ],
  "selected_product_paths": [
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenGrowingFiveRowSupport.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenGrowingFiveRowSupport.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenGrowingFiveRowSupport.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenGrowingFiveRowSupport.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenGrowingFiveRowSupport.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenGrowingFiveRowSupport.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualNineFifteenGrowingFiveRowSupport.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowGeometry.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowGeometry.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowGeometry.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowGeometry.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowGeometry.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowGeometry.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowGeometry.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthGeometry.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthGeometry.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthGeometry.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthGeometry.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthGeometry.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthGeometry.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthGeometry.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveTwoOneIncoming.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveTwoOneIncoming.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveTwoOneIncoming.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveTwoOneIncoming.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveTwoOneIncoming.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveTwoOneIncoming.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveTwoOneIncoming.c.hash"
  ],
  "current_source_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenGrowingFiveRowSupport": "cdc48d052b4be0e6fb5536ba6f4be95ac78b4889",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry": "ea4012b96675e27403b6cdb61553cc9f2f7bcc42",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates": "a1e3f417cfde612cce04f7634c3698af9a5e6f7c",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowResidualExclusion": "5fc6a8e23113124a1c72613eb2de425809ddd84a",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenResidualFiveRowClock": "521cec310521fd25951414e4ad04fcdb59e76d53",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthGeometry": "feb16ddf6b8e450faddb664f55e033895ee58117",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthCertificates": "dec2fcc3358dbc7ca0fbaa8f3e4d8043d9ca4338",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthResidualExclusion": "91af757d7d369c413fa7dfe091aca3320a09ce5d",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenNongrowingBClock": "bd8fe8c47f24180fa35939d34ef4817cd6d92c7a",
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveTwoOneIncoming": "76ef6652cc6f6a71e9bd8000e73cde0c3d58c9a0",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenOuterFiveIncomingSupport": "cb8d823a65bccd3d6668d604b71ee0d2e8c24780",
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveSecondGrowth": "248339fbb01ee28788556f5d7aef1d7b2644f3a1",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenSecondGrowthFourthFour": "a9c0408dc9dc4928558a988eae2da317598cec3e"
  },
  "source_repairs": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates",
      "before": "d1e1080391f20019a0775a395f358e123d3f0d9c",
      "after": "ae81e8518039254d34bc42ca0143619cb79798d7",
      "peer": "25e2120c95cd33a14d6420137ec4cdc88ca34f7f"
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthCertificates",
      "before": "b45151f75c59cdb8b591e70616d9cb2ed7b6f3f5",
      "after": "bdc16e6865fd9f93fe87a2355ce33d42411353db",
      "peer": "25e2120c95cd33a14d6420137ec4cdc88ca34f7f"
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveSecondGrowth",
      "before": "53bdc5c26fb6e6d8322705b5bc275ea931ea3687",
      "after": "e1b6189e7b58051c7d0973feab09d472106ffebf",
      "peer": "d8bbffb7b3503118c481fbf6ed47287b0c1f6933"
    }
  ],
  "rejected_partial_product_paths": [
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenDoubleGrowthCertificates.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOuterFiveSecondGrowth.ilean"
  ],
  "failed_build": {
    "diagnostic_tail_utf8_bytes": 8348,
    "diagnostic_tail_git_blob": "9e55fb622e2a2f554cf58abf2b4010b0b6755149",
    "diagnostic_tail_sha256": "f7f3c46eb2a99efd8439ff92b270fdac702ef4d6e8b52d17aa4420400e049551"
  },
  "historical_instruction": {
    "path": "AGENTS.md",
    "source_commit": "0a6e30063abfc331bfc95bf48b8fde196e8e4e3e",
    "computed_git_blob": "08af4a0f492127612e865341a43a1f9a8dc9037f",
    "bytes": 4678,
    "sha256": "3791cfaa15295d0f3c3e833bb7d5cb3a8ee147ef45a1f1760ef84fa773d0ed0b",
    "allowed_omitted_protected_paths": [
      "AGENTS.md"
    ]
  },
  "scope": {
    "selected_compiled": 4,
    "selected_products": 28,
    "remaining_builds": 9,
    "remaining_products": 63,
    "FIRSTs_pending": 13,
    "full_audits": 20,
    "explicit_arguments": 373,
    "accepted_modules": 38,
    "old_products": 266,
    "old_imports": 29,
    "owners": 23,
    "before_products": 294,
    "final_products": 357,
    "ledger_bytes": 6535
  },
  "original_product_records": null,
  "original_pending_keys": null,
  "actual_inventory_confirmed": false,
  "current_candidate": null,
  "current_base": null,
  "current_acceptance": null
}''')
RECEIPT_SCHEMA = "p196-original194-four-compiled-admission-v1"
RECEIPT_STATUS = "FOUR_ORIGINAL_BUILDS_AUTHENTICATED_ALL_THIRTEEN_FIRST_REPLAYS_PENDING"
SNAPSHOT_SCHEMA = "p196-original194-four-compiled-preservation-v1"


def load_original194_core(directory):
    """Load only byte-pinned ordinary Python authority; never its main."""
    directory = Path(directory)
    if not directory.is_dir() or directory.is_symlink():
        raise RuntimeError("Exact original194 archive directory is required")
    directory = directory.resolve(strict=True)
    local = {
        SPEC["original_core_path"]: SPEC["original_core_git_blob"],
        **{name: pin for name, pin in SPEC["fixed_files"].items()
           if name.startswith(SPEC["packet"] + "/")
           and name.rsplit("/", 1)[1] in {
               "authority_centralone_restore.py", "authority_actual1359_restore.py",
               "admit_actual1359.py", "target_constants.py"}},
    }
    if len(local) != 5:
        raise RuntimeError("Exactly original194 core plus four local helpers are required")
    for name, pin in local.items():
        path = directory / name
        if path.is_symlink() or not path.is_file():
            raise RuntimeError("Historical authority member unavailable: " + name)
        resolved = path.resolve(strict=True)
        if resolved.relative_to(directory).as_posix() != name:
            raise RuntimeError("Historical authority path is not canonical: " + name)
        raw = path.read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if actual != pin:
            raise RuntimeError("Historical authority bytes differ: " + name)
    path = directory / SPEC["original_core_path"]
    loader = importlib.util.spec_from_file_location("serotine90_immutable_original194", path)
    if loader is None or loader.loader is None:
        raise RuntimeError("Historical original194 loader unavailable")
    module = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(module)
    require_original194_core(module, directory)
    return module


def require_original194_core(t, directory=None):
    path = Path(t.__file__)
    t.require(t.__name__ != "__main__" and path.is_file() and not path.is_symlink()
              and t.git_blob(path.read_bytes()) == SPEC["original_core_git_blob"],
              "Original194 authority is not the immutable abd7 source")
    if directory is not None:
        directory = Path(directory).resolve(strict=True)
        t.require(path.resolve(strict=True) == directory / SPEC["original_core_path"],
                  "Original194 authority must retain its historical archive root")
    t._checked_local_helpers()
    t.require(t._LOCAL_HELPERS["targets"] == ("target_constants.py", SPEC["original_targets_git_blob"])
              and t.APPLICATION_PACKET == SPEC["packet"]
              and t.APPLICATION_RUNTIME == SPEC["runtime"]
              and t.APPLICATION_PROJECT == SPEC["project"]
              and t.APPLICATION_MODULES == SPEC["modules"]
              and t.APPLICATION_BLOBS == SPEC["source_blobs"]
              and t.PRODUCER_TAGS == ["uniform", "history", "centralone", "actual1359"]
              and t.APPLICATION_SHARED_DONOR_TAGS == ["uniform", "history", "centralone"]
              and len(t.APPLICATION_ACCEPTED_MODULES) == 38
              and len(t.APPLICATION_IMPORTED_MODULES) == 29
              and len(t.APPLICATION_OWNER_PINS) == 23
              and len(t.APPLICATION_AUDITS) == 20
              and sum(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 373,
              "Original194 immutable globals or full13/20/373 scope were retargeted")
    t.require_application_target_pins()


def require_current194_core(c, t):
    """Keep the selected current wrapper distinct from immutable historical t."""
    require_original194_core(t)
    path = Path(c.__file__)
    t.require(c is not t and c.__name__ != "__main__"
              and path.is_file() and not path.is_symlink()
              and c.git_blob(path.read_bytes()) == SPEC["current_core_git_blob"],
              "Current194 continuation wrapper is not the exact one-pin adaptation")
    c._checked_local_helpers()
    expected_helpers = dict(t._LOCAL_HELPERS)
    expected_helpers["targets"] = ("target_constants.py", SPEC["current_targets_git_blob"])
    t.require(c._LOCAL_HELPERS == expected_helpers
              and c.APPLICATION_BLOBS == SPEC["current_source_blobs"],
              "Current source overlay or unchanged helper pins differ")
    for name in (
        "APPLICATION_PACKET", "APPLICATION_RUNTIME", "APPLICATION_PROJECT",
        "APPLICATION_WORKFLOW", "APPLICATION_MODULES", "APPLICATION_IMPORTS",
        "APPLICATION_ENDPOINTS", "APPLICATION_AUDITS", "APPLICATION_SOURCE_AUDITS",
        "APPLICATION_EXPLICIT_ARGUMENT_COUNTS", "APPLICATION_PUBLIC_TYPES",
        "APPLICATION_RESULT_TYPES", "APPLICATION_IMPORTED_AUDIT_INPUTS",
        "APPLICATION_STANDARD_IMPORTS", "APPLICATION_FRESH_DEPENDENCIES",
        "APPLICATION_ACCEPTED_MODULES", "APPLICATION_ACCEPTED_KEYS",
        "APPLICATION_ACCEPTED_SOURCE_BLOBS", "APPLICATION_ACCEPTED_IMPORTS",
        "APPLICATION_IMPORTED_MODULES", "APPLICATION_IMPORTED_KEYS",
        "APPLICATION_MODULE_DONORS", "APPLICATION_ACCEPTANCE_AUTHORITIES",
        "APPLICATION_OWNER_PINS", "APPLICATION_OWNER_DONORS", "APPLICATION_SUPPORT_FILES",
        "APPLICATION_KNOWN_ABSENT_KEYS", "APPLICATION_SHARED_MODULES",
        "APPLICATION_SHARED_DONOR_TAGS", "APPLICATION_RETAINED_NOT_IMPORTED_MODULES",
        "APPLICATION_PROVENANCE_ONLY_MODULES", "PRODUCER_TAGS", "PRODUCERS",
        "CONTROLS", "CONTROL_PINS", "TOOLCHAIN", "LEDGER", "FOUNDATION", "AXIOMS",
    ):
        t.require(getattr(c, name) == getattr(t, name),
                  "Current overlay altered preserved public or authority field: " + name)
    expected_authorities = copy.deepcopy(t.APPLICATION_AUTHORITY_HELPERS)
    expected_authorities["targets"]["git_blob"] = SPEC["current_targets_git_blob"]
    t.require(c.APPLICATION_AUTHORITY_HELPERS == expected_authorities,
              "Current authority helper delta is not exactly the target constants pin")
    t.require(all(SPEC["current_source_blobs"][m] == SPEC["source_blobs"][m]
                  for m in SPEC["selected_modules"]),
              "A reusable original source was changed")
    c.require_application_target_pins()


def check_original194_pin(t, data, pin, label):
    t.check_record(data, pin, label)
    t.require(t.git_blob(data) == pin["computed_git_blob"],
              "Original194 raw Git identity differs: " + label)


def check_original194_fingerprint(t, data, fingerprint, label):
    t.require(isinstance(fingerprint, dict)
              and set(fingerprint) == {
                  "bytes", "sha256", "inode", "device", "size", "mtime_ns", "ctime_ns"},
              "Original/current fingerprint schema differs: " + label)
    t.check_record(data, fingerprint, label)
    t.require(fingerprint["size"] == len(data)
              and all(type(fingerprint[k]) is int and fingerprint[k] >= 0
                      for k in ("bytes", "inode", "device", "size", "mtime_ns", "ctime_ns")),
              "Fingerprint integer or size differs: " + label)


def read_compiled194_original(directory, root, original_core):
    """Authenticate the complete extracted original; expose bytes only."""
    t = original_core
    directory, root = Path(directory), Path(root)
    t.require(directory.is_dir() and not directory.is_symlink(),
              "Original194 directory is absent or a symlink")
    directory, root = directory.resolve(strict=True), root.resolve(strict=True)
    require_original194_core(t, directory)
    raw = t.regular_bytes(directory, "artifact-bindings.json")
    check_original194_pin(t, raw, SPEC["raw_receipt_pins"]["artifact-bindings.json"],
                         "Original194 complete raw binding")
    binding = t.parse_json(raw, "Original194 complete binding")
    files, missing = binding["files"], binding["missing"]
    t.require(binding["source_commit"] == SPEC["source_commit"]
              and str(binding["run_id"]) == str(SPEC["run_id"])
              and str(binding["run_attempt"]) == "1"
              and binding.get("custody_errors") == []
              and binding["preserved_original_view_prefixes"] == SPEC["view_prefixes"]
              and isinstance(files, dict) and len(files) == SPEC["expected_bound_payloads"] == 18305
              and isinstance(missing, list)
              and missing == sorted(set(missing)) == sorted(SPEC["exact_missing"])
              and len(missing) == 63
              and len(SPEC["missing_products"]) == 61
              and len(SPEC["missing_receipts"]) == 2
              and set(missing) == set(SPEC["missing_products"]) | set(SPEC["missing_receipts"])
              and not (set(files) & set(missing))
              and "artifact-bindings.json" not in files,
              "Original194 complete inventory or exact61+2 failure scope differs")
    payload = {"artifact-bindings.json": raw}
    for name, pin in sorted(files.items()):
        t.require(isinstance(name, str) and name == Path(name).as_posix()
                  and not Path(name).is_absolute() and ".." not in Path(name).parts
                  and isinstance(pin, dict) and set(pin) == {"bytes", "sha256"},
                  "Noncanonical original194 bound member")
        data = t.regular_bytes(directory, name)
        t.check_record(data, pin, "Original194 member: " + name)
        payload[name] = data
    disk = set()
    for path in directory.rglob("*"):
        t.require(not path.is_symlink(), "Symlink in original194 archive")
        if path.is_file():
            disk.add(path.relative_to(directory).as_posix())
        else:
            t.require(path.is_dir(), "Special original194 archive member")
    t.require(disk == set(payload), "Original194 has an unbound or absent bound file")
    for name, pin in SPEC["raw_receipt_pins"].items():
        check_original194_pin(t, payload[name], pin, name)
    for name, pin in SPEC["fixed_files"].items():
        t.require(t.git_blob(payload[name]) == pin,
                  "Original194 historical source wrapper differs: " + name)
    for name in t.CONTROLS:
        t.require(payload[name] == t.regular_bytes(root, name),
                  "Original194/current canonical control differs: " + name)
    all_fresh = {name for m in SPEC["modules"] for name in t.build_paths(m)}
    expected_present = set(SPEC["selected_product_paths"]) | set(SPEC["rejected_partial_product_paths"])
    t.require(set(payload) & all_fresh == expected_present
              and len(SPEC["selected_product_paths"]) == 28
              and len(SPEC["rejected_partial_product_paths"]) == 2
              and SPEC["acceptance"] not in payload
              and SPEC["full_imported_audits"] not in payload,
              "Original194 successful28 and rejected partial2 product partition differs")
    return {"directory": directory, "root": root, "payload": payload,
            "binding": binding, "raw_binding": raw}


def validate_original194_failure_report(t, report, payload):
    """Pin the complete failed report; no absent source print is inferred."""
    phases = report["phases"]
    build = phases["build"]
    tail = build["diagnostic_tail"]
    t.require(report["schema"] == 1 and report["status"] == "failed"
              and report["source_commit"] == SPEC["source_commit"]
              and report["mode"] == "changed" and report["base"] == SPEC["base_commit"]
              and report["toolchain"] == t.TOOLCHAIN
              and report["verification_script_sha256"] == t.CONTROL_PINS["tools/verify.py"]
              and report["verification_support_sha256"]["lean_source.py"]
                  == t.CONTROL_PINS["tools/lean_source.py"]
              and set(report["allowed_axioms"]) == t.AXIOMS
              and report["requested_build_modules"] == sorted(SPEC["modules"])
              and report["requested_audit_projects"] == [SPEC["project"]]
              and set(phases) == {"rules", "build"}
              and phases["rules"]["status"] == "passed"
              and phases["rules"].get("errors", []) == []
              and set(build) == {"status", "returncode", "diagnostic_tail"}
              and build["status"] == "failed" and build["returncode"] == 1
              and isinstance(tail, str)
              and len(tail.encode("utf-8")) == SPEC["failed_build"]["diagnostic_tail_utf8_bytes"]
              and t.git_blob(tail.encode("utf-8")) == SPEC["failed_build"]["diagnostic_tail_git_blob"]
              and t.sha(tail.encode("utf-8")) == SPEC["failed_build"]["diagnostic_tail_sha256"]
              and "lake build failed" in report["errors"]
              and not report.get("endpoint_audits"),
              "Original194 is not the exact pre-replay failed canonical build")
    for module in SPEC["modules"] + t.APPLICATION_IMPORTED_MODULES:
        t.require(report["source_modules_sha256"][module]
                  == t.sha(payload[t.source_path(module)]),
                  "Original194 canonical source binding differs: " + module)
    return {"status": "COMPILED_ONLY_NO_FIRST_REPLAY_OR_FULL_AUDIT",
            "failed_build_phase": copy.deepcopy(build),
            "official_first_replays": 0, "full_endpoint_audits": 0,
            "full_imported_audits": 0, "complete_selected_axiom_prints_available": False,
            "diagnostic_scope": "Exact8348-byte truncated canonical tail is retained. Earlier successful prints are not reconstructed. All13 FIRST replays and20 full endpoint audits remain mandatory."}


def validate_original194_intake(t, payload, manifest, intake, bundles, results,
                                consumed, selected, current_root):
    """Validate the historical successful restoration, not its later failed build."""
    fields = {
        "schema": SPEC["runtime"] + "-intake-v1",
        "status": t.APPLICATION_SUCCESS,
        "carrier_commit": SPEC["source_commit"],
        "candidate_base_commit": SPEC["base_commit"],
        "candidate_manifest": t.record(payload[SPEC["packet"] + "/candidate-inputs.json"]),
        "target_modules": t.APPLICATION_MODULES,
        "requested_new_audits": t.APPLICATION_AUDITS,
        "explicit_endpoint_argument_counts": t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
        "complete_source_public_types": t.APPLICATION_PUBLIC_TYPES,
        "public_result_types": t.APPLICATION_RESULT_TYPES,
        "accepted_module_keys": t.APPLICATION_ACCEPTED_KEYS,
        "imported_module_keys": t.APPLICATION_IMPORTED_KEYS,
        "retained_not_imported_modules": t.APPLICATION_RETAINED_NOT_IMPORTED_MODULES,
        "dependency_donors": t.APPLICATION_MODULE_DONORS,
        "acceptance_authorities": t.APPLICATION_ACCEPTANCE_AUTHORITIES,
        "producers": {tag: t.producer_receipt(tag) for tag in t.PRODUCER_TAGS},
        "used_original_files": consumed,
        "original_producer_histories": {tag: results[tag]["history"] for tag in t.PRODUCER_TAGS},
        "original_bindings": {
            tag: t.record(bundles[tag]["payload"]["artifact-bindings.json"])
            for tag in t.PRODUCER_TAGS},
        "original_raw_receipts": {
            tag: {name: t.record(bundles[tag]["payload"][name])
                  for name in t.PRODUCERS[tag]["raw_receipt_pins"]}
            for tag in t.PRODUCER_TAGS},
        "authority_helpers": {
            tag: {**row, **t.record(payload[row["path"]])}
            for tag, row in t.APPLICATION_AUTHORITY_HELPERS.items()},
        "dependency_original_files": {
            module: {name: t.application_input_path(module, name)
                     for name in [t.source_path(module), *t.build_paths(module)]}
            for module in t.APPLICATION_ACCEPTED_MODULES},
        "known_absent_accepted_ledger_keys": t.APPLICATION_KNOWN_ABSENT_KEYS,
        "provenance_only_modules": t.APPLICATION_PROVENANCE_ONLY_MODULES,
        "target_products_absent": [
            name for module in t.APPLICATION_MODULES for name in t.build_paths(module)],
        "target_ledger_entry_absent": True,
    }
    for name, value in fields.items():
        t.require(intake[name] == value, "Original194 restoration receipt differs: " + name)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        t.require(intake[counter] == 0, "Original194 restoration performed forbidden work: " + counter)
    baseline_raw = bundles["centralone"]["payload"][t.LEDGER]
    baseline = results["centralone"]["ledger"]
    t.require(payload[t.LEDGER] == baseline_raw
              and t.parse_json(payload[t.LEDGER], "Original194 unchanged ledger") == baseline
              and all(module not in baseline for module in SPEC["modules"]),
              "Original194 ledger changed or contains a fresh accepted key")
    install = {
        name: t.record(selected[module][name])
        for module in t.APPLICATION_ACCEPTED_MODULES for name in t.build_paths(module)}
    install[t.LEDGER] = t.record(baseline_raw)
    t.require(len(install) == 267
              and intake["validated_install_plan"] == intake["installed_original_files"] == install
              and set(intake["installed_dependency_fingerprints"]) == set(install) - {t.LEDGER},
              "Original194 restored266/267 scope differs")
    for module in t.APPLICATION_ACCEPTED_MODULES:
        for name in [t.source_path(module), *t.build_paths(module)]:
            t.require(payload[name] == selected[module][name],
                      "Original194 changed an accepted source/product: " + name)
        for name in t.build_paths(module):
            check_original194_fingerprint(
                t, payload[name], intake["installed_dependency_fingerprints"][name], name)
    membership = t.observed_ledger_membership(baseline)
    absent = [module for module in t.APPLICATION_ACCEPTED_MODULES if not membership[module]["present"]]
    t.require(intake["observed_ledger_membership"] == membership
              and intake["absent_accepted_ledger_keys"] == absent
              and intake["separately_accepted_keys_absent_from_live_ledger"]
                  == {module: t.APPLICATION_ACCEPTED_KEYS[module] for module in absent}
              and intake["foundation_entry_present_in_original_ledger"] == (t.FOUNDATION in baseline)
              and intake["live_ledger"] == {
                  "donor": "centralone", "path": t.LEDGER, **t.record(baseline_raw),
                  "entries_synthesized": 0}
              and intake["preserved_original_ledgers"] == {
                  tag: {"path": t.LEDGER, **t.record(bundles[tag]["payload"][t.LEDGER]),
                        "installed_live": tag == "centralone"} for tag in t.PRODUCER_TAGS},
              "Original194 genuine-ledger or membership observations differ")
    shared = {
        module: {"donors": list(t.APPLICATION_SHARED_DONOR_TAGS), "files": {
            name: t.record(bundles["uniform"]["payload"][name])
            for name in [t.source_path(module), *t.build_paths(module)]}}
        for module in t.APPLICATION_SHARED_MODULES}
    t.require(intake["shared_original_source_product_sets"] == shared,
              "Original194 shared donor sources/products differ")
    protected = intake["protected_checkout_files"]
    mandatory = set(t.CONTROLS) | set(t.APPLICATION_OWNER_PINS) | set(t.APPLICATION_SUPPORT_FILES)
    mandatory |= {row["path"] for row in t.APPLICATION_AUTHORITY_HELPERS.values()}
    mandatory |= {t.source_path(module) for module in t.APPLICATION_ACCEPTED_MODULES}
    mandatory |= set(SPEC["fixed_files"])
    mandatory |= {row["path"] for row in manifest["imported_audit_inputs"]}
    mandatory |= {row["source_path"] for row in manifest["targets"]}
    mandatory |= {row["source_checkpoint_path"] for row in manifest["targets"]}
    t.require(mandatory <= set(protected), "Original194 protected-source coverage is incomplete")
    omitted = set(protected) - set(payload)
    historical = SPEC["historical_instruction"]
    t.require(omitted <= set(historical["allowed_omitted_protected_paths"])
              and set(historical["allowed_omitted_protected_paths"]) == {"AGENTS.md"},
              "Original194 has an unapproved protected-source omission")
    instruction_omissions = {}
    for name, identity in protected.items():
        if name in payload:
            t.check_record(payload[name], identity, "Original protected bytes: " + name)
        else:
            t.require(name == "AGENTS.md" and name not in payload
                      and historical["source_commit"] == SPEC["source_commit"],
                      "Original194 instruction source identity differs")
            raw = t.regular_bytes(current_root, name)
            t.require(t.git_blob(raw) == historical["computed_git_blob"]
                      and len(raw) == historical["bytes"]
                      and t.sha(raw) == historical["sha256"],
                      "Current instruction differs from exact original194 Git source")
            t.check_record(raw, identity, "Original194 authenticated intake instruction")
            instruction_omissions[name] = {
                "archive_member_present": False,
                "historical_source_commit": historical["source_commit"],
                "historical_source_git_blob": historical["computed_git_blob"],
                "original_intake_identity": copy.deepcopy(identity),
                "current_unchanged_identity": t.record(raw),
                "resolution": "EXACT_HISTORICAL_GIT_AND_AUTHENTICATED_INTAKE_NOT_ARCHIVE_RECONSTRUCTION",
            }
    t.require(isinstance(intake["protected_absent_agents_files"], list),
              "Original194 absent-instruction record differs")
    return baseline, instruction_omissions


def validate_compiled194_original(bundle, original_core):
    """Authenticate historical38 input authorities; expose exactly four pending sets."""
    t = original_core
    require_original194_core(t, bundle["directory"])
    payload, root, directory = bundle["payload"], bundle["root"], bundle["directory"]
    manifest_raw = payload[SPEC["packet"] + "/candidate-inputs.json"]
    manifest = t.parse_json(manifest_raw, "Original194 bound manifest")
    t.require(manifest == t.expected_manifest(SPEC["original_core_git_blob"], SPEC["base_commit"]),
              "Original194 complete bound manifest differs")
    t.require(t.git_blob(payload[SPEC["workflow"]]) == SPEC["fixed_files"][SPEC["workflow"]]
              and t.git_blob(payload[manifest["registry_path"]])
                  == SPEC["fixed_files"][manifest["registry_path"]],
              "Original194 actual workflow/registry routes differ")
    # Historical helper loading and all nested producer validators use this
    # archived source root, never the repaired current target constants.
    authorities = t.load_authorities(directory)
    parser = t.load_pinned_parser(directory)
    state = {"used_original_files": {tag: {} for tag in t.PRODUCER_TAGS}}
    bundles, results = {}, {}
    for tag in t.PRODUCER_TAGS:
        nested_directory = directory / SPEC["view_prefixes"][tag]
        bundles[tag] = t.read_original_producer(
            tag, nested_directory, directory, authorities, parser, state)
        results[tag] = t.validate_original_producer(tag, bundles[tag], authorities, parser)
        prefix, nested = SPEC["view_prefixes"][tag], bundles[tag]["payload"]
        t.require({name for name in payload if name.startswith(prefix)}
                  == {prefix + name for name in nested},
                  "Original194 incomplete nested authority archive: " + tag)
        for name, data in nested.items():
            t.require(payload[prefix + name] == data,
                      "Original194 changed nested authority bytes: " + tag + "/" + name)
    selected_old = t.validate_selected_inputs(bundles, results, parser)
    intake = t.parse_json(payload[SPEC["intake"]], "Original194 restoration receipt")
    baseline, instruction_omissions = validate_original194_intake(
        t, payload, manifest, intake, bundles, results,
        state["used_original_files"], selected_old, root)
    sources = {}
    for target in manifest["targets"]:
        module, name = target["module"], target["source_path"]
        raw = payload[name]
        t.require(t.git_blob(raw) == SPEC["source_blobs"][module]
                  and raw == payload[target["source_checkpoint_path"]]
                  and parser.imports(raw.decode("utf-8")) == t.APPLICATION_IMPORTS[module],
                  "Original194 source/checkpoint/import differs: " + module)
        t.require_application_audit_contract(manifest, module, raw)
        if module in SPEC["selected_modules"]:
            sources[name] = raw
    for row in manifest["imported_audit_inputs"]:
        t.require(t.git_blob(payload[row["path"]]) == row["git_blob"],
                  "Original194 full imported-example input differs")
    for name, pin in t.APPLICATION_OWNER_PINS.items():
        t.require(t.git_blob(payload[name]) == pin
                  and payload[name] == bundles[t.APPLICATION_OWNER_DONORS[name]]["payload"][name],
                  "Original194 ownership file differs: " + name)
    for name, pin in t.APPLICATION_SUPPORT_FILES.items():
        t.require(t.git_blob(payload[name]) == pin
                  and payload[name] == bundles["uniform"]["payload"][name],
                  "Original194 historical support file differs: " + name)
    for row in t.APPLICATION_AUTHORITY_HELPERS.values():
        t.require(t.git_blob(payload[row["path"]]) == row["git_blob"],
                  "Original194 authority helper differs")
    report = t.parse_json(payload[SPEC["report"]], "Original194 failed canonical report")
    failure = validate_original194_failure_report(t, report, payload)
    products, keys = {}, {}
    for module in SPEC["selected_modules"]:
        for name in t.build_paths(module):
            data = payload[name]
            t.check_record(data, bundle["binding"]["files"][name],
                           "Original194 compiled pending product: " + name)
            products[name] = data
        stem = t.object_stem(module)
        keys[module] = t.replay_key(payload[stem + ".olean"], payload[stem + ".trace"])
    t.require(len(sources) == 4 and len(products) == 28 and len(keys) == 4
              and set(keys) == set(SPEC["selected_modules"])
              and set(products) == set(SPEC["selected_product_paths"])
              and not (set(products) & set(SPEC["rejected_partial_product_paths"]))
              and all(module not in baseline for module in SPEC["modules"]),
              "Original194 selected pending product/key scope differs")
    receipt = {
        "schema": RECEIPT_SCHEMA, "status": RECEIPT_STATUS,
        "original_producer": {name: SPEC[name] for name in (
            "source_commit", "tree", "base_commit", "run_id", "job_id", "run_attempt", "artifact")},
        "original_receipt_pins": SPEC["raw_receipt_pins"],
        "original_binding": t.record(payload["artifact-bindings.json"]),
        "original_bound_member_count": len(bundle["binding"]["files"]),
        "original_missing": list(bundle["binding"]["missing"]),
        "original_custody_errors": list(bundle["binding"]["custody_errors"]),
        "original_fixed_files": SPEC["fixed_files"],
        "original_failure": failure,
        "original_restore_receipt": t.record(payload[SPEC["intake"]]),
        "original_nested_bindings": intake["original_bindings"],
        "original_nested_raw_receipts": intake["original_raw_receipts"],
        "original_producer_histories": intake["original_producer_histories"],
        "selected_modules": list(SPEC["selected_modules"]),
        "selected_source_git_blobs": {module: SPEC["source_blobs"][module]
                                      for module in SPEC["selected_modules"]},
        "selected_source_records": {name: t.record(data) for name, data in sources.items()},
        "original_product_records": {name: t.record(data) for name, data in products.items()},
        "original_pending_module_keys": keys,
        "accepted_module_keys_added": {},
        "first_replay_required_modules": list(SPEC["modules"]),
        "original_genuine_ledger": {"path": t.LEDGER, **t.record(payload[t.LEDGER]),
                                    "entries_added": 0, "entries_synthesized": 0},
        "rejected_partial_products": {
            name: t.record(payload[name]) for name in SPEC["rejected_partial_product_paths"]},
        "original_instruction_omissions": instruction_omissions,
        "source_repairs_not_admitted_as_objects": copy.deepcopy(SPEC["source_repairs"]),
        "preserved_accepted_modules": 38, "preserved_accepted_products": 266,
        "original_files_authenticated": len(payload),
        "archived_stat_scope": "Historical receipt stats authenticated; archive inodes/timestamps are not compared to original runtime stats.",
        "download_integrity_scope": "Whole pinned binding and all member bytes authenticated; recorded ZIP identity is not a new ZIP rehash.",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
    }
    return {"receipt": receipt, "payload": payload, "binding": bundle["binding"],
            "report": report, "intake": intake, "manifest": manifest,
            "ledger": baseline, "ledger_raw": payload[t.LEDGER],
            "selected_sources": sources, "selected_products": products,
            "selected_old": selected_old, "bundles": bundles, "results": results,
            "authorities": authorities, "parser": parser}


def check_original194_current_restore(root, validated, current_intake,
                                      current_manifest, original_core, current_core):
    """Revalidate the current266 restore while historical abd7/bcf5 stays intact."""
    t, c, root = original_core, current_core, Path(root)
    require_original194_core(t)
    require_current194_core(c, t)
    current_raw = c.regular_bytes(root, SPEC["packet"] + "/candidate-inputs.json")
    t.require(current_manifest == c.parse_json(current_raw, "Current continuation manifest")
              and isinstance(current_manifest["base_commit"], str)
              and re.fullmatch(r"[0-9a-f]{40}", current_manifest["base_commit"])
              and current_manifest == c.expected_manifest(
                  SPEC["current_core_git_blob"], current_manifest["base_commit"]),
              "Current194 full manifest is not exactly bound to the selected wrapper")
    expected_manifest = copy.deepcopy(validated["manifest"])
    expected_manifest["base_commit"] = current_manifest["base_commit"]
    expected_manifest["restorer_source_git_blob"] = SPEC["current_core_git_blob"]
    for target in expected_manifest["targets"]:
        target["source_git_blob"] = SPEC["current_source_blobs"][target["module"]]
    target_path = SPEC["packet"] + "/target_constants.py"
    expected_manifest["authority_helper_blobs"][target_path] = SPEC["current_targets_git_blob"]
    t.require(current_manifest == expected_manifest,
              "Current manifest changed beyond three source pins, target-helper pin, self and base")
    t.require(current_intake["status"] == c.APPLICATION_SUCCESS
              and current_intake["schema"] == SPEC["runtime"] + "-intake-v1"
              and current_intake["candidate_manifest"] == c.record(current_raw)
              and current_intake["candidate_base_commit"] == current_manifest["base_commit"]
              and isinstance(current_intake["carrier_commit"], str)
              and re.fullmatch(r"[0-9a-f]{40}", current_intake["carrier_commit"]),
              "Current194 restoration receipt/source identity differs")
    for name, expected in (
        ("target_modules", t.APPLICATION_MODULES),
        ("requested_new_audits", t.APPLICATION_AUDITS),
        ("explicit_endpoint_argument_counts", t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        ("complete_source_public_types", t.APPLICATION_PUBLIC_TYPES),
        ("public_result_types", t.APPLICATION_RESULT_TYPES),
        ("accepted_module_keys", t.APPLICATION_ACCEPTED_KEYS),
        ("imported_module_keys", t.APPLICATION_IMPORTED_KEYS),
        ("retained_not_imported_modules", t.APPLICATION_RETAINED_NOT_IMPORTED_MODULES),
        ("dependency_donors", t.APPLICATION_MODULE_DONORS),
        ("acceptance_authorities", t.APPLICATION_ACCEPTANCE_AUTHORITIES),
        ("producers", validated["intake"]["producers"]),
        ("target_products_absent", [name for m in SPEC["modules"] for name in t.build_paths(m)]),
        ("target_ledger_entry_absent", True),
        ("provenance_only_modules", t.APPLICATION_PROVENANCE_ONLY_MODULES),
    ):
        t.require(current_intake[name] == expected,
                  "Current preserved restoration field differs: " + name)
    for name in (
        "original_bindings", "original_raw_receipts", "original_producer_histories",
        "used_original_files", "dependency_original_files", "known_absent_accepted_ledger_keys",
        "observed_ledger_membership", "absent_accepted_ledger_keys",
        "separately_accepted_keys_absent_from_live_ledger",
        "shared_original_source_product_sets", "preserved_original_ledgers",
        "foundation_entry_present_in_original_ledger", "live_ledger",
    ):
        t.require(current_intake[name] == validated["intake"][name],
                  "Current restoration changed historical authority: " + name)
    expected_helpers = {}
    for label, row in c.APPLICATION_AUTHORITY_HELPERS.items():
        raw = c.regular_bytes(root, row["path"])
        t.require(c.git_blob(raw) == row["git_blob"], "Current helper pin differs: " + label)
        expected_helpers[label] = {**row, **c.record(raw)}
    t.require(current_intake["authority_helpers"] == expected_helpers,
              "Current helper receipt is not the exact selected target-only overlay")
    for counter in (
        "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
        "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results",
    ):
        t.require(current_intake[counter] == 0, "Current restoration performed forbidden work")
    t.require(current_intake["installed_original_files"]
                  == validated["intake"]["installed_original_files"]
              and current_intake["validated_install_plan"] == current_intake["installed_original_files"]
              and set(current_intake["installed_dependency_fingerprints"])
                  == set(validated["intake"]["installed_dependency_fingerprints"])
              and len(current_intake["installed_dependency_fingerprints"]) == 266
              and t.regular_bytes(root, t.LEDGER) == validated["ledger_raw"],
              "Current266 products or genuine6535 ledger restoration differs")
    for name, fingerprint in current_intake["installed_dependency_fingerprints"].items():
        t.require(t.installed_file_fingerprint(root, name) == fingerprint,
                  "A currently restored accepted product changed: " + name)
        t.check_record(t.regular_bytes(root, name),
                       validated["intake"]["installed_original_files"][name], name)
    protected = current_intake["protected_checkout_files"]
    required = set(t.CONTROLS) | set(t.APPLICATION_OWNER_PINS) | set(t.APPLICATION_SUPPORT_FILES)
    required |= {row["path"] for row in c.APPLICATION_AUTHORITY_HELPERS.values()}
    required |= {t.source_path(m) for m in t.APPLICATION_ACCEPTED_MODULES}
    required |= {row["source_path"] for row in current_manifest["targets"]}
    required |= {row["source_checkpoint_path"] for row in current_manifest["targets"]}
    required |= {row["path"] for row in current_manifest["imported_audit_inputs"]}
    required |= {current_manifest["registry_path"], current_manifest["workflow_path"],
                 SPEC["packet"] + "/restore_inputs.py", SPEC["packet"] + "/candidate-inputs.json"}
    t.require(required <= set(protected), "Current protected checkout coverage is incomplete")
    for name, identity in protected.items():
        t.check_record(t.regular_bytes(root, name), identity, "Current protected source: " + name)
    for name in current_intake["protected_absent_agents_files"]:
        t.require(not t.safe_path(root, name).exists() and not t.safe_path(root, name).is_symlink(),
                  "Current instruction absence changed")
    for target in current_manifest["targets"]:
        module, name = target["module"], target["source_path"]
        raw = c.regular_bytes(root, name)
        t.require(c.git_blob(raw) == SPEC["current_source_blobs"][module]
                  and raw == c.regular_bytes(root, target["source_checkpoint_path"])
                  and validated["parser"].imports(raw.decode("utf-8")) == c.APPLICATION_IMPORTS[module]
                  and c.declared_audits(module, raw) == c.APPLICATION_SOURCE_AUDITS[module],
                  "Current source/checkpoint/import/print identity differs: " + module)
        c.require_application_audit_contract(current_manifest, module, raw)
    for row in current_manifest["imported_audit_inputs"]:
        t.require(c.git_blob(c.regular_bytes(root, row["path"])) == row["git_blob"],
                  "A complete imported audit input changed")
    t.require(c.regular_bytes(root, current_manifest["registry_path"])
              == validated["payload"][validated["manifest"]["registry_path"]],
              "The complete13/20 registry was changed")
    return True


def validate_compiled194_copy_plan(root, validated, current_intake, current_manifest,
                                   original_core, current_core):
    """Call before the host copies28 products. This function writes nothing."""
    t, root = original_core, Path(root)
    check_original194_current_restore(
        root, validated, current_intake, current_manifest, t, current_core)
    for module in SPEC["modules"]:
        for name in t.build_paths(module):
            t.require(not t.safe_path(root, name).exists() and not t.safe_path(root, name).is_symlink(),
                      "A fresh path exists before original28 admission: " + name)
    t.require(set(validated["selected_products"]) == set(SPEC["selected_product_paths"])
              and len(validated["selected_products"]) == 28
              and t.LEDGER not in validated["selected_products"],
              "Copy plan is not exactly the four complete original product sets")
    return {"status": "EXACT28_COPY_PLAN_READY_NO_FILES_WRITTEN",
            "files": dict(validated["selected_products"]),
            "records": dict(validated["receipt"]["original_product_records"]),
            "original_pending_module_keys": dict(validated["receipt"]["original_pending_module_keys"]),
            "rejected_partial_paths": list(SPEC["rejected_partial_product_paths"]),
            "ledger_write_permitted": False, "source_write_permitted": False,
            "first_replays_pending": list(SPEC["modules"])}


def snapshot_compiled194_preservation(root, validated, current_intake, current_manifest,
                                      original_core, current_core):
    """After host copies28 products, measure a new real294 before-native snapshot."""
    t, c, root = original_core, current_core, Path(root)
    check_original194_current_restore(root, validated, current_intake, current_manifest, t, c)
    fingerprints = dict(current_intake["installed_dependency_fingerprints"])
    for name, raw in validated["selected_products"].items():
        t.require(t.regular_bytes(root, name) == raw, "Original194 pending copy differs: " + name)
        fingerprints[name] = t.installed_file_fingerprint(root, name)
    t.require(len(fingerprints) == 294, "Accepted266 plus original28 snapshot scope differs")
    remaining = [name for m in SPEC["modules"] if m not in SPEC["selected_modules"]
                 for name in t.build_paths(m)]
    t.require(len(remaining) == 63, "Exactly nine remaining seven-product sets are required")
    for name in remaining:
        t.require(not t.safe_path(root, name).exists() and not t.safe_path(root, name).is_symlink(),
                  "A failed or unbuilt target product was admitted: " + name)
    protected = dict(current_intake["protected_checkout_files"])
    for path in (root / SPEC["packet"]).rglob("*"):
        t.require(not path.is_symlink(), "Current packet contains a symlink")
        if path.is_file():
            name = path.relative_to(root).as_posix()
            protected[name] = t.record(t.regular_bytes(root, name))
    for path in (Path(__file__), Path(c.__file__)):
        name = path.resolve(strict=True).relative_to(root.resolve(strict=True)).as_posix()
        protected[name] = t.record(t.regular_bytes(root, name))
    return {
        "schema": SNAPSHOT_SCHEMA, "status": "EXACT294_FINGERPRINTS_BEFORE_NATIVE",
        "current_source_commit": current_intake["carrier_commit"],
        "current_base_commit": current_manifest["base_commit"],
        "current_manifest_record": c.record(c.regular_bytes(root, SPEC["packet"] + "/candidate-inputs.json")),
        "original_binding": validated["receipt"]["original_binding"],
        "original_pending_module_keys": dict(validated["receipt"]["original_pending_module_keys"]),
        "original_product_records": dict(validated["receipt"]["original_product_records"]),
        "accepted_product_fingerprints": dict(current_intake["installed_dependency_fingerprints"]),
        "installed_pending_fingerprints": {
            name: fingerprints[name] for name in validated["selected_products"]},
        "protected_checkout_files": protected,
        "protected_absent_agents_files": list(current_intake["protected_absent_agents_files"]),
        "genuine_ledger": t.record(validated["ledger_raw"]),
        "expected_final_new_modules": list(SPEC["modules"]),
        "historical_original194_after294_claimed": False,
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }


def validate_compiled194_preservation(root, validated, snapshot,
                                      original_core, current_core, after=False):
    """Read-only294 preservation. A ledger alone never establishes acceptance."""
    t, root = original_core, Path(root)
    require_original194_core(t)
    require_current194_core(current_core, t)
    accepted = snapshot["accepted_product_fingerprints"]
    pending = snapshot["installed_pending_fingerprints"]
    t.require(snapshot["schema"] == SNAPSHOT_SCHEMA
              and snapshot["status"] == "EXACT294_FINGERPRINTS_BEFORE_NATIVE"
              and isinstance(snapshot["current_source_commit"], str)
              and re.fullmatch(r"[0-9a-f]{40}", snapshot["current_source_commit"])
              and snapshot["current_source_commit"] != SPEC["source_commit"]
              and isinstance(snapshot["current_base_commit"], str)
              and re.fullmatch(r"[0-9a-f]{40}", snapshot["current_base_commit"])
              and snapshot["current_manifest_record"]
                  == t.record(t.regular_bytes(root, SPEC["packet"] + "/candidate-inputs.json"))
              and snapshot["original_binding"] == validated["receipt"]["original_binding"]
              and snapshot["original_pending_module_keys"]
                  == validated["receipt"]["original_pending_module_keys"]
              and snapshot["original_product_records"] == validated["receipt"]["original_product_records"]
              and snapshot["genuine_ledger"] == t.record(validated["ledger_raw"])
              and set(accepted) == set(validated["intake"]["installed_dependency_fingerprints"])
              and len(accepted) == 266
              and set(pending) == set(validated["selected_products"]) == set(SPEC["selected_product_paths"])
              and len(pending) == 28 and not (set(accepted) & set(pending))
              and snapshot["expected_final_new_modules"] == SPEC["modules"]
              and snapshot["historical_original194_after294_claimed"] is False
              and snapshot["source_overwrites"] == snapshot["ledger_entries_synthesized"] == 0,
              "Original194 current294 preservation snapshot scope differs")
    for name, fingerprint in {**accepted, **pending}.items():
        t.require(t.installed_file_fingerprint(root, name) == fingerprint,
                  "An accepted or reused original product was regenerated: " + name)
        identity = (validated["receipt"]["original_product_records"][name] if name in pending
                    else validated["intake"]["installed_original_files"][name])
        t.check_record(t.regular_bytes(root, name), identity, "Preserved original product: " + name)
    for name, identity in snapshot["protected_checkout_files"].items():
        t.check_record(t.regular_bytes(root, name), identity, "Preserved source/control: " + name)
    for name in snapshot["protected_absent_agents_files"]:
        t.require(not t.safe_path(root, name).exists() and not t.safe_path(root, name).is_symlink(),
                  "Continuation created an instruction file")
    baseline = validated["ledger"]
    raw = t.regular_bytes(root, t.LEDGER)
    final = t.parse_json(raw, "Continuation genuine ledger")
    final_products = {}
    if not after:
        t.require(raw == validated["ledger_raw"] and final == baseline
                  and all(m not in baseline for m in SPEC["modules"]),
                  "Pre-native genuine6535 ledger changed or contains a fresh key")
        for module in SPEC["modules"]:
            if module not in SPEC["selected_modules"]:
                for name in t.build_paths(module):
                    t.require(not t.safe_path(root, name).exists() and not t.safe_path(root, name).is_symlink(),
                              "An unbuilt or failed target appeared before Lean")
        new_keys = {}
    else:
        for module in t.APPLICATION_ACCEPTED_MODULES + SPEC["modules"]:
            for name in t.build_paths(module):
                final_products[name] = t.record(t.regular_bytes(root, name))
        t.require(len(final_products) == 357, "Final266 plus91 product coverage differs")
        new_keys = {
            module: t.replay_key(t.regular_bytes(root, t.object_stem(module) + ".olean"),
                                t.regular_bytes(root, t.object_stem(module) + ".trace"))
            for module in SPEC["modules"]}
        for module, key in validated["receipt"]["original_pending_module_keys"].items():
            t.require(new_keys[module] == key, "An original pending object/trace key changed")
        t.require(set(final) == set(baseline) | set(new_keys)
                  and not (set(baseline) & set(new_keys))
                  and all(final[module] == key for module, key in baseline.items())
                  and all(final[module] == key for module, key in new_keys.items()),
                  "Final ledger is not genuine6535 plus exactly thirteen FIRST keys")
    return {
        "status": "ORIGINAL294_PRESERVATION_PASSED_AFTER" if after else "ORIGINAL294_PRESERVATION_PASSED_BEFORE",
        "preserved_accepted_products": 266, "preserved_compiled_pending_products": 28,
        "original_pending_module_keys": dict(validated["receipt"]["original_pending_module_keys"]),
        "final_new_module_keys": new_keys, "final_product_records": final_products,
        "genuine_baseline_ledger": t.record(validated["ledger_raw"]),
        "current_ledger": t.record(raw),
        "first_replay_and_full_audit_acceptance": "HOST_CANONICAL_REPORT_AND_FULL_IMPORTED_AUDITS_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }


def validate_compiled194_canonical_completion(root, validated, snapshot, current_manifest,
                                              report, log_text, original_core, current_core):
    """Require all13 genuine FIRST replays and20 audits; imported audits remain separate."""
    t, c = original_core, current_core
    after = validate_compiled194_preservation(
        root, validated, snapshot, t, c, after=True)
    c.validate_report(report, snapshot["current_source_commit"])
    t.require(isinstance(report["source_commit"], str)
              and re.fullmatch(r"[0-9a-f]{40}", report["source_commit"])
              and report["source_commit"] == snapshot["current_source_commit"]
              and report["source_commit"] != SPEC["source_commit"]
              and current_manifest == c.parse_json(
                  c.regular_bytes(root, SPEC["packet"] + "/candidate-inputs.json"), "Current bound manifest")
              and report["mode"] == "changed"
              and report["base"] == current_manifest["base_commit"] == snapshot["current_base_commit"]
              and report["requested_build_modules"] == sorted(SPEC["modules"])
              and report["requested_audit_projects"] == [SPEC["project"]],
              "Current canonical continuation report identity or requested scope differs")
    replay = report["phases"]["kernel_replay"]
    t.require(replay["module_count"] == replay["requested_replay_count"] == 13
              and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
              and replay["accepted_module_keys"] == after["final_new_module_keys"]
              and report["phases"]["axioms"]["endpoint_entries_checked"] == 20,
              "All thirteen FIRST replays and twenty full source audits are required")
    for module in SPEC["modules"] + c.APPLICATION_IMPORTED_MODULES:
        t.require(report["source_modules_sha256"][module]
                  == c.sha(c.regular_bytes(root, c.source_path(module))),
                  "Current canonical source binding differs: " + module)
    t.require(isinstance(log_text, str), "Current canonical diagnostic text is required")
    repeated = [
        line for line in log_text.splitlines()
        if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module)
                         + r"(?![A-Za-z0-9_.])", line)
               for module in SPEC["selected_modules"])
        and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))
    ]
    t.require(not repeated, "A reused original194 successful source was compiled again")
    return {
        "schema": "p196-original194-four-compiled-canonical-continuation-v1",
        "status": "FOUR_ORIGINAL_BUILDS_PRESERVED_THIRTEEN_FIRST_REPLAYS_PASSED",
        "source_commit": report["source_commit"], "original_source_commit": SPEC["source_commit"],
        "original_run_id": SPEC["run_id"],
        "preservation": after, "reused_source_builds": 4, "remaining_source_builds": 9,
        "first_official_replays": 13, "full_source_audits": 20, "explicit_arguments": 373,
        "unexpected_original_compilations": repeated,
        "full_imported_example_acceptance": "THIRTEEN_FILES_TWENTY_FULL_EXAMPLES_STILL_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }
