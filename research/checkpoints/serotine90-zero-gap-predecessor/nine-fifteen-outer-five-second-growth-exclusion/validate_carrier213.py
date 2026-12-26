#!/usr/bin/env python3
"""Read-only213 carrier validation; retain all original194 authority and actual before294 custody."""
import copy
import hashlib
import importlib.util
from pathlib import Path
import json

SPEC213 = json.loads(r'''{
  "schema": "p196-original213-carried194-authority-v1",
  "source_commit": "c2d5f8ca8374eb025298a518dc49a11cbd6a3384",
  "run_id": 51904249085,
  "job_id": 160474582630,
  "run_attempt": 1,
  "artifact": {
    "id": 17895183389,
    "name": "serotine90-nine-fifteen-outer-five-second-growth-exclusion-evidence-51904249085-1",
    "bytes": 1556744619,
    "sha256": "bc74f1fb18b4d84979e9f4025f17a0f6afaa03c8757b67f3eb81e557ee3a8094"
  },
  "source_tree": "d160e8ecd593b39330e9e505c405037296559c81",
  "base_commit": "1bc64fc2bd941072c78724f82e9fb2e29639e70d",
  "packet": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion",
  "runtime": "serotine90-nine-fifteen-outer-five-second-growth-exclusion",
  "project": "Actual196ZeroGapOuterFiveSecondGrowthExclusion",
  "workflow": ".github/workflows/research-serotine90-nine-fifteen-outer-five-second-growth-exclusion.yml",
  "original_core_git_blob": "d205dc2b5b4c2f6053058eb80d54cab53aca2bee",
  "original_targets_git_blob": "dd97a3e2570e854a2e892e12d65f627add0c5e68",
  "original_admission_git_blob": "49bc3e0a661b02106d354c7b48c9edc600862a1e",
  "current_core_git_blob": "f18dcb2edadc2cf77ada05a39c506521bb8a01d4",
  "current_targets_git_blob": "1e851b0cfbacb8cc3a2301cdc843719eb13851b6",
  "current_admission_git_blob": "6a3b686e780f419f8fa6d07aa9472987b4a598ac",
  "raw_receipt_pins": {
    "artifact-bindings.json": {
      "bytes": 6781311,
      "computed_git_blob": "e5c26f0e52b4be38077b3b8a52d7698ddb50a5d5",
      "sha256": "464918cdf56be16c75d267ec27bd0a113a5a6aa0c1c419d53767427073eadba8"
    },
    "lean/.lake/kernel-replay-ok.json": {
      "bytes": 6535,
      "computed_git_blob": "4e6549d572829c80184a6505df0ac37a6a87938a",
      "sha256": "42fb48f8d6a7d313b31b86114e5502da47d7e8d0798556293b7af4edace7a972"
    },
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-compiled-prefix-intake.json": {
      "bytes": 10559525,
      "computed_git_blob": "475b89dee291ba788ff396cbbd3bbd0eb9ef5e72",
      "sha256": "40b3e41beed63c4db1afff1a59956a30b44c14527ab39f283996f446b2b68c64"
    },
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-intake.json": {
      "bytes": 18840424,
      "computed_git_blob": "9fbdaeb601fa4cb86b8636f3cbcc784e884ab86e",
      "sha256": "f8500e51ce5a7c1dc4b962564fd0691fae49bc4048fc6ac0efa87eaa8511cae1"
    },
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-original194-artifact-metadata.json": {
      "bytes": 804,
      "computed_git_blob": "32d22f98ce8c18637048ee6ec202bb4d3af9eb7e",
      "sha256": "740b223fea36ddddfa36c9abc157a29a064ebda6ae3fecffdb3e469b6f83708b"
    },
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-original194-download.json": {
      "bytes": 1613,
      "computed_git_blob": "16447525bda2dd94e502e3ac353ac79f9b467fd2",
      "sha256": "2244ed10c8362ac1ef0297e4c2050442c131cb501d7cb97ac7f89a9b6afa47a0"
    },
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-verification.json": {
      "bytes": 833761,
      "computed_git_blob": "2916089dc8412ca3c970f0913d4cf09f97399280",
      "sha256": "444730807af8052f3d52ae75b1a670b7e2346ded81fc56d780b5c19d72a3b847"
    }
  },
  "fixed_files": {
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/restore_inputs.py": "d205dc2b5b4c2f6053058eb80d54cab53aca2bee",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/target_constants.py": "dd97a3e2570e854a2e892e12d65f627add0c5e68",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/candidate-inputs.json": "deea344cf711b5b96843b564eaa0458b536d8d71",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/preflight.py": "86259476b277c217ab8cecb51ca0cb9629968a97",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/check.py": "cbc09feba4cafc50b5b4636459f0156ec8425932",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/collect_evidence.py": "104ca0bd68289ddc6ca883895fc6074e0e1a533b",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/run_imported_audits.py": "6251cff0482fb2ea8a38b91f05da0d0f80dae1c4",
    "lean/registry.d/Actual196ZeroGapOuterFiveSecondGrowthExclusion.json": "f2be64e5a8374d42ce9c5471db4205a0fd569f74",
    ".github/workflows/research-serotine90-nine-fifteen-outer-five-second-growth-exclusion.yml": "5ade753a670b5ade04172c827a4ff4e1c1e9676d",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/uniform_authority.py": "d01c2f0bf12c7e0b9961de35c187d222ad8b8eeb",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/history_authority.py": "de57acd31876a8848f430c828fb913920aa6f504",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/prefix_authority.py": "29669c967b10018b902b630efaf36e2d460505d7",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/prepare_pending_core.py": "f0fb369888482bba759cefe47fd62e77902c6ce4",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/pending_original_authority.py": "334519f1f7d59aa3a6d62e01468044d39176100d",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/authority_centralone_restore.py": "a4ba5e14a2b01ba2912f7850bd3df2de289f53a1",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/authority_actual1359_restore.py": "d42e22c4810cc75ebe89d204e182019a331dafa9",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/admit_actual1359.py": "41abf702088991b589464ce82e07d11343171f6d",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/workflow.yml": "5ade753a670b5ade04172c827a4ff4e1c1e9676d",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/admit_compiled194.py": "49bc3e0a661b02106d354c7b48c9edc600862a1e",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/resume_compiled194.py": "4cd0957d0d5e00f1f30f5f3df1baafd24975a8f3",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/fetch_original194.py": "c59d4d272f4bf2956b86c7bb71cd3c601e97fb1f"
  },
  "source_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenGrowingFiveRowSupport": "cdc48d052b4be0e6fb5536ba6f4be95ac78b4889",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry": "ea4012b96675e27403b6cdb61553cc9f2f7bcc42",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates": "ae81e8518039254d34bc42ca0143619cb79798d7",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowResidualExclusion": "5fc6a8e23113124a1c72613eb2de425809ddd84a",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenResidualFiveRowClock": "521cec310521fd25951414e4ad04fcdb59e76d53",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthGeometry": "feb16ddf6b8e450faddb664f55e033895ee58117",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthCertificates": "bdc16e6865fd9f93fe87a2355ce33d42411353db",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthResidualExclusion": "91af757d7d369c413fa7dfe091aca3320a09ce5d",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenNongrowingBClock": "bd8fe8c47f24180fa35939d34ef4817cd6d92c7a",
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveTwoOneIncoming": "76ef6652cc6f6a71e9bd8000e73cde0c3d58c9a0",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenOuterFiveIncomingSupport": "cb8d823a65bccd3d6668d604b71ee0d2e8c24780",
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveSecondGrowth": "e1b6189e7b58051c7d0973feab09d472106ffebf",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenSecondGrowthFourthFour": "a9c0408dc9dc4928558a988eae2da317598cec3e"
  },
  "selected_current_source_blobs": {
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
  "selected_repairs": [
    {
      "module": "ZeroGapNineFifteenFiveRowCertificates",
      "original": "ae81e8518039254d34bc42ca0143619cb79798d7",
      "selected": "a1e3f417cfde612cce04f7634c3698af9a5e6f7c",
      "index": "fde76c0b1ebb15473069891c0b865be0ed147b26",
      "peer": "PENDING_ROOT"
    },
    {
      "module": "ZeroGapNineFifteenDoubleGrowthCertificates",
      "original": "bdc16e6865fd9f93fe87a2355ce33d42411353db",
      "selected": "dec2fcc3358dbc7ca0fbaa8f3e4d8043d9ca4338",
      "index": "755b6c8cf42f3dcade5150783c5d25c8e08762c9",
      "peer": "10b1a6cc56bf3452beb79593445062fec472638e"
    },
    {
      "module": "ZeroGapOuterFiveSecondGrowth",
      "original": "e1b6189e7b58051c7d0973feab09d472106ffebf",
      "selected": "248339fbb01ee28788556f5d7aef1d7b2644f3a1",
      "index": "755b6c8cf42f3dcade5150783c5d25c8e08762c9",
      "peer": "10b1a6cc56bf3452beb79593445062fec472638e"
    }
  ],
  "expected_bound_payloads": 18887,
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
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-compiled-prefix-after.json",
    "serotine90-nine-fifteen-outer-five-second-growth-exclusion-full-imported-audits.json"
  ],
  "nested194_prefix": "original/compiled194/",
  "view_prefixes": {
    "compiled194": "original/compiled194/",
    "centralone": "original/compiled194/original/centralone/",
    "uniform": "original/compiled194/original/centralone/original/uniform/",
    "history": "original/compiled194/original/centralone/original/history/",
    "actual1359": "original/compiled194/original/actual1359/"
  },
  "original194_zip_custody": {
    "accepted_result_claimed": false,
    "case_aliases_synthesized": 0,
    "download_status": "EXACT_ORIGINAL194_ZIP_AND_COMPLETE_MEMBERS_VERIFIED",
    "expected_bytes": 1524872168,
    "expected_sha256": "fbe2aa14962c3a2e3341be19452c3ed375507380bbbe06fd9b9f8e06ebd3b63a",
    "original_artifact_id": 17887531874,
    "original_run_id": 51881813141,
    "status": "NOT_DUPLICATED_AFTER_COMPLETE_EXTRACTION"
  },
  "original213_before_path": "serotine90-nine-fifteen-outer-five-second-growth-exclusion-compiled-prefix-intake.json",
  "original213_after_path": "serotine90-nine-fifteen-outer-five-second-growth-exclusion-compiled-prefix-after.json",
  "failure": {
    "diagnostic_tail_git_blob": "35eb59dc2e8eb9f890227453a6489c07cd98d3f4",
    "diagnostic_tail_utf8_bytes": 8044,
    "status": "failed",
    "returncode": 1,
    "phases": [
      "rules",
      "build"
    ],
    "selected_failed_modules": [
      "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates",
      "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthCertificates",
      "P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveSecondGrowth"
    ]
  },
  "historical_instruction": {
    "path": "AGENTS.md",
    "source_commit": "c2d5f8ca8374eb025298a518dc49a11cbd6a3384",
    "computed_git_blob": "08af4a0f492127612e865341a43a1f9a8dc9037f",
    "bytes": 4678,
    "sha256": "3791cfaa15295d0f3c3e833bb7d5cb3a8ee147ef45a1f1760ef84fa773d0ed0b",
    "allowed_omitted_protected_paths": [
      "AGENTS.md"
    ]
  },
  "source_route_evidence": [
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/restore_inputs.py",
      "expected": "d205dc2b5b4c2f6053058eb80d54cab53aca2bee",
      "actual": "d205dc2b5b4c2f6053058eb80d54cab53aca2bee",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/target_constants.py",
      "expected": "dd97a3e2570e854a2e892e12d65f627add0c5e68",
      "actual": "dd97a3e2570e854a2e892e12d65f627add0c5e68",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/candidate-inputs.json",
      "expected": "deea344cf711b5b96843b564eaa0458b536d8d71",
      "actual": "deea344cf711b5b96843b564eaa0458b536d8d71",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/preflight.py",
      "expected": "86259476b277c217ab8cecb51ca0cb9629968a97",
      "actual": "86259476b277c217ab8cecb51ca0cb9629968a97",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/check.py",
      "expected": "cbc09feba4cafc50b5b4636459f0156ec8425932",
      "actual": "cbc09feba4cafc50b5b4636459f0156ec8425932",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/collect_evidence.py",
      "expected": "104ca0bd68289ddc6ca883895fc6074e0e1a533b",
      "actual": "104ca0bd68289ddc6ca883895fc6074e0e1a533b",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/run_imported_audits.py",
      "expected": "6251cff0482fb2ea8a38b91f05da0d0f80dae1c4",
      "actual": "6251cff0482fb2ea8a38b91f05da0d0f80dae1c4",
      "match": true
    },
    {
      "path": "lean/registry.d/Actual196ZeroGapOuterFiveSecondGrowthExclusion.json",
      "expected": "f2be64e5a8374d42ce9c5471db4205a0fd569f74",
      "actual": "f2be64e5a8374d42ce9c5471db4205a0fd569f74",
      "match": true
    },
    {
      "path": ".github/workflows/research-serotine90-nine-fifteen-outer-five-second-growth-exclusion.yml",
      "expected": "5ade753a670b5ade04172c827a4ff4e1c1e9676d",
      "actual": "5ade753a670b5ade04172c827a4ff4e1c1e9676d",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/uniform_authority.py",
      "expected": "d01c2f0bf12c7e0b9961de35c187d222ad8b8eeb",
      "actual": "d01c2f0bf12c7e0b9961de35c187d222ad8b8eeb",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/history_authority.py",
      "expected": "de57acd31876a8848f430c828fb913920aa6f504",
      "actual": "de57acd31876a8848f430c828fb913920aa6f504",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/prefix_authority.py",
      "expected": "29669c967b10018b902b630efaf36e2d460505d7",
      "actual": "29669c967b10018b902b630efaf36e2d460505d7",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/prepare_pending_core.py",
      "expected": "f0fb369888482bba759cefe47fd62e77902c6ce4",
      "actual": "f0fb369888482bba759cefe47fd62e77902c6ce4",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/pending_original_authority.py",
      "expected": "334519f1f7d59aa3a6d62e01468044d39176100d",
      "actual": "334519f1f7d59aa3a6d62e01468044d39176100d",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/authority_centralone_restore.py",
      "expected": "a4ba5e14a2b01ba2912f7850bd3df2de289f53a1",
      "actual": "a4ba5e14a2b01ba2912f7850bd3df2de289f53a1",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/authority_actual1359_restore.py",
      "expected": "d42e22c4810cc75ebe89d204e182019a331dafa9",
      "actual": "d42e22c4810cc75ebe89d204e182019a331dafa9",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/admit_actual1359.py",
      "expected": "41abf702088991b589464ce82e07d11343171f6d",
      "actual": "41abf702088991b589464ce82e07d11343171f6d",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/workflow.yml",
      "expected": "5ade753a670b5ade04172c827a4ff4e1c1e9676d",
      "actual": "5ade753a670b5ade04172c827a4ff4e1c1e9676d",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/admit_compiled194.py",
      "expected": "49bc3e0a661b02106d354c7b48c9edc600862a1e",
      "actual": "49bc3e0a661b02106d354c7b48c9edc600862a1e",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/resume_compiled194.py",
      "expected": "4cd0957d0d5e00f1f30f5f3df1baafd24975a8f3",
      "actual": "4cd0957d0d5e00f1f30f5f3df1baafd24975a8f3",
      "match": true
    },
    {
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion/fetch_original194.py",
      "expected": "c59d4d272f4bf2956b86c7bb71cd3c601e97fb1f",
      "actual": "c59d4d272f4bf2956b86c7bb71cd3c601e97fb1f",
      "match": true
    }
  ],
  "scope": {
    "old_modules": 38,
    "old_products": 266,
    "selected_compiled_modules": 4,
    "selected_compiled_products": 28,
    "remaining_builds": 9,
    "first_replays": 13,
    "full_source_endpoints": 20,
    "full_imported_examples": 20,
    "explicit_arguments": 373,
    "before_products": 294,
    "final_products": 357,
    "baseline_ledger_bytes": 6535
  },
  "original_after294_claimed": false,
  "accepted_result": false
}''')

def load_original213_module(directory, name, label, t):
    """Load only a byte-pinned ordinary historical module; never call its main."""
    path = Path(directory) / SPEC213["packet"] / name
    relative = SPEC213["packet"] + "/" + name
    raw = t.regular_bytes(directory, relative)
    t.require(t.git_blob(raw) == SPEC213["fixed_files"][relative],
              "Original213 fixed historical module differs: " + name)
    spec = importlib.util.spec_from_file_location("original213_" + label, path)
    t.require(spec is not None and spec.loader is not None, "Original213 loader unavailable")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    t.require(module.__name__ != "__main__", "A historical main may not execute")
    return module

def read_bound213(directory, files, name, t):
    t.require(name in files, "Original213 required member is absent: " + name)
    raw = t.regular_bytes(directory, name)
    t.check_record(raw, files[name], "Original213 selected raw member: " + name)
    return raw

def stream_bound213(directory, name, identity, t):
    """Authenticate complete payload bytes without retaining another full archive."""
    t.require(isinstance(name, str) and name == Path(name).as_posix()
              and not Path(name).is_absolute() and ".." not in Path(name).parts
              and "\\" not in name and "\0" not in name
              and isinstance(identity, dict) and set(identity) == {"bytes", "sha256"}
              and type(identity["bytes"]) is int and identity["bytes"] >= 0,
              "Original213 noncanonical bound member")
    path = t.safe_path(directory, name)
    t.require(path.is_file() and not path.is_symlink(), "Original213 member is not regular")
    before = path.stat()
    digest, count = hashlib.sha256(), 0
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            count += len(chunk)
            t.require(count <= identity["bytes"], "Original213 member exceeds bound")
            digest.update(chunk)
    after = path.stat()
    t.require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns)
              == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
              and count == before.st_size == identity["bytes"]
              and digest.hexdigest() == identity["sha256"],
              "Original213 bound member changed: " + name)

def validate_protected213(protected, directory, files, root, t, label):
    """Retain the exact historical AGENTS omission without fabricating a member."""
    t.require(isinstance(protected, dict), label + " is not a mapping")
    omitted = set(protected) - set(files)
    historical = SPEC213["historical_instruction"]
    t.require(omitted <= {"AGENTS.md"}
              and historical["allowed_omitted_protected_paths"] == ["AGENTS.md"],
              label + " has an unapproved omission")
    omissions = {}
    for name, identity in protected.items():
        if name in files:
            t.check_record(read_bound213(directory, files, name, t), identity, label + ": " + name)
        else:
            raw = t.regular_bytes(root, name)
            t.require(name == "AGENTS.md" and t.git_blob(raw) == historical["computed_git_blob"]
                      and len(raw) == historical["bytes"] and t.sha(raw) == historical["sha256"],
                      "Original213 historical instruction differs")
            t.check_record(raw, identity, "Original213 authenticated intake instruction")
            omissions[name] = {
                "archive_member_present": False,
                "historical_source_commit": SPEC213["source_commit"],
                "historical_source_git_blob": historical["computed_git_blob"],
                "original_intake_identity": copy.deepcopy(identity),
                "current_unchanged_identity": t.record(raw),
                "resolution": "EXACT_HISTORICAL_GIT_AND_AUTHENTICATED_INTAKE_NOT_ARCHIVE_RECONSTRUCTION",
            }
    return omissions

def validate_original213_intake(directory, files, root, original, admission, validated, manifest, t):
    """Compare the entire original restoration projection with the nested authority."""
    read = lambda name: read_bound213(directory, files, name, t)
    raw = read(SPEC213["runtime"] + "-intake.json")
    intake = t.parse_json(raw, "Original213 complete accepted-input restoration")
    prior = validated["intake"]
    variable = {
        "carrier_commit", "candidate_base_commit", "candidate_manifest", "authority_helpers",
        "protected_checkout_files", "protected_absent_agents_files",
        "installed_dependency_fingerprints",
    }
    t.require(set(intake) == set(prior)
              and all(intake[name] == prior[name] for name in set(prior) - variable),
              "Original213 changed an immutable historical restoration field")
    t.require(intake["carrier_commit"] == SPEC213["source_commit"]
              and intake["candidate_base_commit"] == SPEC213["base_commit"]
              and intake["candidate_manifest"]
                  == t.record(read(SPEC213["packet"] + "/candidate-inputs.json"))
              and intake["status"] == original.APPLICATION_SUCCESS,
              "Original213 restoration source or manifest binding differs")
    expected_helpers = {
        label: {**row, **t.record(read(row["path"]))}
        for label, row in original.APPLICATION_AUTHORITY_HELPERS.items()}
    t.require(intake["authority_helpers"] == expected_helpers,
              "Original213 authority-helper receipt differs")
    for row in original.APPLICATION_AUTHORITY_HELPERS.values():
        t.require(t.git_blob(read(row["path"])) == row["git_blob"],
                  "Original213 authority helper bytes differ")
    for module in original.APPLICATION_ACCEPTED_MODULES:
        for name in [t.source_path(module), *t.build_paths(module)]:
            t.require(read(name) == validated["selected_old"][module][name],
                      "Original213 altered an accepted source/product: " + name)
    fingerprints = intake["installed_dependency_fingerprints"]
    old_paths = {name for m in original.APPLICATION_ACCEPTED_MODULES for name in t.build_paths(m)}
    t.require(set(fingerprints) == old_paths and len(fingerprints) == 266,
              "Original213 accepted fingerprint coverage differs")
    for name, fingerprint in fingerprints.items():
        admission.check_original194_fingerprint(t, read(name), fingerprint, name)
    protected = intake["protected_checkout_files"]
    required = set(t.CONTROLS) | set(original.APPLICATION_OWNER_PINS)
    required |= set(original.APPLICATION_SUPPORT_FILES) | set(SPEC213["fixed_files"])
    required |= {row["path"] for row in original.APPLICATION_AUTHORITY_HELPERS.values()}
    required |= {t.source_path(m) for m in original.APPLICATION_ACCEPTED_MODULES}
    required |= {row["source_path"] for row in manifest["targets"]}
    required |= {row["source_checkpoint_path"] for row in manifest["targets"]}
    required |= {row["path"] for row in manifest["imported_audit_inputs"]}
    t.require(required <= set(protected), "Original213 protected source coverage differs")
    omissions = validate_protected213(protected, directory, files, root, t, "Original213 protected")
    absent = intake["protected_absent_agents_files"]
    t.require(isinstance(absent, list) and len(absent) == len(set(absent))
              and all(isinstance(name, str) and name not in files
                      and name not in protected and not Path(name).is_absolute()
                      and name == Path(name).as_posix() and ".." not in Path(name).parts
                      for name in absent),
              "Original213 absent-instruction observations differ")
    for target in manifest["targets"]:
        module, name = target["module"], target["source_path"]
        raw_source = read(name)
        t.require(t.git_blob(raw_source) == SPEC213["source_blobs"][module]
                  and raw_source == read(target["source_checkpoint_path"])
                  and validated["parser"].imports(raw_source.decode("utf-8"))
                      == original.APPLICATION_IMPORTS[module]
                  and original.declared_audits(module, raw_source)
                      == original.APPLICATION_SOURCE_AUDITS[module],
                  "Original213 source/checkpoint/import/print identity differs: " + module)
        original.require_application_audit_contract(manifest, module, raw_source)
    for row in manifest["imported_audit_inputs"]:
        t.require(t.git_blob(read(row["path"])) == row["git_blob"],
                  "Original213 full imported-example source differs")
    return intake, raw, omissions

def validate_original213_failure(directory, files, original, manifest, t):
    read = lambda name: read_bound213(directory, files, name, t)
    report_raw = read(SPEC213["runtime"] + "-verification.json")
    report = t.parse_json(report_raw, "Original213 complete failed canonical report")
    phases, expected = report["phases"], SPEC213["failure"]
    build = phases["build"]
    tail = build["diagnostic_tail"]
    t.require(report["schema"] == 1 and report["status"] == "failed"
              and report["source_commit"] == SPEC213["source_commit"]
              and report["mode"] == "changed" and report["base"] == SPEC213["base_commit"]
              and report["toolchain"] == t.TOOLCHAIN
              and report["verification_script_sha256"] == t.CONTROL_PINS["tools/verify.py"]
              and report["verification_support_sha256"]["lean_source.py"]
                  == t.CONTROL_PINS["tools/lean_source.py"]
              and set(report["allowed_axioms"]) == t.AXIOMS
              and report["requested_build_modules"] == sorted(original.APPLICATION_MODULES)
              and report["requested_audit_projects"] == [SPEC213["project"]]
              and set(phases) == {"rules", "build"}
              and phases["rules"]["status"] == "passed"
              and phases["rules"].get("errors", []) == []
              and set(build) == {"status", "returncode", "diagnostic_tail"}
              and build["status"] == "failed" and build["returncode"] == 1
              and isinstance(tail, str)
              and len(tail.encode("utf-8")) == expected["diagnostic_tail_utf8_bytes"]
              and t.git_blob(tail.encode("utf-8")) == expected["diagnostic_tail_git_blob"]
              and "lake build failed" in report["errors"] and not report.get("endpoint_audits"),
              "Original213 is not the exact failed pre-replay report")
    for module in original.APPLICATION_MODULES + original.APPLICATION_IMPORTED_MODULES:
        t.require(report["source_modules_sha256"][module] == t.sha(read(t.source_path(module))),
                  "Original213 canonical source binding differs: " + module)
    return {
        "status": "FOUR_PRIOR_COMPILES_CARRIED_NO_FIRST_REPLAY_OR_FULL_AUDIT",
        "original_report": t.record(report_raw),
        "failed_build_phase": copy.deepcopy(build),
        "official_first_replays": 0, "full_endpoint_audits": 0, "full_imported_audits": 0,
        "stack_location": None,
        "diagnostic_scope": "Exact8044-byte saved tail; unlocalized FiveRow stack overflow, DoubleGrowth Boolean residue, and OuterFive Omega failure. No missing earlier diagnostic is reconstructed.",
    }

def validate_original213_download(directory, files, admission, t):
    read = lambda name: read_bound213(directory, files, name, t)
    download_raw = read(SPEC213["runtime"] + "-original194-download.json")
    metadata_raw = read(SPEC213["runtime"] + "-original194-artifact-metadata.json")
    download = t.parse_json(download_raw, "Original213 sole historical194 download")
    metadata = t.parse_json(metadata_raw, "Original213 saved original194 artifact metadata")
    old = admission.SPEC
    expected = {name: old[name] for name in ("source_commit", "run_id", "job_id", "run_attempt", "artifact")}
    artifact = old["artifact"]
    t.require(download["schema"] == "p196-original194-authenticated-download-v1"
              and download["status"] == "EXACT_ORIGINAL194_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"
              and download["source_commit"] == SPEC213["source_commit"]
              and download["original"] == expected and download["archive_acquisitions"] == 1
              and download["member_bytes_rewritten"] == download["case_aliases_synthesized"] == 0
              and download["ledger_entries_synthesized"] == download["instruction_files_synthesized"] == 0
              and download["exact_case_sensitive_inventory"] is True
              and download["bound_payloads"] == 18305 and download["total_files"] == 18306
              and download["original_binding"] == old["raw_receipt_pins"]["artifact-bindings.json"]
              and download["directory"] == SPEC213["runtime"] + "-compiled194-donor"
              and download["archive"] == {"path": SPEC213["runtime"] + "-original194.zip",
                                           "bytes": artifact["bytes"], "sha256": artifact["sha256"]}
              and download["artifact_metadata"]
                  == {**t.record(metadata_raw), "computed_git_blob": t.git_blob(metadata_raw)},
              "Original213 historical194 acquisition/extraction receipt differs")
    t.require(metadata["id"] == artifact["id"] and metadata["name"] == artifact["name"]
              and metadata["size_in_bytes"] == artifact["bytes"]
              and metadata["digest"] == "sha256:" + artifact["sha256"]
              and metadata["expired"] is False
              and metadata["workflow_run"]["id"] == old["run_id"]
              and metadata["workflow_run"]["head_sha"] == old["source_commit"],
              "Original213 saved historical194 artifact metadata differs")
    return download_raw, metadata_raw

def validate_original213_before(directory, files, root, admission, validated, intake, intake_raw,
                                manifest_raw, historical_download_raw, t):
    read = lambda name: read_bound213(directory, files, name, t)
    raw = read(SPEC213["original213_before_path"])
    receipt = t.parse_json(raw, "Original213 actual original294 before-native receipt")
    expected_helpers = {
        "restore_inputs.py": SPEC213["original_core_git_blob"],
        "admit_compiled194.py": SPEC213["original_admission_git_blob"],
        "fetch_original194.py": SPEC213["fixed_files"][SPEC213["packet"] + "/fetch_original194.py"],
    }
    t.require(receipt["schema"] == "p196-original194-four-compiled-continuation-intake-v1"
              and receipt["status"] == "FOUR_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_THIRTEEN_FIRST_REPLAYS_PENDING"
              and receipt["source_commit"] == SPEC213["source_commit"]
              and receipt["current_manifest"] == t.record(manifest_raw)
              and receipt["current_accepted_intake"] == t.record(intake_raw)
              and receipt["original_zip_authentication"] == t.record(historical_download_raw)
              and receipt["immutable_helpers"] == expected_helpers
              and receipt["admission"] == validated["receipt"]
              and receipt["copy_plan_records"] == validated["receipt"]["original_product_records"]
              and receipt["original_pending_module_keys"] == validated["receipt"]["original_pending_module_keys"]
              and receipt["copied_products"] == 28
              and receipt["compiler_invocations"] == receipt["kernel_replay_invocations"] == 0
              and receipt["ledger_entries_synthesized"] == receipt["source_overwrites"] == 0,
              "Original213 carried four-compile admission receipt differs")
    snapshot = receipt["snapshot"]
    t.require(snapshot["schema"] == admission.SNAPSHOT_SCHEMA
              and snapshot["status"] == "EXACT294_FINGERPRINTS_BEFORE_NATIVE"
              and snapshot["current_source_commit"] == SPEC213["source_commit"]
              and snapshot["current_base_commit"] == SPEC213["base_commit"]
              and snapshot["current_manifest_record"] == t.record(manifest_raw)
              and snapshot["original_binding"] == validated["receipt"]["original_binding"]
              and snapshot["original_pending_module_keys"] == validated["receipt"]["original_pending_module_keys"]
              and snapshot["original_product_records"] == validated["receipt"]["original_product_records"]
              and snapshot["accepted_product_fingerprints"] == intake["installed_dependency_fingerprints"]
              and set(snapshot["installed_pending_fingerprints"]) == set(validated["selected_products"])
              and len(snapshot["installed_pending_fingerprints"]) == 28
              and snapshot["genuine_ledger"] == t.record(validated["ledger_raw"])
              and snapshot["expected_final_new_modules"] == admission.SPEC["modules"]
              and snapshot["historical_original194_after294_claimed"] is False
              and snapshot["source_overwrites"] == snapshot["ledger_entries_synthesized"] == 0,
              "Original213 actual294 snapshot identity or scope differs")
    for name, fingerprint in snapshot["installed_pending_fingerprints"].items():
        raw_product = read(name)
        t.require(raw_product == validated["selected_products"][name],
                  "Original213 carried pending product differs from original194: " + name)
        admission.check_original194_fingerprint(t, raw_product, fingerprint, name)
    t.require(set(intake["protected_checkout_files"]) <= set(snapshot["protected_checkout_files"])
              and snapshot["protected_absent_agents_files"] == intake["protected_absent_agents_files"],
              "Original213 before-snapshot source coverage differs")
    validate_protected213(snapshot["protected_checkout_files"], directory, files, root, t,
                          "Original213 before-snapshot protected")
    baseline_record = t.record(validated["ledger_raw"])
    t.require(receipt["before"] == {
        "status": "ORIGINAL294_PRESERVATION_PASSED_BEFORE",
        "preserved_accepted_products": 266, "preserved_compiled_pending_products": 28,
        "original_pending_module_keys": validated["receipt"]["original_pending_module_keys"],
        "final_new_module_keys": {}, "final_product_records": {},
        "genuine_baseline_ledger": baseline_record, "current_ledger": baseline_record,
        "first_replay_and_full_audit_acceptance": "HOST_CANONICAL_REPORT_AND_FULL_IMPORTED_AUDITS_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }, "Original213 before-preservation result differs")
    return raw, snapshot

def validate_carrier213(directory, root, admission, current_core):
    """Read-only complete213 authentication; admit no extra object or ledger entry."""
    directory, root = Path(directory), Path(root)
    t = admission.load_original194_core(directory / SPEC213["nested194_prefix"])
    admission.require_original194_core(t)
    t.require(directory.is_dir() and not directory.is_symlink(), "Original213 directory is absent")
    directory, root = directory.resolve(strict=True), root.resolve(strict=True)
    t.require(t.git_blob(Path(admission.__file__).read_bytes()) == SPEC213["current_admission_git_blob"],
              "Selected four-compile admission adapter differs")
    admission.require_current194_core(current_core, t)
    binding_raw = t.regular_bytes(directory, "artifact-bindings.json")
    admission.check_original194_pin(t, binding_raw, SPEC213["raw_receipt_pins"]["artifact-bindings.json"],
                                    "Original213 complete raw binding")
    binding = t.parse_json(binding_raw, "Original213 complete case-sensitive binding")
    files, missing = binding["files"], binding["missing"]
    t.require(binding["source_commit"] == SPEC213["source_commit"]
              and str(binding["run_id"]) == str(SPEC213["run_id"])
              and str(binding["run_attempt"]) == "1"
              and binding.get("custody_errors") == []
              and isinstance(files, dict) and len(files) == SPEC213["expected_bound_payloads"] == 18887
              and missing == sorted(set(missing)) == sorted(SPEC213["exact_missing"])
              and len(missing) == 64 and not (set(files) & set(missing))
              and "artifact-bindings.json" not in files
              and binding["preserved_original_view_prefixes"] == SPEC213["view_prefixes"]
              and binding["original194_raw_zip_custody"] == SPEC213["original194_zip_custody"]
              and binding["original194_partial_directory_diagnostics"] == {},
              "Original213 complete inventory, missing64, or nested custody differs")
    for name, identity in sorted(files.items()):
        stream_bound213(directory, name, identity, t)
    disk = set()
    for path in directory.rglob("*"):
        t.require(not path.is_symlink(), "Original213 archive contains a symlink")
        if path.is_file():
            disk.add(path.relative_to(directory).as_posix())
        else:
            t.require(path.is_dir(), "Original213 contains a special member")
    t.require(disk == set(files) | {"artifact-bindings.json"}, "Original213 has an unbound or absent member")
    read = lambda name: read_bound213(directory, files, name, t)
    for name, pin in SPEC213["raw_receipt_pins"].items():
        raw = binding_raw if name == "artifact-bindings.json" else read(name)
        admission.check_original194_pin(t, raw, pin, name)
    for name, pin in SPEC213["fixed_files"].items():
        t.require(t.git_blob(read(name)) == pin, "Original213 fixed source differs: " + name)
    for name in t.CONTROLS:
        t.require(read(name) == t.regular_bytes(root, name), "Original213/current canonical control differs")
    original = load_original213_module(directory, "restore_inputs.py", "restore", t)
    historical_admission = load_original213_module(directory, "admit_compiled194.py", "admission", t)
    historical_admission.require_current194_core(original, t)
    selected_overlay_fields = {"current_core_git_blob", "current_targets_git_blob", "current_source_blobs"}
    t.require(set(admission.SPEC) == set(historical_admission.SPEC)
              and all(admission.SPEC[k] == historical_admission.SPEC[k]
                      for k in set(admission.SPEC) - selected_overlay_fields)
              and original.APPLICATION_BLOBS == SPEC213["source_blobs"]
              and current_core.APPLICATION_BLOBS == SPEC213["selected_current_source_blobs"]
              and admission.SPEC["current_core_git_blob"] == SPEC213["current_core_git_blob"]
              and admission.SPEC["current_targets_git_blob"] == SPEC213["current_targets_git_blob"],
              "Selected current overlay altered historical194 authority")
    original.require_application_target_pins()
    manifest_raw = read(SPEC213["packet"] + "/candidate-inputs.json")
    manifest = t.parse_json(manifest_raw, "Original213 full bound manifest")
    t.require(manifest == original.expected_manifest(
                  SPEC213["original_core_git_blob"], SPEC213["base_commit"]),
              "Original213 full manifest differs")
    nested_directory = directory / SPEC213["nested194_prefix"]
    nested_bundle = admission.read_compiled194_original(nested_directory, root, t)
    validated = admission.validate_compiled194_original(nested_bundle, t)
    prefix = SPEC213["nested194_prefix"]
    t.require({name for name in files if name.startswith(prefix)}
              == {prefix + name for name in validated["payload"]},
              "Original213 does not retain exactly one complete nested194 archive")
    for name, raw in validated["payload"].items():
        t.check_record(raw, files[prefix + name], "Original213/nested194 raw byte correspondence")
    all_targets = {name for m in admission.SPEC["modules"] for name in t.build_paths(m)}
    selected = set(admission.SPEC["selected_product_paths"])
    rejected = set(admission.SPEC["rejected_partial_product_paths"])
    t.require(set(files) & all_targets == selected | rejected
              and len(selected) == 28 and len(rejected) == 2
              and SPEC213["runtime"] + "-acceptance.json" not in files
              and SPEC213["runtime"] + "-full-imported-audits.json" not in files
              and SPEC213["original213_after_path"] not in files,
              "Original213 target product/failure partition differs")
    for name, raw in validated["selected_products"].items():
        t.require(read(name) == raw, "Original213 repeated or changed an original194 product: " + name)
    ledger_raw = read(t.LEDGER)
    t.require(ledger_raw == validated["ledger_raw"] and len(ledger_raw) == 6535
              and t.parse_json(ledger_raw, "Original213 unchanged genuine ledger") == validated["ledger"]
              and all(m not in validated["ledger"] for m in admission.SPEC["modules"]),
              "Original213 changed the genuine ledger or accepted a fresh key")
    intake, intake_raw, omissions = validate_original213_intake(
        directory, files, root, original, admission, validated, manifest, t)
    download_raw, metadata_raw = validate_original213_download(directory, files, admission, t)
    before_raw, snapshot = validate_original213_before(
        directory, files, root, admission, validated, intake, intake_raw, manifest_raw, download_raw, t)
    failure = validate_original213_failure(directory, files, original, manifest, t)
    receipt = {
        "schema": "p196-original213-carried194-validation-v1",
        "status": "EXACT213_CARRIER_AND_ORIGINAL194_FOUR_COMPILES_AUTHENTICATED",
        "original_producer": {name: SPEC213[name] for name in
                             ("source_commit", "source_tree", "base_commit", "run_id",
                              "job_id", "run_attempt", "artifact")},
        "original_binding": t.record(binding_raw),
        "original_raw_receipt_pins": SPEC213["raw_receipt_pins"],
        "original_bound_payloads": len(files), "original_total_files": len(files) + 1,
        "original_missing": list(missing), "original_custody_errors": [],
        "original_fixed_files": SPEC213["fixed_files"],
        "original_source_blobs": SPEC213["source_blobs"],
        "selected_current_source_blobs": SPEC213["selected_current_source_blobs"],
        "original_failure": failure,
        "nested_original194_binding": validated["receipt"]["original_binding"],
        "nested_original194_prefix": prefix, "nested_original194_files": len(validated["payload"]),
        "original194_download_receipt": t.record(download_raw),
        "original194_artifact_metadata": t.record(metadata_raw),
        "original213_accepted_intake": t.record(intake_raw),
        "original213_before294_receipt": t.record(before_raw),
        "original213_before_accepted_fingerprints": snapshot["accepted_product_fingerprints"],
        "original213_before_pending_fingerprints": snapshot["installed_pending_fingerprints"],
        "original_product_records": validated["receipt"]["original_product_records"],
        "original_pending_module_keys": validated["receipt"]["original_pending_module_keys"],
        "selected_modules": list(admission.SPEC["selected_modules"]),
        "rejected_partial_products": {name: t.record(read(name)) for name in sorted(rejected)},
        "original_genuine_ledger": {"path": t.LEDGER, **t.record(ledger_raw), "entries_added": 0},
        "original_instruction_omissions": omissions,
        "original213_after_snapshot_present": False,
        "historical_after294_invented": False,
        "historical_stat_scope": "Both original snapshots retain their real integers; extracted archive stats and future installed stats are distinct epochs.",
        "pending_acceptance": "All13 FIRST official replays and20 source/full imported audits remain mandatory.",
        "compiler_invocations": 0, "kernel_replay_invocations": 0,
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "provider_acquisitions": 0, "raw_archive_writes": 0,
    }
    return {"receipt": receipt, "validated194": validated, "old": t,
            "original213": original, "directory": directory}
