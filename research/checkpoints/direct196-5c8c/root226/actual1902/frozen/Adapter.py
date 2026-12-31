#!/usr/bin/env python3
"""Disabled BActualFourEighteenFiveHighBlock singleton over83 original and2 fixed local pairs."""
import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import subprocess
import sys
import time
import traceback
import types
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
BASIS_ROOT = Path("/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2")
SELECTED = {"1902d4":{"module":"P196.Direct196Overflow.BActualFourEighteenFiveHighBlock","source":"1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb","plan":"d22fc435e9d5a9b8968f9b901a6ae5ed436bde74","context":"/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/1902d4"}}
ORIGINAL_PROVIDER_IMPORTS = {"P196.Direct196Overflow.ZeroGapASecondActual":["P196.Direct196Overflow.ZeroGap196Strong","P196.Direct196Overflow.ZeroGapASecond"],"P196.Direct196Overflow.ZeroGap196Strong":["P196.Direct196Overflow.ZeroGapAImageWidth","P196.Direct196Overflow.ZeroGapBImageWidth"],"P196.Direct196Overflow.ZeroGapAImageWidth":["P196.Direct196Overflow.ZeroGapAWhole"],"P196.Direct196Overflow.ZeroGapAWhole":["P196.Direct196Overflow.ZeroGapAActual","P196.Direct196Overflow.ZeroGapBWhole"],"P196.Direct196Overflow.ZeroGapAActual":["P196.Direct196Overflow.ZeroGapA","P196.Direct196Overflow.ZeroGapBActual"],"P196.Direct196Overflow.ZeroGapA":["P196.Agent117P2641.Agent124FastPred"],"P196.Agent117P2641.Agent124FastPred":["P196.Agent104P620Witness.FastRowsBase"],"P196.Agent104P620Witness.FastRowsBase":["P196.Agent104P620Witness.LongRowsBase","P196.Agent104P620Witness.FastInverse"],"P196.Agent104P620Witness.LongRowsBase":["P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse"],"P196.Agent104P620Witness.PrefixCertificate":["Std"],"P196.Agent104P620Witness.PrefixInverse":["Std"],"P196.Agent104P620Witness.FastInverse":["P196.Agent104P620Witness.PrefixInverse"],"P196.Direct196Overflow.ZeroGapBActual":["P196.Direct196Overflow.ZeroGapB","P196.Agent104P620Witness.ActualPrefix"],"P196.Direct196Overflow.ZeroGapB":["P196.Agent117P2641.Agent124FastPred"],"P196.Agent104P620Witness.ActualPrefix":["P196.Foundations.LychrelDigitSums","P196.Agent104P620Witness.PrefixInverse"],"P196.Foundations.LychrelDigitSums":["Std"],"P196.Direct196Overflow.ZeroGapBWhole":["P196.Direct196Overflow.ZeroGapBActual","P196.Agent104P620Witness.Agent124PrefixK"],"P196.Agent104P620Witness.Agent124PrefixK":["P196.Agent104P620Witness.ActualPrefix","P196.Agent104P620Witness.FastRowsBase","P196.Agent104P620Witness.PalindromeBridge","P196.Agent104P620Witness.ShortBoundary"],"P196.Agent104P620Witness.PalindromeBridge":["P196.Foundations.LychrelDigitSums"],"P196.Agent104P620Witness.ShortBoundary":["P196.Foundations.LychrelDigitSums"],"P196.Direct196Overflow.ZeroGapBImageWidth":["P196.Direct196Overflow.ZeroGap196"],"P196.Direct196Overflow.ZeroGap196":["P196.Direct196Overflow.ZeroGapCoverage","P196.Direct196Overflow.ZeroGapBWhole"],"P196.Direct196Overflow.ZeroGapCoverage":["P196.Direct196Overflow.SeventhBoundary","P196.Direct196Overflow.ZeroGapA","P196.Direct196Overflow.ZeroGapB"],"P196.Direct196Overflow.SeventhBoundary":["P196.Direct196Overflow.SixthBoundary","P196.Direct196Overflow.Prefix101001Seventh","P196.Direct196Overflow.DigitBoundary"],"P196.Direct196Overflow.SixthBoundary":["P196.Direct196Overflow.Boundary","P196.Direct196Overflow.Prefix10101Sixth","P196.Direct196Overflow.Prefix1100Sixth","P196.Direct196Overflow.DigitBoundary"],"P196.Direct196Overflow.Boundary":["P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.Prefix11011","P196.Direct196Overflow.Prefix1011Fifth"],"P196.Direct196Overflow.ForwardPrefix":["P196.Agent124ForwardInvariant.A124W3Final"],"P196.Agent124ForwardInvariant.A124W3Final":["P196.Agent124ForwardInvariant.A124W3Fwd000","P196.Agent124ForwardInvariant.A124W3Fwd001","P196.Agent124ForwardInvariant.A124W3Fwd002","P196.Agent124ForwardInvariant.A124W3Fwd003","P196.Agent124ForwardInvariant.A124W3Branch"],"P196.Agent124ForwardInvariant.A124W3Fwd000":["P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward"],"P196.Agent124ForwardInvariant.A124W3Tree":["P196.Agent124ForwardInvariant.A124W3Data000","P196.Agent124ForwardInvariant.A124W3Data001"],"P196.Agent124ForwardInvariant.A124W3Data000":["P196.Agent117P2641.Agent124CodeCert"],"P196.Agent117P2641.Agent124CodeCert":["P196.Agent117P2641.Agent124FastPred","P196.Agent117P2641.Agent124PrefixR"],"P196.Agent117P2641.Agent124PrefixR":["P196.Agent104P620Witness.Agent124PrefixK"],"P196.Agent124ForwardInvariant.A124W3Data001":["P196.Agent117P2641.Agent124CodeCert"],"P196.Agent124ForwardInvariant.Agent124Forward":["P196.Agent117P2641.Agent124PrefixL","P196.Agent117P2641.Agent124CodeCert"],"P196.Agent117P2641.Agent124PrefixL":["P196.Agent117P2641.Agent124LeadOne"],"P196.Agent117P2641.Agent124LeadOne":["P196.Agent117P2641.Agent124PrefixR"],"P196.Agent124ForwardInvariant.A124W3Fwd001":["P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward"],"P196.Agent124ForwardInvariant.A124W3Fwd002":["P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward"],"P196.Agent124ForwardInvariant.A124W3Fwd003":["P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward"],"P196.Agent124ForwardInvariant.A124W3Branch":["P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward"],"P196.Direct196Overflow.Prefix11011":["P196.Agent117P2641.Agent124PrefixR"],"P196.Direct196Overflow.Prefix1011Fifth":["P196.Agent117P2641.Agent124PrefixR"],"P196.Direct196Overflow.Prefix10101Sixth":["P196.Direct196Overflow.Prefix10101SixthRows0","P196.Direct196Overflow.Prefix10101SixthRows1","P196.Direct196Overflow.Prefix10101SixthRows2","P196.Direct196Overflow.Prefix10101SixthRows3","P196.Direct196Overflow.Prefix10101SixthShort"],"P196.Direct196Overflow.Prefix10101SixthRows0":["P196.Direct196Overflow.Prefix10101SixthData"],"P196.Direct196Overflow.Prefix10101SixthData":["P196.Agent117P2641.Agent124CodeCert"],"P196.Direct196Overflow.Prefix10101SixthRows1":["P196.Direct196Overflow.Prefix10101SixthData"],"P196.Direct196Overflow.Prefix10101SixthRows2":["P196.Direct196Overflow.Prefix10101SixthData"],"P196.Direct196Overflow.Prefix10101SixthRows3":["P196.Direct196Overflow.Prefix10101SixthData"],"P196.Direct196Overflow.Prefix10101SixthShort":["P196.Direct196Overflow.Prefix10101SixthData"],"P196.Direct196Overflow.Prefix1100Sixth":["P196.Agent117P2641.Agent124PrefixR"],"P196.Direct196Overflow.DigitBoundary":["P196.Direct196Overflow.Boundary","P196.Agent117P2641.Agent124PrefixL"],"P196.Direct196Overflow.Prefix101001Seventh":["P196.Direct196Overflow.Prefix101001SeventhRows0","P196.Direct196Overflow.Prefix101001SeventhRows1","P196.Direct196Overflow.Prefix101001SeventhRows2","P196.Direct196Overflow.Prefix101001SeventhRows3","P196.Direct196Overflow.Prefix101001SeventhRows4","P196.Direct196Overflow.Prefix101001SeventhRows5","P196.Direct196Overflow.Prefix101001SeventhRows6","P196.Direct196Overflow.Prefix101001SeventhRows7","P196.Direct196Overflow.Prefix101001SeventhRows8","P196.Direct196Overflow.Prefix101001SeventhRows9","P196.Direct196Overflow.Prefix101001SeventhRows10","P196.Direct196Overflow.Prefix101001SeventhRows11","P196.Direct196Overflow.Prefix101001SeventhRows12","P196.Direct196Overflow.Prefix101001SeventhRows13","P196.Direct196Overflow.Prefix101001SeventhRows14","P196.Direct196Overflow.Prefix101001SeventhRows15","P196.Direct196Overflow.Prefix101001SeventhShort"],"P196.Direct196Overflow.Prefix101001SeventhRows0":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhData":["P196.Agent117P2641.Agent124CodeCert"],"P196.Direct196Overflow.Prefix101001SeventhRows1":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows2":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows3":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows4":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows5":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows6":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows7":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows8":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows9":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows10":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows11":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows12":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows13":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows14":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhRows15":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhShort":["P196.Direct196Overflow.Prefix101001SeventhShortSlices0","P196.Direct196Overflow.Prefix101001SeventhShortSlices1","P196.Direct196Overflow.Prefix101001SeventhShortSlices2","P196.Direct196Overflow.Prefix101001SeventhShortSlices3","P196.Direct196Overflow.Prefix101001SeventhShortSlices4","P196.Direct196Overflow.Prefix101001SeventhShortSlices5","P196.Direct196Overflow.Prefix101001SeventhShortSlices6","P196.Direct196Overflow.Prefix101001SeventhShortSlices7","P196.Direct196Overflow.Prefix101001SeventhShortSlices8","P196.Direct196Overflow.Prefix101001SeventhShortSlices9"],"P196.Direct196Overflow.Prefix101001SeventhShortSlices0":["P196.Direct196Overflow.Prefix101001SeventhShortBase"],"P196.Direct196Overflow.Prefix101001SeventhShortBase":["P196.Direct196Overflow.Prefix101001SeventhData"],"P196.Direct196Overflow.Prefix101001SeventhShortSlices1":["P196.Direct196Overflow.Prefix101001SeventhShortBase"],"P196.Direct196Overflow.Prefix101001SeventhShortSlices2":["P196.Direct196Overflow.Prefix101001SeventhShortBase"],"P196.Direct196Overflow.Prefix101001SeventhShortSlices3":["P196.Direct196Overflow.Prefix101001SeventhShortBase"],"P196.Direct196Overflow.Prefix101001SeventhShortSlices4":["P196.Direct196Overflow.Prefix101001SeventhShortBase"],"P196.Direct196Overflow.Prefix101001SeventhShortSlices5":["P196.Direct196Overflow.Prefix101001SeventhShortBase"],"P196.Direct196Overflow.Prefix101001SeventhShortSlices6":["P196.Direct196Overflow.Prefix101001SeventhShortBase"],"P196.Direct196Overflow.Prefix101001SeventhShortSlices7":["P196.Direct196Overflow.Prefix101001SeventhShortBase"],"P196.Direct196Overflow.Prefix101001SeventhShortSlices8":["P196.Direct196Overflow.Prefix101001SeventhShortBase"],"P196.Direct196Overflow.Prefix101001SeventhShortSlices9":["P196.Direct196Overflow.Prefix101001SeventhShortBase"],"P196.Direct196Overflow.ZeroGapASecond":["P196.Direct196Overflow.ZeroGapA"]}
ORIGINAL_PROVIDER_MODULES = tuple(ORIGINAL_PROVIDER_IMPORTS)
LOCAL_PROVIDER_MODULES = ["P196.Direct196Overflow.BSavedSevenPathEighthObstructions","P196.Direct196Overflow.BHighCarryShortBlock"]
PROVIDER_IMPORTS = {**ORIGINAL_PROVIDER_IMPORTS,**{"P196.Direct196Overflow.BSavedSevenPathEighthObstructions":["P196.Agent104P620Witness.ActualPrefix"],"P196.Direct196Overflow.BHighCarryShortBlock":["Lean","P196.Direct196Overflow.BSavedSevenPathEighthObstructions"]}}
PROVIDER_MODULES = tuple(PROVIDER_IMPORTS)
LOCAL_VERIFIED_SPECS = json.loads("{\"P196.Direct196Overflow.BSavedSevenPathEighthObstructions\":{\"schema\":\"p196.local-four-gate-copied-provider.v1\",\"module\":\"P196.Direct196Overflow.BSavedSevenPathEighthObstructions\",\"status\":\"LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY\",\"source\":{\"bytes\":14776,\"sha256\":\"adf3174b6e7b4a6fae5aec9084a5914d934d495b2654df44ffb27dfd92d29298\",\"git_blob\":\"6f47e9ca23a8d82a120f1a34b7ededd04edccbae\"},\"object\":{\"bytes\":1070064,\"sha256\":\"70fc7ede4c66b314373eda1fc05dac74b7f5f4d8ede7b653e5b51350fab25de3\",\"git_blob\":\"d2b905c3d4b2f981a4d7045e2998d37e15f4390d\"},\"original_run\":{\"run_id\":52987152792,\"job_id\":164060378324,\"head\":\"bfc53e0aa2189b40d08760d87c9e4474738e9ee2\"},\"original_artifact\":{\"run\":52987152792,\"job\":164060378324,\"head\":\"bfc53e0aa2189b40d08760d87c9e4474738e9ee2\",\"run_attempt\":1,\"conclusion\":\"success\",\"artifact\":18337884844,\"archive_bytes\":3438283,\"archive_sha256\":\"1be42c02a0d4d8b915a316bb531f46fe8344446719b835e5109005f6c014dc2c\",\"expected_file_count\":null},\"query_events\":[4,0,8,4],\"public_queries\":[\"Direct196Overflow.BSavedSevenPathEighthObstructions.saved_bridge_three_edges_impossible\",\"Direct196Overflow.BSavedSevenPathEighthObstructions.saved_cycle_four_edges_impossible\",\"Direct196Overflow.BSavedSevenPathEighthObstructions.SevenRow\",\"Direct196Overflow.BSavedSevenPathEighthObstructions.PhysicalStep\"],\"files\":{\"source\":{\"path\":\"inputs/local_verified/6f47/SOURCE.lean.txt\",\"pin\":{\"bytes\":14776,\"sha256\":\"adf3174b6e7b4a6fae5aec9084a5914d934d495b2654df44ffb27dfd92d29298\",\"git_blob\":\"6f47e9ca23a8d82a120f1a34b7ededd04edccbae\"}},\"audit\":{\"path\":\"inputs/local_verified/6f47/FULL.lean.txt\",\"pin\":{\"bytes\":2131,\"sha256\":\"9cec552cad27e55a0aade21d746584e81aeb23df366568b5856e04ab46f195e6\",\"git_blob\":\"44460a9695bede031184278a436686e8c6235e7c\"}},\"imported_axiom\":{\"path\":\"inputs/local_verified/6f47/IMPORTED.lean.txt\",\"pin\":{\"bytes\":748,\"sha256\":\"5c0f12bb66f6612905527e848232986f70c3719ab419bb9f1de35a71f36d7a5f\",\"git_blob\":\"fc00b02d3a62f23d8a0d71743c88f7253e261870\"}},\"plan\":{\"path\":\"inputs/local_verified/6f47/PLAN.json\",\"pin\":{\"bytes\":9571,\"sha256\":\"419343a7f783d045acd77c4d7dbe1716ea0655cfca1fca689cb81cc0cb90d619\",\"git_blob\":\"75257635659f90af1a77053df638f9bf6df64152\"}},\"target\":{\"path\":\"inputs/local_verified/6f47/TARGET.json\",\"pin\":{\"bytes\":6152,\"sha256\":\"ad1b34fc6b823e19433ee168e6861709304516c4bafbbab7c1f894db6f772905\",\"git_blob\":\"9631122928e08b4d8a6cbb750f77d39bbd8ef97b\"}},\"config\":{\"path\":\"inputs/local_verified/6f47/CONFIG.json\",\"pin\":{\"bytes\":8737,\"sha256\":\"b33766f2522bae5d65a5a5cf95fff4d9a2c1e0b610288d9d292b658e9f531855\",\"git_blob\":\"dfb841d60cd2483635804c384f53ba068b7d65a3\"}},\"adapter\":{\"path\":\"inputs/local_verified/6f47/ADAPTER.py\",\"pin\":{\"bytes\":49539,\"sha256\":\"c75a245924301df613fcbd1c97e37d8d24d0fc397a5dcf6cf1b2c402de9dfbd1\",\"git_blob\":\"9009afe9f9e6f82a5272252678b6bfb244b78816\"}},\"guard\":{\"path\":\"inputs/local_verified/6f47/GUARD.json\",\"pin\":{\"bytes\":87109,\"sha256\":\"243d59de5fddd60d611bfe32226f83c0681dc9a081aa79b2cebf693da3904d70\",\"git_blob\":\"ee3c231b800fdd46d18040c100eeef9d34838e58\"}},\"report\":{\"path\":\"inputs/local_verified/6f47/LEAN_VERIFICATION.json\",\"pin\":{\"bytes\":115405,\"sha256\":\"55c1e944b282cea50719d323b912771034fd8f508ad06306724b9beaa7b0e20a\",\"git_blob\":\"81ec6e4eacf2d9f0e3e3cdb45cb1253b0a18dd5e\"}},\"completion\":{\"path\":\"inputs/local_verified/6f47/COMPLETION.json\",\"pin\":{\"bytes\":661,\"sha256\":\"5146c363c7c06093aefde4e6e1d11c60d47168339c0694d8a04e08ef6133e15b\",\"git_blob\":\"d74d2b140f098a7674b0cd396a752875aea50ad3\"}},\"source_consumption\":{\"path\":\"inputs/local_verified/6f47/SOURCE_CONSUMPTION.json\",\"pin\":{\"bytes\":1913,\"sha256\":\"6fac538d19446aa65189e6613cc7884fbe2c3daf0ffdd85ef6ba7fcbd5306764\",\"git_blob\":\"c3ff0ce63c4401481e4a95d3f0562716ba94ebf1\"}},\"ready\":{\"path\":\"inputs/local_verified/6f47/READY.json\",\"pin\":{\"bytes\":581339,\"git_blob\":\"0307f5bc0ce5c297b3e816734b4e46ff1e39fa0d\",\"sha256\":\"74f713a3a808433f15f7cf71ff6959310f4f8bf57226d91b5273800f5ec9bccd\"}},\"accepted_object\":{\"path\":\"inputs/local_verified/6f47/BSavedSevenPathEighthObstructions.olean\",\"pin\":{\"bytes\":1070064,\"sha256\":\"70fc7ede4c66b314373eda1fc05dac74b7f5f4d8ede7b653e5b51350fab25de3\",\"git_blob\":\"d2b905c3d4b2f981a4d7045e2998d37e15f4390d\"}},\"stage_compile\":{\"path\":\"inputs/local_verified/6f47/stage_compile.log\",\"pin\":{\"bytes\":471,\"sha256\":\"6d123a35b04b1829f3c23cb35d46df906d61140227d22bcbf20a463ac3b3ae00\",\"git_blob\":\"8b876b0e189898c53ba7012d2e27059af904808f\"}},\"stage_default_replay\":{\"path\":\"inputs/local_verified/6f47/stage_default_replay.log\",\"pin\":{\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\"}},\"stage_imported_axiom_audit\":{\"path\":\"inputs/local_verified/6f47/stage_imported_axiom_audit.log\",\"pin\":{\"bytes\":2536,\"sha256\":\"51a5f7f488ccf3f48c5d2347139cca212f69474aec6cc966975c47f9cb155968\",\"git_blob\":\"34fdec98d1b07f147a763d60df9546c7de5aff35\"}},\"stage_full_literal_audit\":{\"path\":\"inputs/local_verified/6f47/stage_full_literal_audit.log\",\"pin\":{\"bytes\":471,\"sha256\":\"6d123a35b04b1829f3c23cb35d46df906d61140227d22bcbf20a463ac3b3ae00\",\"git_blob\":\"8b876b0e189898c53ba7012d2e27059af904808f\"}},\"publication_manifest\":{\"path\":\"inputs/local_verified/6f47/PUBLICATION_MANIFEST.json\",\"pin\":{\"bytes\":169207,\"sha256\":\"0336b468e99cd9821dd28a3f5638a30bb6fe47a572d7fbd4cad53faa02bd7639\",\"git_blob\":\"62dd37126677c80a0f0b0c11138c2723eed73ff0\"}}},\"provider_execution_permitted\":false,\"canonical_registry_promotion\":false,\"custody\":\"Original copy-only publisher run52992417512/job164078092328 published all fourteen fixed roles and whole raw identities. This author read the complete report and publication manifest; raw object bytes are acquired and verified only by the new selected copy-only preparation, never regenerated.\",\"publication_run\":{\"run_id\":52992417512,\"job_id\":164078092328}},\"P196.Direct196Overflow.BHighCarryShortBlock\":{\"schema\":\"p196.local-four-gate-copied-provider.v1\",\"module\":\"P196.Direct196Overflow.BHighCarryShortBlock\",\"status\":\"LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY\",\"source\":{\"bytes\":7648,\"sha256\":\"b14912c6044c8c46983431c689da75b9bad34c10a5190ff32fa32c235cd2ef78\",\"git_blob\":\"45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e\"},\"object\":{\"bytes\":711704,\"sha256\":\"b6d9a704a0d22abc2be98b1962987978c9807d5646310d0aef9fe18575d583f5\",\"git_blob\":\"09f1976fafd1f3c7ad1b03e920964363f3693efc\"},\"original_run\":{\"run_id\":52998579259,\"job_id\":164098760170,\"head\":\"718a380d5eda663008b7d4b13bd90950d66a5103\"},\"original_artifact\":{\"run\":52998579259,\"job\":164098760170,\"head\":\"718a380d5eda663008b7d4b13bd90950d66a5103\",\"run_attempt\":1,\"conclusion\":\"success\",\"artifact\":18344195736,\"archive_bytes\":5332142,\"archive_sha256\":\"6068a4e24760e724de883e4a1397977ffd4669ee392e84d2313a93c23546a5ac\",\"expected_file_count\":null},\"query_events\":[1,0,2,1],\"public_queries\":[\"Direct196Overflow.BHighCarryShortBlock.high_carry_three_edges_impossible\"],\"files\":{\"source\":{\"path\":\"inputs/local_verified/45bbb6/SOURCE.lean.txt\",\"pin\":{\"bytes\":7648,\"sha256\":\"b14912c6044c8c46983431c689da75b9bad34c10a5190ff32fa32c235cd2ef78\",\"git_blob\":\"45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e\"}},\"audit\":{\"path\":\"inputs/local_verified/45bbb6/FULL.lean.txt\",\"pin\":{\"bytes\":771,\"sha256\":\"67db445345ee107087244b514f2e0374777a9dd0f798ec9fd2efadae1641f4e6\",\"git_blob\":\"a6b448977e795c70d5451951aa5a83ef261bc2ff\"}},\"imported_axiom\":{\"path\":\"inputs/local_verified/45bbb6/IMPORTED.lean.txt\",\"pin\":{\"bytes\":218,\"sha256\":\"f446b15f04027ae8f88e3f4f11b01e0358250000823b98181c8695a013d0ff0b\",\"git_blob\":\"248108ce1d6a2e7058e02630dea193341ad0c475\"}},\"plan\":{\"path\":\"inputs/local_verified/45bbb6/PLAN.json\",\"pin\":{\"bytes\":23261,\"sha256\":\"a519d764d80b1e83cd0cf37268025dcf3942313a5b491d79d47805026a7a346f\",\"git_blob\":\"be9721c392b7c2d93644c5f4885b4d36d86fc38e\"}},\"target\":{\"path\":\"inputs/local_verified/45bbb6/TARGET.json\",\"pin\":{\"bytes\":3841,\"sha256\":\"07b11c9e2115da6a98eb747945e6c43d6623a3d2d736aac1244218b161ad04d0\",\"git_blob\":\"bc99c2b27d033f9b461b5c4e2724c999a7a5d50b\"}},\"config\":{\"path\":\"inputs/local_verified/45bbb6/CONFIG.json\",\"pin\":{\"bytes\":21956,\"git_blob\":\"9e50aaf34f0baa5b9367483058cbc2682097ca3c\",\"sha256\":\"c918761ecac428930e633806e5ceb5936392d16d7741d92f2b0cc2b534a6a69e\"}},\"adapter\":{\"path\":\"inputs/local_verified/45bbb6/ADAPTER.py\",\"pin\":{\"bytes\":71849,\"git_blob\":\"162cda58ae2bcc1db294a2d38b9485dfe840827b\",\"sha256\":\"d3f5c99004c92834a287a10b1886656efd16b5b40b26f36bc3c5ea463ff874a6\"}},\"guard\":{\"path\":\"inputs/local_verified/45bbb6/GUARD.json\",\"pin\":{\"bytes\":90957,\"git_blob\":\"cf61d88348e22ff6be351fadcf377d2034726379\",\"sha256\":\"0e1fd5dbaf7a178a3e5c568b9e332a9355780ab64295cb2228c7eac856e3f4ae\"}},\"report\":{\"path\":\"inputs/local_verified/45bbb6/LEAN_VERIFICATION.json\",\"pin\":{\"bytes\":130065,\"git_blob\":\"98d6ddfcaf4f4d6a0188a7cb7220e79746a17dc2\",\"sha256\":\"a9887c17b4d929b129a5ea951bc38c694e59dc23b12e131d3a1490066b77b35a\"}},\"completion\":{\"path\":\"inputs/local_verified/45bbb6/COMPLETION.json\",\"pin\":{\"bytes\":648,\"sha256\":\"de35776b7fea742c467211c9f3807ab0ae8457574d3c7b75f4765d93e7dc6ae5\",\"git_blob\":\"4857593f389827b4b83e52fea2c9395a6efe3884\"}},\"source_consumption\":{\"path\":\"inputs/local_verified/45bbb6/SOURCE_CONSUMPTION.json\",\"pin\":{\"bytes\":1900,\"sha256\":\"8fdc6f80cb4dddd435b52189b23228843f11f275cc7db48b950db15a70454b37\",\"git_blob\":\"27cf68ee11aaef9597a6758d35fcb62d65f41856\"}},\"ready\":{\"path\":\"inputs/local_verified/45bbb6/READY.json\",\"pin\":{\"bytes\":590169,\"git_blob\":\"ca269ec1caf7f00a947c428880a67168d1d7ea26\",\"sha256\":\"e21a829d08240b3c7603c279d81815f763522edb338bda3dfd0081c4794b884d\"}},\"accepted_object\":{\"path\":\"inputs/local_verified/45bbb6/BHighCarryShortBlock.olean\",\"pin\":{\"bytes\":711704,\"sha256\":\"b6d9a704a0d22abc2be98b1962987978c9807d5646310d0aef9fe18575d583f5\",\"git_blob\":\"09f1976fafd1f3c7ad1b03e920964363f3693efc\"}},\"stage_compile\":{\"path\":\"inputs/local_verified/45bbb6/stage_compile.log\",\"pin\":{\"bytes\":116,\"sha256\":\"7fbd38cb263cde9e955f83af47496d2eaaea6f6dc004e203b69c3b630875b1fe\",\"git_blob\":\"5aa0cb098878a802376f7a3a9fc3fcc4ab0866c6\"}},\"stage_default_replay\":{\"path\":\"inputs/local_verified/45bbb6/stage_default_replay.log\",\"pin\":{\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\"}},\"stage_imported_axiom_audit\":{\"path\":\"inputs/local_verified/45bbb6/stage_imported_axiom_audit.log\",\"pin\":{\"bytes\":958,\"sha256\":\"6f505c526d26e37cdaa2597a26de8c332ae41d63ed2aa289042fd17f824bccb6\",\"git_blob\":\"754f5a1c31b3a504da11baa3074c32a963848562\"}},\"stage_full_literal_audit\":{\"path\":\"inputs/local_verified/45bbb6/stage_full_literal_audit.log\",\"pin\":{\"bytes\":116,\"sha256\":\"7fbd38cb263cde9e955f83af47496d2eaaea6f6dc004e203b69c3b630875b1fe\",\"git_blob\":\"5aa0cb098878a802376f7a3a9fc3fcc4ab0866c6\"}},\"publication_manifest\":{\"path\":\"inputs/local_verified/45bbb6/PUBLICATION_MANIFEST.json\",\"pin\":{\"bytes\":217079,\"sha256\":\"6c7f06a6f907e5421676466f15db9773d6d2143e53a8a815b58464d492f5f052\",\"git_blob\":\"eb379770e5cc412b3fa8e30e6371d60ee5640d42\"}}},\"provider_execution_permitted\":false,\"canonical_registry_promotion\":false,\"custody\":\"Original copy-only publisher completed with whole remote byte readbacks. Full report, READY and manifest were read as immutable Git text. Author did not fetch the binary object; the selected own-runner copy must verify its exact bytes/SHA256/Git identity.\",\"publication_run\":{\"run_id\":53002159702,\"job_id\":164110790897,\"head_sha\":\"371a8e32fe22ce95cfad0b983efede7027927a2f\"}}}")
LOCAL_PROVIDER_RULES = json.loads("{\"P196.Direct196Overflow.BSavedSevenPathEighthObstructions\":{\"dependency_modules\":[\"P196.Agent104P620Witness.ActualPrefix\",\"P196.Foundations.LychrelDigitSums\",\"P196.Agent104P620Witness.PrefixInverse\"],\"ready_key\":\"three_provider_ready\",\"report_context_key\":\"three_provider_context\",\"ready_schema\":\"p196.root972.three-provider-preparation.v1\",\"ready_status\":\"PASS_COPY_ONLY_THREE_PROVIDER_PREPARATION_UNENTERED\",\"provider_count\":3,\"context_files\":9,\"query_counts\":[4,8,4],\"literal_declarations\":4},\"P196.Direct196Overflow.BHighCarryShortBlock\":{\"dependency_modules\":[\"P196.Agent104P620Witness.ActualPrefix\",\"P196.Foundations.LychrelDigitSums\",\"P196.Agent104P620Witness.PrefixInverse\",\"P196.Direct196Overflow.BSavedSevenPathEighthObstructions\"],\"ready_key\":\"copied_provider_ready\",\"report_context_key\":\"copied_provider_context\",\"ready_schema\":\"p196.root972.copied-provider-preparation.v1\",\"ready_status\":\"PASS_COPY_ONLY_COPIED_PROVIDER_PREPARATION_UNENTERED\",\"provider_count\":4,\"context_files\":11,\"query_counts\":[1,2,1],\"literal_declarations\":1}}")
STAGES = ["compile","default_replay","imported_axiom_audit","full_literal_audit"]
CONSUMPTION = Path("/workspace/scratch/5c8c105226cc/local_first_entry_consumption")
CURRENT = {"consumed":"55042b614aa8fa91eb1ebc89669c9fefc7cfdc19"}
BASIS_READY = {"bytes":703246,"sha256":"e45dffa0eefd3334af9c0e9622fb968dfb1ec7d6e36929d17a6b7607581dfc7c","git_blob":"ef8a38a5923cbdf99f0c6e28132d925fdfc2c760"}
ORIGINAL_RUNNER = {"bytes":105930,"sha256":"cf24dd0889a37525c73a1be5b8bb2daa48a96549eeadbc571b4cccd49c27a190","git_blob":"a0c243df19181b5181d8979930b752c1b494b375"}
PRECEDING_CONSUMPTION_PIN = {"bytes":1851,"sha256":"7618eb2c2f114bfc23d9dafd1dbe7b0e1deea54579cf969a8a5a04d6e2fd81e8","git_blob":"fc5fde69f58af06009d2f50bc2abb95c32cdd3ff"}
PRECEDING_COMPLETION_PIN = {"bytes":666,"sha256":"c42ac6203a0f0a7c442db5e46106869945185edf84a29f76e26dafa509f7cfad","git_blob":"a62cb04d6d58f03c110671ac625b60f1da06e8cd"}
PRECEDING6E41_SOURCE = "6e41de9087d5230af6a14d3e708322ef6a578664"
PRECEDING6E41_MODULE = "P196.Direct196Overflow.BSavedSevenPathEighthObstructions"
FAILED6E_CONSUMPTION_PIN = {"bytes":1914,"sha256":"177c18e4fac500f3d4bb8b863d18c1ef4776caa37b5097876573613dd58d4e7d","git_blob":"c79056ec9e7c98592ac908d3dcb88ea54fc73345"}
FAILED6E_COMPLETION_PIN = {"bytes":744,"sha256":"e4a008e956b8fcf55af6563cb1096c171103b9e31bc04b1a01e135b0081e3740","git_blob":"83e064846ca8756edf4f6aa0c9ba577f301ebb15"}
PRECEDING6F47_SOURCE = "6f47e9ca23a8d82a120f1a34b7ededd04edccbae"
PRECEDING6F47_MODULE = "P196.Direct196Overflow.BSavedSevenPathEighthObstructions"
ENTRY_READY_PIN = None
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":600,"wall_seconds":600,"stack_bytes":67108864,
          "output_file_bytes":67108864,"tooling_file_bytes":536870912,"cpu_count":1}


class LocalError(RuntimeError):
    pass
def need(ok,message):
    if not ok: raise LocalError(message)
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def exact(path,expected=None):
    path=Path(path); before=path.lstat()
    need(stat.S_ISREG(before.st_mode) and not path.is_symlink(),"Missing regular input: "+str(path))
    h=hashlib.sha256(); g=hashlib.sha1(b"blob "+str(before.st_size).encode()+b"\0"); n=0
    with path.open("rb") as stream:
        for b in iter(lambda:stream.read(1048576),b""): n+=len(b);h.update(b);g.update(b)
    after=path.lstat()
    need((before.st_size,before.st_mtime_ns,before.st_ino)==(after.st_size,after.st_mtime_ns,after.st_ino),
         "Input changed during read")
    got={"bytes":n,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
    if expected is not None:
        need(got=={k:expected[k] for k in got},"Exact input differs: "+str(path))
        if "permissions" in expected:
            need(stat.S_IMODE(after.st_mode)==expected["permissions"],"Input mode differs")
    return {**got,"permissions":stat.S_IMODE(after.st_mode)}
def safe(root,relative):
    p=PurePosixPath(relative)
    need(not p.is_absolute() and p.parts and all(x not in ("",".","..") for x in p.parts),"Unsafe path")
    q=Path(root)
    for part in p.parts:
        q=q/part;need(not q.is_symlink(),"Symlink path")
    return q
def unique(raw):
    def hook(items):
        out={}
        for k,v in items:
            need(k not in out,"Duplicate JSON key");out[k]=v
        return out
    return json.loads(raw,object_pairs_hook=hook)
def read(path): return unique(Path(path).read_bytes())
def encoded(value): return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()
def new(path,raw,mode=0o644):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as stream: stream.write(raw);stream.flush();os.fsync(stream.fileno())
    path.chmod(mode)
def selection(name):
    need(name in SELECTED,"Unselected target");return SELECTED[name]
def unconsumed(target,ids,registry):
    need(target["source"] not in ids,"Selected source is consumed")
    for r in registry:
        need(r.get("module")!=target["module"] and r.get("source",{}).get("git_blob")!=target["source"],
             "Selected module/source is accepted")
def consume_once(directory,target,record):
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
    need(directory.resolve()==directory.absolute(),"Symlink consumption directory")
    destination=directory/(target["source"]+".json");raw=encoded(record)
    new(destination,raw,0o444)
    fd=os.open(directory,os.O_RDONLY|os.O_DIRECTORY)
    try: os.fsync(fd)
    finally: os.close(fd)
    return destination,pin(raw)

def configuration(name,expected_sha):
    T=selection(name);path=ROOT/"CONFIG.local.json";raw=path.read_bytes()
    need(hashlib.sha256(raw).hexdigest()==expected_sha,"Unreviewed copied-provider configuration")
    C=unique(raw)
    need(C["schema"]=="p196.root972.copied-provider-singleton.v1" and C["target"]==name and
         C["owner"]=="Root972" and C["status"]=="ROOT_FROZEN_COPIED_PROVIDER_SINGLETON" and
         C["execution_authorized"] is True and C["context"]==T["context"] and
         C["control_root"]==str(ROOT),"Wrong exact copied-provider context")
    need(ROOT==Path("/workspace/scratch/5c8c105226cc/actual_high_block_firstentry_"+name+"_v1") and
         C["consumption_root"]==str(CONSUMPTION),"Wrong copied-provider control or consumption root")
    need(C["limits"]==LIMITS and C["runner_budget_seconds"]==750 and
         C["finalization_reserve_seconds"]==30 and C["automatic_target_iteration"] is False,
         "Changed copied-provider resource/selection policy")
    exact(__file__,C["adapter_pin"])
    need(C["basis_ready"]["path"]==str(BASIS_ROOT/"contexts/646137/READY.json") and
         C["basis_ready"]["pin"]==BASIS_READY,"Wrong original prepared basis")
    exact(C["basis_ready"]["path"],BASIS_READY)
    need(C["original_runner"]["path"]==str(BASIS_ROOT/"original/a0/HOSTED_RUNNER.py") and
         C["original_runner"]["pin"]==ORIGINAL_RUNNER,"Wrong original execution support")
    need(C["toolchain"]=="/workspace/scratch/5c8c105226cc/fresh_restore/runtime/lean-4.19.0-linux" and
         C["checker_root"]=="/workspace/scratch/5c8c105226cc/fresh_restore/runtime/checker_git",
         "Runtime locations changed")
    repair_files(C)
    return C,pin(raw)

def repair_files(C):
    need(set(C["inputs"])=={"source","imported_axiom","audit","plan","target","source_peer"},
         "Incomplete exact copied-provider inputs")
    for d in C["inputs"].values():exact(safe(ROOT,d["path"]),d["pin"])
    exact(C["original_runner"]["path"],ORIGINAL_RUNNER)
    d=C["provider_finalizer"]
    need(d["path"]=="controls/finalize_eighty_five.py" and
         d["pin"]["git_blob"]=="b6011ce2048f98c4d4bdcd194988305d150697f7",
         "Unreviewed count-eighty-five finalizer")
    exact(safe(ROOT,d["path"]),d["pin"])
    exact(safe(ROOT,C["fresh_authority"]["path"]),C["fresh_authority"]["pin"])
    for record in C["source_history"].values():exact(safe(ROOT,record["path"]),record["pin"])
    need(set(C["local_verified_providers"])==set(LOCAL_PROVIDER_MODULES),"Wrong two-provider selection")
    for module in LOCAL_PROVIDER_MODULES:
        D=C["local_verified_providers"][module]
        need(D==LOCAL_VERIFIED_SPECS[module] and D["status"]=="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY",
             "An exact local provider remains pending; no context preparation or entry")
        for record in D["files"].values():exact(safe(ROOT,record["path"]),record["pin"])

def copied_provider_inputs(C,name):
    T=selection(name);ds=C["inputs"]
    P=read(safe(ROOT,ds["plan"]["path"]));spec=read(safe(ROOT,ds["target"]["path"]))
    peer=read(safe(ROOT,ds["source_peer"]["path"]))
    need(ds["plan"]["pin"]["git_blob"]==T["plan"] and P["provider_count"]==85 and
         P["pending_provider_count"]==0 and P["target_count"]==1 and
         P["node_count"]==86 and P["project_import_edges"]==149 and
         set(P["providers"])==set(PROVIDER_MODULES),
         "Wrong minimal copied-provider closure")
    p=P["targets"][0]
    need(p["module"]==T["module"] and p["source"]["git_blob"]==T["source"] and
         p["source"]==ds["source"]["pin"] and p["audit"]==ds["audit"]["pin"] and
         p["imported_audit"]==ds["imported_axiom"]["pin"] and
         spec["module"]==T["module"] and spec["source_git_sha1"]==T["source"] and
         spec["source_plan_git_sha1"]==T["plan"],"Scalar source tuple changed")
    need(peer["source"]==p["source"] and peer["plan"]==ds["plan"]["pin"] and
         peer["review"]=="INDEPENDENT_SOURCE_API_REVIEW_CLOSED" and peer["failures"]==0 and
         spec["source_review_packet"]==ds["source_peer"]["pin"]["git_blob"],
         "Wrong existing distinct source peer")
    history=C["source_history"]
    need(set(history)=={"plan","peer","peer_report"},"Incomplete unchanged source-peer history")
    for record in history.values():exact(safe(ROOT,record["path"]),record["pin"])
    original=read(safe(ROOT,history["plan"]["path"]))
    original_peer=read(safe(ROOT,history["peer"]["path"]))
    need(history["plan"]["pin"]["git_blob"]=="6c5087c7cb6b0a7456f57e6fe0b27eb94ed943a9" and
         history["peer"]["pin"]["git_blob"]=="a45261ca35e24242dc582e8017dfed5e2853d7e2" and
         peer["original_packet"]==history["peer"]["pin"] and
         peer["historical_plan"]==history["plan"]["pin"] and
         original_peer["selected"]["source"]==ds["source"]["pin"] and
         original_peer["selected"]["full"]==ds["audit"]["pin"] and
         original_peer["selected"]["imported"]==ds["imported_axiom"]["pin"] and
         original_peer["selected"]["plan"]==history["plan"]["pin"] and
         original_peer["report"]==history["peer_report"]["pin"] and
         original_peer["review"]=="INDEPENDENT_SOURCE_API_REVIEW_CLOSED" and original_peer["failures"]==0 and
         original["targets"]==P["targets"] and original["graph"]==P["graph"] and
         original["topological_order"]==P["topological_order"] and
         set(original["providers"])==set(ORIGINAL_PROVIDER_MODULES),
         "Unchanged mathematical source-peer tuple differs")
    need(all(original["providers"][m]==P["providers"][m] for m in ORIGINAL_PROVIDER_MODULES),
         "An inherited original provider row changed")
    need(set(original["pending_providers"])==set(LOCAL_PROVIDER_MODULES),"Wrong historical pending scope")
    for module in LOCAL_PROVIDER_MODULES:
        pending=original["pending_providers"][module];selected=P["providers"][module]
        need(all(selected[k]==v for k,v in pending.items() if k not in ("status","object")),
             "Local provider source/API differs from original pending row")
    need(spec["required_leaf_stage_order"]==STAGES and spec["required_leaf_stage_count"]==4 and
         spec["enabled"] is False and spec["public_theorem_declarations"]==2 and
         spec["predicate_declarations"]==0 and spec["literal_declarations"]==2,
         "Changed public copied-provider surface")
    namespace=p["query_names"][0].rsplit(".",1)[0]
    source_raw={}
    for kind in ("source","imported_axiom","audit"):
        raw=safe(ROOT,ds[kind]["path"]).read_bytes();text=raw.decode("utf-8")
        source_raw[kind]=raw
        need(pin(raw)==ds[kind]["pin"] and
             spec[kind+"_git_sha1"]==ds[kind]["pin"]["git_blob"] and
             spec[kind+"_pin"]==[len(raw),hashlib.sha256(raw).hexdigest()],
             "Scalar source/audit pin mismatch")
        commands=[line for line in text.splitlines() if line.lstrip().startswith("#")]
        need(commands==spec[kind+"_commands"] and
             re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$",text)==spec[kind+"_imports"],
             "Changed literal copied-provider commands/imports")
        expected=[]
        for line in commands:
            match=re.fullmatch(r"#(check|print axioms) ([A-Za-z0-9_.]+)",line)
            need(match is not None,"Unsupported copied-provider query command")
            short=match.group(2);full=short if "." in short else namespace+"."+short
            need(full in p["query_names"],"Query outside literal reviewed public interface")
            expected.append(["check" if match.group(1)=="check" else "axioms",full])
        need(expected==spec[kind+"_queries"],"Ordered copied-provider query events differ")
        if kind=="audit":
            need(len(re.findall(r"(?m)^example\b",text))==2,"Wrong full literal declaration count")
    need([len(spec[k+"_queries"]) for k in ("source","imported_axiom","audit")]==[2,4,2],
         "Scalar imported #check events omitted")
    need(spec["source_imports"]==["Lean","P196.Agent104P620Witness.FastInverse","P196.Direct196Overflow.ZeroGapASecondActual","P196.Direct196Overflow.BHighCarryShortBlock"] and
         spec["audit_imports"]==spec["imported_axiom_imports"]==[T["module"]],
         "Wrong copied-provider project imports")
    B=read(C["basis_ready"]["path"])
    need(B["status"]=="PASS_PURE_PREPARATION_UNENTERED" and B["provider_count"]==125 and
         len(B["runtime_records"])==1497,"Wrong original preparation metadata")
    basis={};providers={}
    for module in ORIGINAL_PROVIDER_MODULES:
        found=[r for r in B["restored_accepted_objects"] if r["module"]==module]
        need(len(found)==1,"Missing unique original provider")
        row=found[0];provider=P["providers"][module]
        need(provider["module"]==module and provider["imports"]==PROVIDER_IMPORTS[module] and
             provider["source"]["git_blob"]==row["source_git_blob"] and
             provider["source"]["bytes"]==row["source_identity"]["bytes"] and
             provider["source"]["sha256"]==row["source_identity"]["sha256"] and
             provider["object"]["git_blob"]==row["object_git_blob"] and
             provider["object"]["bytes"]==row["bytes"] and
             provider["object"]["sha256"]==row["sha256"] and
             row["provider_compilation_or_replay"] is False,
             "Wrong original copied-provider authority")
        expected_source=BASIS_ROOT/"contexts/646137/work/source"/(module.replace(".","/")+".lean")
        expected_object=BASIS_ROOT/"contexts/646137/work/objects"/(module.replace(".","/")+".olean")
        need(row["source_path"]==str(expected_source) and row["object_path"]==str(expected_object),
             "Original provider locations differ")
        exact(row["source_path"],{**provider["source"],"permissions":0o444})
        exact(row["object_path"],{**provider["object"],"permissions":0o444})
        basis[module]=row
        providers[module]={"module":module,"raw_source":provider["source"],
                           "raw_object":provider["object"],"original_authority":provider["authority"]}
    for module in LOCAL_PROVIDER_MODULES:
        local_row=verified_local_provider_inputs(C,P,B,module)
        basis[module]=local_row;local_provider=P["providers"][module]
        providers[module]={"module":module,"raw_source":local_provider["source"],
            "raw_object":local_provider["object"],"original_authority":local_provider["authority"]}
    expected_basis={"schema":"p196.actual-high-block-eighty-five-copied-provider-basis.v1",
                    "ready":BASIS_READY,"runtime_records":1497,
                    "providers":{m:{kind:{k:P["providers"][m][kind][k]
                        for k in ("bytes","sha256","git_blob")} for kind in ("source","object")}
                        for m in PROVIDER_MODULES}}
    need(C["provider_basis"]==expected_basis,"Wrong exact copied copied-provider basis")
    S=importlib.util.spec_from_file_location("original_copied_provider_support_"+name,C["original_runner"]["path"])
    O=importlib.util.module_from_spec(S);S.loader.exec_module(O)
    need(O.LIMITS==LIMITS and O.RUNNER_BUDGET_NS==750*10**9 and O.FINAL_RESERVE_NS==30*10**9,
         "Original execution policy differs")
    O.TARGETS=[spec]
    FS=importlib.util.spec_from_file_location("copied_provider_count_three_finalizer",safe(ROOT,C["provider_finalizer"]["path"]))
    Q=importlib.util.module_from_spec(FS);FS.loader.exec_module(Q)
    need(Q.finalize_three.__code__.co_freevars==(),"Unexpected finalizer closure")
    # Compatibility hook name stays literal so the original LocalRun class is unchanged.
    O.LOCAL_FINALIZE_125=types.FunctionType(Q.finalize_three.__code__,O.__dict__,"finalize_three")
    return T,P,spec,source_raw,B,basis,providers,O

def verified_local_provider_inputs(C,P,B,module):
    """Bind one of two fixed original results and its raw pair; never execute a provider."""
    need(module in LOCAL_VERIFIED_SPECS,"Unselected local provider")
    D=C["local_verified_providers"][module];Q=LOCAL_PROVIDER_RULES[module]
    need(D==LOCAL_VERIFIED_SPECS[module] and
         D["status"]=="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY" and D["object"] is not None and
         D["original_run"] is not None and D["publication_run"] is not None,
         "Local provider actual result or raw custody remains pending")
    module=D["module"];provider=P["providers"][module]
    need(provider["status"]=="LOCAL_FOUR_GATE_VERIFIED" and
         provider["source"]==D["source"] and provider["object"]==D["object"] and
         provider["authority"]["report"]==D["files"]["report"]["pin"] and
         provider["authority"]["completion"]==D["files"]["completion"]["pin"] and
         provider["authority"]["source_consumption"]==D["files"]["source_consumption"]["pin"] and
         provider["authority"]["canonical_registry_admission"] is False,
         "Local provider authority differs")
    raw={}
    for role,record in D["files"].items():
        path=safe(ROOT,record["path"]);exact(path,record["pin"]);raw[role]=path.read_bytes()
    def bound(role,want):
        got=pin(raw[role])
        need(got["bytes"]==want["bytes"] and got["sha256"]==want["sha256"] and
             ("git_blob" not in want or got["git_blob"]==want["git_blob"]),
             "Original local provider link differs: "+role)
        return got
    publication=unique(raw["publication_manifest"])
    need(publication["repository"]=="taco-jpg/p196-algorithm" and
         publication["target_module"]==D["module"] and
         publication["target_source"]==D["source"]["git_blob"] and
         publication["original_run"]==D["original_run"]["run_id"] and
         publication["original_job"]==D["original_run"]["job_id"] and
         publication["original_head"]==D["original_run"]["head"] and
         publication["publication_run"]==D["publication_run"]["run_id"],
         "Original published custody manifest differs")
    for role in ("report","completion","source_consumption","ready","accepted_object",
                 "stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit"):
        matches=[r for r in publication["selected"] if r["role"]==role]
        need(len(matches)==1 and matches[0]["original"]==D["files"][role]["pin"],
             "Original published member identity differs")
    report=unique(raw["report"]);completion=unique(raw["completion"])
    marker=unique(raw["source_consumption"]);ready=unique(raw["ready"])
    config=unique(raw["config"]);guard=unique(raw["guard"])
    target=unique(raw["target"]);old_plan=unique(raw["plan"])
    source=D["source"]["git_blob"]
    bound("report",completion["result"]);bound("source_consumption",completion["source_consumption"])
    bound("source_consumption",report["source_consumption"]["pin"])
    need(completion["module"]==marker["module"]==module and
         completion["source"]==marker["source"]==source and
         marker["automatic_reentry_allowed"] is False and
         completion["status"]==report["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
         completion["accepted"] is True and
         completion["actual_stages"]==completion["started_stages"]==4 and
         completion["not_run_stages"]==[] and completion["provider_executions"]==0 and
         report["target_order"]==report["accepted_modules"]==[module] and
         report["final_input_integrity_errors"]==report["local_final_integrity_errors"]==[],
         "Original local provider did not pass all four gates and final integrity")
    bound("ready",marker["ready"]);bound("ready",marker[Q["ready_key"]])
    bound("ready",report[Q["report_context_key"]]["ready"])
    for role in ("config","adapter"):
        bound(role,marker[role]);bound(role,ready[role])
    bound("guard",marker["fresh_authority"]);bound("guard",marker["reservation"])
    bound("guard",marker["current_consumption"]);bound("guard",config["fresh_authority"]["pin"])
    need(guard["target"]==source and guard["module"]==module and
         config["context"]==ready["context"]==marker["context"] and
         ready["source"]==source and ready["module"]==module and
         ready["schema"]==Q["ready_schema"] and
         ready["status"]==Q["ready_status"] and
         ready["provider_count"]==len(ready["restored_accepted_objects"])==Q["provider_count"] and
         len(ready["context_files"])==Q["context_files"] and ready["runtime_records"]==B["runtime_records"] and
         len(ready["runtime_records"])==1497 and
         report[Q["report_context_key"]]["effective_provider_count"]==Q["provider_count"],
         "Original local provider context differs")
    spec=ready["selected_target"]
    need(spec==target and target["module"]==module and target["source_git_sha1"]==source and
         [len(target[k+"_queries"]) for k in ("source","imported_axiom","audit")]==Q["query_counts"] and
         target["literal_declarations"]==Q["literal_declarations"] and target["required_leaf_stage_count"]==4 and
         target["required_leaf_stage_order"]==STAGES and
         pin(raw["plan"])["git_blob"]==target["source_plan_git_sha1"],
         "Original local provider literal query contract differs")
    for role in ("source","audit","imported_axiom"):
        got=bound(role,config["inputs"][role]["pin"])
        need(got["git_blob"]==target[role+"_git_sha1"] and
             [got["bytes"],got["sha256"]]==target[role+"_pin"],
             "Original provider source or audit bytes differ")
        records=[r for r in ready["context_files"] if r["path"]=="work/source/"+target[role+"_relative_path"]]
        need(len(records)==1 and records[0]["bytes"]==got["bytes"] and
             records[0]["sha256"]==got["sha256"] and records[0]["permissions"]==0o444,
             "Original provider prepared source record differs")
    need(set(old_plan["providers"])==set(Q["dependency_modules"]) and
         set(config["provider_basis"]["providers"])==set(Q["dependency_modules"]),
         "Original local provider dependency scope differs")
    for name in Q["dependency_modules"]:
        inherited=P["providers"][name];original=old_plan["providers"][name]
        need(inherited==original,"Original provider row changed through local result")
        rows=[r for r in ready["restored_accepted_objects"] if r["module"]==name]
        need(len(rows)==1,"Missing original local context provider")
        row=rows[0];want=config["provider_basis"]["providers"][name]
        need(row["provider_compilation_or_replay"] is False and
             row["source_git_blob"]==want["source"]["git_blob"]==inherited["source"]["git_blob"] and
             row["source_identity"]["bytes"]==want["source"]["bytes"]==inherited["source"]["bytes"] and
             row["source_identity"]["sha256"]==want["source"]["sha256"]==inherited["source"]["sha256"] and
             row["object_git_blob"]==want["object"]["git_blob"]==inherited["object"]["git_blob"] and
             row["bytes"]==want["object"]["bytes"]==inherited["object"]["bytes"] and
             row["sha256"]==want["object"]["sha256"]==inherited["object"]["sha256"],
             "Original local dependency identity differs")
    need(len(report["stages"])==4 and [r["kind"] for r in report["stages"]]==STAGES,
         "Original local provider stage order differs")
    for stage in report["stages"]:
        kind=stage["kind"];role="stage_"+kind
        suffix="_default_same_object_replay" if kind=="default_replay" else "_"+kind
        label="01_"+module+suffix
        need(stage["label"]==label and stage["role"]=="leaf" and
             stage["log"]["path"]=="logs/"+label+".log" and
             stage["status"]=="PASS" and stage["returncode"]==0 and stage["started"] is True,
             "Original local provider stage did not pass")
        bound(role,stage["log"])
    objects=[r for r in report["generated_objects_preserved"] if r["module"]==module]
    modules=[r for r in report["modules"] if r["module"]==module]
    need(len(objects)==len(modules)==1 and objects[0]["component_accepted"] is True and
         objects[0]["path"]=="objects/"+module.replace(".","/")+".olean" and
         modules[0]["accepted"] is True and
         [modules[0]["source_query_count"],modules[0]["imported_axiom_query_count"],
          modules[0]["full_audit_query_count"]]==Q["query_counts"],
         "Original local object was not accepted")
    bound("accepted_object",objects[0]);bound("accepted_object",modules[0]["compiled_object"])
    need(objects[0]["logical_git_blob"]==D["object"]["git_blob"],
         "Original accepted object Git identity differs")
    return {"module":module,"source_path":str(safe(ROOT,D["files"]["source"]["path"])),
            "object_path":str(safe(ROOT,D["files"]["accepted_object"]["path"])),
            "bytes":D["object"]["bytes"],"sha256":D["object"]["sha256"],"permissions":0o444,
            "source_identity":{"bytes":D["source"]["bytes"],"sha256":D["source"]["sha256"],"permissions":0o444},
            "source_git_blob":source,"object_git_blob":D["object"]["git_blob"],
            "provider_compilation_or_replay":False,"copied_from_prepared_ready":D["files"]["ready"]["pin"]}

def consumed_receipt_source(record,expected):
    need(isinstance(record,dict),"Malformed original guard receipt")
    carriers=[]
    if "source" in record: carriers.append(record["source"])
    if "target" in record:
        need(isinstance(record["target"],dict),"Malformed original guard target")
        if "source" in record["target"]: carriers.append(record["target"]["source"])
    need(bool(carriers),"Missing original guard source carrier")
    ids=[value.get("git_blob") if isinstance(value,dict) else value for value in carriers]
    need(all(isinstance(value,str) and re.fullmatch(r"[0-9a-f]{40}",value) for value in ids),
         "Malformed original guard source identity")
    need(all(value==expected for value in ids),"Conflicting original guard source identity")
    return ids[0]
def authority(C,target,providers):
    descriptor=C["fresh_authority"];path=safe(ROOT,descriptor["path"])
    exact(path,descriptor["pin"]);F=read(path)
    need(F["schema"]=="p196.root972.current-native-source-guard.v2" and
         F["status"]=="ROOT_FROZEN_ONE_NATIVE_ENTRY" and F["execution_authorized"] is True,
         "Fresh authority is unselected or incomplete")
    need(F["owner"]=="Root972" and F["target"]==target["source"] and
         F["module"]==target["module"] and F["automatic_reentry_allowed"] is False and
         F["canonical_registry_writes"]==0 and F["provider_executions"]==0,
         "Wrong fresh singleton authority")
    need(F["root_reserved_sources"]==["646137d668645465989a23a11863737669216e09","41e3348add1a9bfc76ee81b444dab6dc41980c83","e3b1eaa675271054d8ec5cc2267959442d1d729c","07fe175e1c23c31e462bb0ce0f2957c6e919525c","6e41de9087d5230af6a14d3e708322ef6a578664","6f47e9ca23a8d82a120f1a34b7ededd04edccbae","24c2d96d2f94ab7010a120ce8f84b99c00ba695d","156b1b1eca8879964c9964a6e921490b6cd66a2a","9187de358d85e89f094769be886f58a236f07169","45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e","1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb","e44680771ef84e9ac21ff60c273bb7a34bcef429"] and
         F["target"] in F["root_reserved_sources"],"Root972 ownership differs")
    need(F["provider_basis"]==C["provider_basis"],"Fresh guard uses another original provider basis")
    def document(d):
        q=safe(ROOT,d["path"]);exact(q,d["pin"]);return read(q)
    inputs=F["inputs"]
    need(set(inputs)=={"registry","global_consumption","local_overlay","reservation","owner_snapshot","historical_selection"},
         "Incomplete current authority inputs")
    reservation_path=safe(ROOT,inputs["reservation"]["path"])
    exact(reservation_path,inputs["reservation"]["pin"])
    need(inputs["reservation"]["pin"]["git_blob"]=="ec7522f63009a4a92189063cea8c507259baabe8",
         "Historical two-target reservation changed")
    need(F["context_allocation"]=={"owner":"Root972","source":target["source"],
                                  "module":target["module"],"context":C["context"]},
         "Missing fresh exact repaired saved-seven allocation")
    registry=document(inputs["registry"]);global_consumed=document(inputs["global_consumption"])
    local=document(inputs["local_overlay"]);owner=document(inputs["owner_snapshot"])
    global_ids=global_consumed["consumed_source_ids"]
    need(len(registry)==F["registry_count"] and len({r["module"] for r in registry})==len(registry) and
         len(global_ids)==len(set(global_ids))==global_consumed["count"]==F["global_consumed_count"] and
         global_consumed["automatic_reentry_allowed"] is False,"Wrong current canonical snapshot")
    need(inputs["local_overlay"]["pin"]["git_blob"]==CURRENT["consumed"],
         "Original local outcomes changed")
    local_ids={r["source"] for r in local["local_actual_entries"]}
    need(local_ids=={"bef9e986b1492d774274e3febf196b1e97e9e4a7",
                    "3c9a58a9b06971dcd8228fa4a5c798704f44dbde",
                    "5a810e0f284330b9b08299990785dd83349735ea",
                    "e1b0000cbe677da2b3cf47d6563ce20d5a7b899b",
                    "d7906c60f590e3eb9247b76359cfa139627065ed",
                    "f894740007f227d4f45507d8b9ca9620a8dc8d90",
                    "c72dc4a1317d498e92f56ef2c9d38afb3dba59ae",
                    "825cab035cbdd7334df26f53b1114b67c90806dc"} and
         len(local["local_actual_entries"])==8 and local["automatic_reentry_allowed"] is False,
         "Wrong eight authentic local outcomes")
    need(owner["id"]==8252230896 and owner["updated_at"]==F["owner_snapshot_updated_at"] and
         "ef8a38a5923cbdf99f0c6e28132d925fdfc2c760" in owner["body"] and
         "Root972" in owner["body"] and "did not enter646137 or41e334" in owner["body"],
         "Missing actual owner preparation handoff")
    legacy=document(inputs["historical_selection"])
    need(legacy["schema"]=="P196_NATIVE62_EXACT_SOURCE_SELECTION_V1" and
         len(legacy["subjects"])==71 and
         local["active_native62_selection"]==inputs["historical_selection"]["pin"],
         "Original historical selection identity differs")
    additions=set(local["external_native64_additions"])
    need(additions=={"55c1c4ec26ac5132f59f92802de7f4d65ae7df4a",
                     "22aa7f13f75f2542a229fad7c89746ea63ddc647"},
         "Original historical two-source additions differ")
    legacy_ids={r["source"]["git_blob"] for r in legacy["subjects"]}|additions
    need(len(legacy_ids)==73 and F["historical_excluded_source_ids"]==sorted(legacy_ids),
         "Historical nonduplication exclusions differ")
    guards=F["guards"]
    need([g["label"] for g in guards]==["Guard"+str(i) for i in range(1,10)],
         "Incomplete Guard1-9 scope")
    guard_consumed=set();guard_reserved=set(legacy_ids);scope_records=[]
    for g in guards:
        need(g["status"]=="SEALED_EXACT_SOURCE_SCOPE","Unsealed native guard scope")
        A=document(g["authority"]);S=document(g["selection"])
        selected=set(A["source_ids"])|set(A.get("dependency_cache_source_ids",[]))
        need(selected==set(g["source_ids"]) and len(g["source_ids"])==len(selected),
             "Guard source IDs differ")
        need(all(isinstance(s,str) and re.fullmatch(r"[0-9a-f]{40}",s) for s in selected),
             "Malformed guard source identity")
        selection_text=json.dumps(S,sort_keys=True)
        need(all(s in selection_text for s in selected),"Guard source missing from exact selection")
        taken=set()
        for receipt in g["consumed_receipts"]:
            R=document(receipt)
            source_id=consumed_receipt_source(R,receipt["source"])
            need(source_id==receipt["source"] and source_id in selected and
                 R["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                 R.get("reentry_allowed",R.get("automatic_reentry_allowed")) is False,
                 "Wrong original guard consumption receipt")
            taken.add(source_id)
        need(taken==set(g["consumed_source_ids"]),"Guard consumed extraction differs")
        need(set(g["reserved_source_ids"])==selected-taken,
             "Guard conservative reservation extraction differs")
        guard_consumed|=taken;guard_reserved|=selected
        scope_records.append({"label":g["label"],"authority":g["authority"]["pin"],
                              "selection":g["selection"]["pin"],
                              "consumed":sorted(taken),"selected":sorted(selected)})
    extra_ids=set()
    need(len(F["post_basis_entries"])==8 and
         F["post_basis_entries"][0]["pin"]==PRECEDING_CONSUMPTION_PIN and
         F["post_basis_entries"][1]["source"]==PRECEDING6E41_SOURCE and
         F["post_basis_entries"][2]["source"]==PRECEDING6F47_SOURCE and
         F["post_basis_entries"][3]["source"]=="156b1b1eca8879964c9964a6e921490b6cd66a2a" and
         F["post_basis_entries"][4]["source"]=="24c2d96d2f94ab7010a120ce8f84b99c00ba695d" and
         F["post_basis_entries"][5]["source"]=="9187de358d85e89f094769be886f58a236f07169" and
         F["post_basis_entries"][6]["source"]=="45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e" and
         F["post_basis_entries"][7]["source"]=="e44680771ef84e9ac21ff60c273bb7a34bcef429",
         "Missing exact original646, measured6e41, actual6f47, failedclock2, accepted24c and repairedclock2 consumption extensions")
    for d in F["post_basis_entries"]:
        E=document(d);sid=E["source"]
        need(E["schema"]=="p196.root972.local-source-entry.v1" and
             E["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
             E["automatic_reentry_allowed"] is False and sid in F["root_reserved_sources"] and
             sid==d["source"] and E["module"]==d["module"],
             "Wrong additional original local source-consumption receipt")
        extra_ids.add(sid)
    need(len(extra_ids)==len(F["post_basis_entries"]),"Duplicate additional consumed source")
    ids=set(global_ids)|local_ids|guard_consumed|extra_ids
    reserved=guard_reserved-ids
    need(F["consumed_source_ids"]==sorted(ids) and F["consumed_count"]==len(ids) and
         F["reserved_source_ids"]==sorted(reserved),"Fresh consumption/reservation union differs")
    unconsumed(target,ids,registry)
    need(target["source"] not in guard_reserved,"Selected source is externally reserved")
    modules={r["module"] for r in registry}
    source_ids={r["source"].get("git_blob") for r in registry};source_sha={r["source"].get("sha256") for r in registry}
    object_ids={r["object"].get("git_blob") for r in registry};object_sha={r["object"].get("sha256") for r in registry}
    for r in providers.values():
        need(r["module"] not in modules and r["raw_source"]["git_blob"] not in source_ids and
             r["raw_source"]["sha256"] not in source_sha and r["raw_object"]["git_blob"] not in object_ids and
             r["raw_object"]["sha256"] not in object_sha,"Unexpected current provider overlap")
    exact(C["basis_ready"]["path"],BASIS_READY)
    need(C["preceding_run"]["run_id"]==52973677783 and
         C["preceding_run"]["job_id"]==164015545146 and
         C["preceding_run"]["source"]=="646137d668645465989a23a11863737669216e09" and
         C["preceding_run"]["terminal_status"]=="SUCCESS" and
         C["preceding_run"]["source_entry_status"]=="ENTERED",
         "Missing truthful repaired646 terminal observation")
    evidence=C["preceding_run_evidence"]
    need(len(evidence)==2 and {d["role"] for d in evidence}==
         {"SOURCE_CONSUMPTION","COMPLETION"},"Incomplete exact preceding terminal receipts")
    prior={d["role"]:(d,document(d)) for d in evidence}
    ed,entry=prior["SOURCE_CONSUMPTION"];cd,completion=prior["COMPLETION"]
    need(ed["pin"]==PRECEDING_CONSUMPTION_PIN and cd["pin"]==PRECEDING_COMPLETION_PIN and
         ed["pin"]==F["post_basis_entries"][0]["pin"] and
         entry["source"]==completion["source"]==C["preceding_run"]["source"] and
         entry["module"]==completion["module"] and
         completion["source_consumption"]==PRECEDING_CONSUMPTION_PIN and
         completion["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and completion["accepted"] is True and
         completion["actual_stages"]==completion["started_stages"]==4 and
         completion["not_run_stages"]==[] and completion["provider_executions"]==0 and
         entry["source"] in ids,
         "Preceding native outcome or source consumption differs")
    next_prior=C["preceding6e41"]
    need(next_prior["status"]=="COMPLETE_ENTRY_RESULT_BOUND" and
         next_prior["source"]==PRECEDING6E41_SOURCE and next_prior["module"]==PRECEDING6E41_MODULE and
         next_prior["run_id"]==52980839489 and next_prior["job_id"]==164039334239 and
         next_prior["consumption"]["pin"]==FAILED6E_CONSUMPTION_PIN and
         next_prior["completion"]["pin"]==FAILED6E_COMPLETION_PIN,
         "Root-owned6e41 outcome is not yet bound")
    prior_entry=document(next_prior["consumption"]);prior_done=document(next_prior["completion"])
    need(next_prior["consumption"]["pin"]==F["post_basis_entries"][1]["pin"] and
         prior_entry["source"]==prior_done["source"]==PRECEDING6E41_SOURCE and
         prior_entry["module"]==prior_done["module"]==PRECEDING6E41_MODULE and
         prior_entry["schema"]=="p196.root972.local-source-entry.v1" and
         prior_entry["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
         prior_entry["automatic_reentry_allowed"] is False and
         prior_done["source_consumption"]==next_prior["consumption"]["pin"] and
         prior_done["status"] in {"PASS_LOCAL_ALL_FOUR_GATES","FAILED_OR_INCOMPLETE_PRESERVED"} and
         isinstance(prior_done["accepted"],bool) and prior_done["provider_executions"]==0 and
         PRECEDING6E41_SOURCE in ids,
         "Measured6e41 source accounting differs")
    if prior_done["accepted"]:
        need(prior_done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
             prior_done["actual_stages"]==prior_done["started_stages"]==4 and
             prior_done["not_run_stages"]==[],"Incomplete claimed6e41 four-gate outcome")
    recent=C["preceding6f47"]
    need(recent["status"]=="COMPLETE_ENTRY_RESULT_BOUND" and
         recent["source"]==PRECEDING6F47_SOURCE and recent["module"]==PRECEDING6F47_MODULE and
         type(recent["run_id"]) is int and recent["run_id"]>0 and
         type(recent["job_id"]) is int and recent["job_id"]>0 and
         recent["terminal_status"] in {"SUCCESS","FAILURE"} and
         recent["source_entry_status"]=="ENTERED",
         "Root-owned6f47 outcome has not been bound; no source entry permitted")
    recent_entry=document(recent["consumption"]);recent_done=document(recent["completion"])
    need(recent["consumption"]["pin"]==F["post_basis_entries"][2]["pin"] and
         recent_entry["source"]==recent_done["source"]==PRECEDING6F47_SOURCE and
         recent_entry["module"]==recent_done["module"]==PRECEDING6F47_MODULE and
         recent_entry["schema"]=="p196.root972.local-source-entry.v1" and
         recent_entry["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
         recent_entry["automatic_reentry_allowed"] is False and
         recent_done["source_consumption"]==recent["consumption"]["pin"] and
         recent_done["status"] in {"PASS_LOCAL_ALL_FOUR_GATES","FAILED_OR_INCOMPLETE_PRESERVED"} and
         isinstance(recent_done["accepted"],bool) and recent_done["provider_executions"]==0 and
         PRECEDING6F47_SOURCE in ids,
         "Actual6f47 consumption/completion join differs")
    if recent_done["accepted"]:
        need(recent_done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
             recent_done["actual_stages"]==recent_done["started_stages"]==4 and
             recent_done["not_run_stages"]==[],"Incomplete claimed6f47 four-gate outcome")
    else:
        need(recent_done["status"]=="FAILED_OR_INCOMPLETE_PRESERVED",
             "Contradictory actual6f47 failed outcome")
    additional=C["additional_actual_entries"]
    need(len(additional)==5 and
         [x["source"] for x in additional]==[
             "156b1b1eca8879964c9964a6e921490b6cd66a2a",
             "24c2d96d2f94ab7010a120ce8f84b99c00ba695d",
             "9187de358d85e89f094769be886f58a236f07169",
             "45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e",
             "e44680771ef84e9ac21ff60c273bb7a34bcef429"] and
         [x["run_id"] for x in additional]==[52989749420,52990395298,52994080384,52998579259,53004154776] and
         [x["job_id"] for x in additional]==[164069069045,164071227975,164083689386,164098760170,164117544803],
         "Additional original source outcomes differ")
    for index,record in enumerate(additional,3):
        entered=document(record["consumption"]);done=document(record["completion"])
        need(record["consumption"]["pin"]==F["post_basis_entries"][index]["pin"] and
             entered["source"]==done["source"]==record["source"] and
             entered["module"]==done["module"]==record["module"] and
             entered["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
             entered["automatic_reentry_allowed"] is False and
             done["source_consumption"]==record["consumption"]["pin"] and
             done["provider_executions"]==0 and record["source"] in ids,
             "Additional original consumption/completion link differs")
        if index==3:
            need(done["accepted"] is False and done["status"]=="FAILED_OR_INCOMPLETE_PRESERVED" and
                 done["actual_stages"]==done["started_stages"]==1 and
                 done["not_run_stages"]==STAGES[1:],"Failed original clock2 scope differs")
        else:
            need(done["accepted"] is True and done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
                 done["actual_stages"]==done["started_stages"]==4 and
                 done["not_run_stages"]==[],"Accepted original24c or repairedclock2 scope differs")
    need(recent_done["accepted"] is True,"The selected local6f47 provider must be four-gate accepted")
    if ENTRY_READY_PIN is not None:
        exact(Path(C["context"])/"READY.json",{**ENTRY_READY_PIN,"permissions":0o444})
    return {"reservation":inputs["reservation"]["pin"],"registry":inputs["registry"]["pin"],
            "consumption":descriptor["pin"],"global_consumption":inputs["global_consumption"]["pin"],
            "active_selection":descriptor["pin"],"owner_snapshot":inputs["owner_snapshot"]["pin"],
            "join":descriptor["pin"],"target_unconsumed":True,
            "scope":"PINNED_PREENTRY_SNAPSHOT_LOCAL_DURABLE_ENTRY_REVALIDATED_SEPARATELY","provider_overlap":0,
            "observed_global_counts":[len(registry),len(global_ids)],"local_consumption_union":len(ids),
            "canonical_registry_adoption_by_this_run":False,"private_task_or_ci_identity_claimed":False,
            "external_original_outcomes":"EXACT_ORIGINAL_GUARD1_TO9_RECORDS_BOUND",
            "active_selection_record_role":"PINNED_GUARD1_TO9_AND_ROOT972_HIGH_BLOCK_ALLOCATION",
            "externally_reserved_count":len(reserved),"canonical_global_snapshot_mutated":False,
            "guard_scopes":scope_records,"known_consumed_source_ids":sorted(ids),
            "reserved_source_ids":sorted(reserved),"original_local_overlay":inputs["local_overlay"]["pin"],
            "retained_historical_exclusions":inputs["historical_selection"]["pin"],
            "post_basis_consumed_source_ids":sorted(extra_ids),
            "preceding_run_observation":C["preceding_run"],
            "preceding6f47_observation":C["preceding6f47"],
            "additional_actual_entries":C["additional_actual_entries"],
            "consumption_scope":"KNOWN_ACTUAL_CONSUMPTION_PLUS_CONSERVATIVE_SELECTED_EXCLUSIONS"}

def prepare(C,CP,name):
    T,P,spec,raws,B,basis,providers,O=copied_provider_inputs(C,name)
    A=authority(C,T,providers);W=Path(C["context"])
    need(W==Path(T["context"]) and not W.exists(),"Three-provider context already exists")
    need(not (CONSUMPTION/(T["source"]+".json")).exists(),"Three-provider source already entered")
    for r in B["runtime_records"]:exact(r["path"],r)
    W.mkdir(parents=True,exist_ok=False);work=W/"work";evidence=W/"evidence"
    evidence.mkdir();source_root=work/"source";objects=work/"objects"
    source_root.mkdir(parents=True);objects.mkdir(parents=True)
    source_paths=[]
    for kind in ("source","imported_axiom","audit"):
        dest=safe(source_root,spec[kind+"_path"]);new(dest,raws[kind],0o444)
        new(safe(evidence/"source",spec[kind+"_path"]),raws[kind],0o444)
        source_paths.append(str(dest))
    copied=[];provider_paths=[]
    for module in PROVIDER_MODULES:
        provider=P["providers"][module];row=basis[module]
        source_dest=source_root/(module.replace(".","/")+".lean")
        object_dest=objects/(module.replace(".","/")+".olean")
        new(source_dest,Path(row["source_path"]).read_bytes(),0o444)
        new(object_dest,Path(row["object_path"]).read_bytes(),0o444)
        source_identity=exact(source_dest,{**provider["source"],"permissions":0o444})
        object_identity=exact(object_dest,{**provider["object"],"permissions":0o444})
        copied.append({"module":module,"source_path":str(source_dest),"object_path":str(object_dest),
            "bytes":object_identity["bytes"],"sha256":object_identity["sha256"],"permissions":0o444,
            "source_identity":{k:source_identity[k] for k in ("bytes","sha256","permissions")},
            "source_git_blob":provider["source"]["git_blob"],
            "object_git_blob":provider["object"]["git_blob"],"provider_compilation_or_replay":False,
            "original_authority":provider["authority"],"copied_from_prepared_ready":row.get("copied_from_prepared_ready",BASIS_READY)})
        provider_paths.extend([source_dest,object_dest])
    context_files=[]
    for path in sorted([Path(p) for p in source_paths]+provider_paths):
        context_files.append({"path":str(path.relative_to(W)),**exact(path)})
    need(len(context_files)==173,"Wrong copied-provider nine-file context")
    R={"schema":"p196.root972.copied-provider-preparation.v1","status":"PASS_COPY_ONLY_COPIED_PROVIDER_PREPARATION_UNENTERED",
       "target":name,"source":T["source"],"module":T["module"],"context":str(W),
       "config":CP,"adapter":C["adapter_pin"],"selected_target":spec,
       "provider_count":85,"provider_basis":C["provider_basis"],"basis_ready":BASIS_READY,
       "restored_accepted_objects":copied,"runtime_records":B["runtime_records"],
       "context_files":context_files,"source_paths":source_paths,"public_authority":A,
       "prior_accounting":{"scope":"THIS_EXACT_SAVED_SEVEN_SOURCE_UNENTERED_AT_PINNED_GUARD",
           "source":T["source"],"prior_consumed_seconds":None,"all_research_seconds":None,
           "historical_remainder":"UNQUANTIFIED","preceding_run":C["preceding_run"]},
       "original_pure_tests":{"status":"HISTORICAL_BASIS_ONLY_NOT_RERUN",
           "basis_ready":BASIS_READY,"historical_records":B["original_pure_tests"],
           "target_test_or_proof_credit":False},
       "native_actions":0,"provider_builds":0,"provider_replays":0,"restoration_actions":0,
       "qualification":"Copied83 original provider pairs and two fixed original four-gate verified local pairs, then staged three unchanged target files; no provider prepare/restore or native process was invoked."}
    ready=encoded(R);new(W/"READY.json",ready,0o444)
    return {"target":name,"ready":pin(ready),"ready_path":str(W/"READY.json"),
            "provider_count":85,"context_files":173,"native_actions":0}

def prepared_context(C,CP,name,ready_sha):
    T,P,spec,raws,B,basis,providers,O=copied_provider_inputs(C,name);W=Path(C["context"])
    raw=(W/"READY.json").read_bytes()
    need(hashlib.sha256(raw).hexdigest()==ready_sha,"Unreviewed copied-provider readiness")
    R=unique(raw)
    need(R["schema"]=="p196.root972.copied-provider-preparation.v1" and
         R["status"]=="PASS_COPY_ONLY_COPIED_PROVIDER_PREPARATION_UNENTERED" and
         R["config"]==CP and R["adapter"]==C["adapter_pin"] and
         R["target"]==name and R["source"]==T["source"] and R["module"]==T["module"] and
         R["context"]==str(W) and R["selected_target"]==spec and
         R["provider_count"]==len(providers)==85 and len(R["restored_accepted_objects"])==85 and
         R["basis_ready"]==BASIS_READY and R["provider_basis"]==C["provider_basis"],
         "Prepared copied-provider tuple differs")
    need(R["runtime_records"]==B["runtime_records"] and len(R["runtime_records"])==1497 and
         len(R["context_files"])==173,"Changed original runtime or copied-provider context scope")
    A=authority(C,T,providers)
    need(R["public_authority"]==A,"Three-provider authority changed after preparation")
    expected_paths={str(Path("work/source")/spec[k+"_path"]) for k in ("source","imported_axiom","audit")}
    expected_paths|={str(Path("work/source")/(m.replace(".","/")+".lean")) for m in PROVIDER_MODULES}
    expected_paths|={str(Path("work/objects")/(m.replace(".","/")+".olean")) for m in PROVIDER_MODULES}
    need({r["path"] for r in R["context_files"]}==expected_paths and
         len({r["path"] for r in R["context_files"]})==173,"Three-provider context inventory differs")
    for r in R["context_files"]:exact(safe(W,r["path"]),r)
    for r in R["runtime_records"]:exact(r["path"],r)
    for kind in ("source","imported_axiom","audit"):
        exact(safe(W/"work/source",spec[kind+"_path"]),{**C["inputs"][kind]["pin"],"permissions":0o444})
    expected_sources=[str(safe(W/"work/source",spec[k+"_path"])) for k in ("source","imported_axiom","audit")]
    need(R["source_paths"]==expected_sources,"Wrong protected copied-provider source paths")
    copied_rows=R["restored_accepted_objects"]
    need([r["module"] for r in copied_rows]==list(PROVIDER_MODULES),
         "Wrong copied copied-provider order or scope")
    for copied in copied_rows:
        module=copied["module"];row=basis[module];provider=P["providers"][module]
        need(copied["source_path"]==str(W/"work/source"/(module.replace(".","/")+".lean")) and
             copied["object_path"]==str(W/"work/objects"/(module.replace(".","/")+".olean")) and
             copied["source_git_blob"]==row["source_git_blob"] and
             copied["object_git_blob"]==row["object_git_blob"] and
             copied["provider_compilation_or_replay"] is False and
             copied["bytes"]==row["bytes"] and copied["sha256"]==row["sha256"] and
             copied["permissions"]==0o444 and copied["source_identity"]==row["source_identity"] and
             copied["original_authority"]==provider["authority"] and
             copied["copied_from_prepared_ready"]==row.get("copied_from_prepared_ready",BASIS_READY),
             "Wrong copied original provider")
        exact(copied["source_path"],{**provider["source"],"permissions":0o444})
        exact(copied["object_path"],{**provider["object"],"permissions":0o444})
    target=W/"work/objects"/O.module_path(T["module"],".olean")
    need(not target.exists() and not (W/"evidence/LEAN_VERIFICATION.json").exists(),
         "Three-provider context already entered")
    need(not (CONSUMPTION/(T["source"]+".json")).exists(),"Three-provider source already entered locally")
    return T,P,spec,providers,O,W,R,raw,A


class LocalRun:
    def __init__(self,C,CP,name,R,O,providers,start_ns):
        self.config,self.config_pin,self.name=C,CP,name
        self.target,self.ready,self.support,self.providers=selection(name),R,O,providers
        self.root=Path(R["context"]);self.work=self.root/"work";self.evidence=self.root/"evidence"
        self.start_ns,self.active_pid=start_ns,None
        self.source_paths=[Path(p) for p in R["source_paths"]]
        self.provider_paths=[Path(r[k]) for r in R["restored_accepted_objects"] for k in ("source_path","object_path")]
        self.runtime_records=[{k:r[k] for k in ("path","bytes","sha256","permissions")} for r in R["runtime_records"]]
        allowed=sorted(os.sched_getaffinity(0));need(allowed,"No allowed CPU");self.cpu=allowed[0]
        self.stage=types.MethodType(O.Run.stage,self)
        self.stop_group=types.MethodType(O.Run.stop_group,self)
        self.native_environment=types.MethodType(O.Run.native_environment,self)
        self.remaining=types.MethodType(O.Run.remaining,self)
        spec=R["selected_target"]
        self.report={"schema":"p196.root972.local-four-stage-result.v1","status":"RUNNING",
            "execution_route":"ACTUAL_LOCAL_PUBLIC_RESERVATION","private_task_or_github_actions_identity_claimed":False,
            "target_order":[self.target["module"]],
            "modules":[{"module":self.target["module"],"status":"UNRUN","accepted":False,
                        "source_query_count":len(spec["source_queries"]),
                        "full_audit_query_count":len(spec["audit_queries"]),
                        "imported_axiom_query_count":len(spec["imported_axiom_queries"]),
                        "full_literal_declarations":spec["literal_declarations"]}],
            "component_verified_prefix":[],"accepted_modules":[],"canonical_pool_admission":False,
            "stages":[],"restored_accepted_objects":R["restored_accepted_objects"],
            "runtime_inputs":len(self.runtime_records),"public_authority":R["public_authority"],
            "limits":O.LIMITS,"runner_budget_seconds":750,"finalization_reserve_seconds":30,
            "allowed_cpu_list_before":allowed,"selected_cpu":self.cpu,
            "provider_mode":"COPY_ONLY_EXISTING_ACCEPTED_EXACT_BYTES","provider_reconstruction_attempts":0,
            "provider_mathematical_credit":0,"prior_accounting":R["prior_accounting"],
            "prior_consumed_seconds":None,"all_research_seconds":None,"unknown_historical_remainder":"UNQUANTIFIED",
            "runner_started_unix_ns":time.time_ns(),"source_consumption":None,
            "original_pure_tests":R["original_pure_tests"],"required_stages":STAGES}
    def save(self):
        rows=self.report["stages"]
        self.report["controlled_subprocesses_started"]=sum(bool(r.get("started")) for r in rows)
        self.report["p196_verification_subprocesses_started"]=sum(bool(r.get("started")) for r in rows)
        self.report["accepted_provider_stage_reruns_started"]=0
        self.report["accepted_source_recompilations_started"]=0
        self.report["accepted_provider_replays_started"]=0
        elapsed=time.monotonic_ns()-self.start_ns
        self.report["current_runner_charge_ns"]=elapsed
        self.report["current_runner_charge_seconds"]=self.support.seconds(elapsed)
        self.report["charge_scope"]="This actual local run including revalidation; prior preparation reported separately"
        self.support.atomic_json(self.evidence/"LEAN_VERIFICATION.json",self.report)
    def check_lease(self):
        # The unchanged stage hook now checks actual local authority, not a private lease.
        authority(self.config,self.target,self.providers)
        need(self.report["source_consumption"] is not None,"No durable local entry")
        exact(self.consumption_path,self.consumption_pin)
        exact(ROOT/"CONFIG.local.json",self.config_pin)
        exact(__file__,self.config["adapter_pin"])
        repair_files(self.config)
    def execute(self):
        O=self.support
        require,fingerprint=O.require,O.fingerprint
        module_path,exact_write=O.module_path,O.exact_write
        TARGETS=O.TARGETS
        source_root,objects=self.work/"source",self.work/"objects"
        toolchain=Path(self.config["toolchain"]);lean=toolchain/"bin/lean"
        checker=Path(self.config["checker_root"])/".lake/build/bin/lean4checker"
        env=self.native_environment(toolchain,objects)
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
                self.stage(base + "_imported_axiom_audit", "leaf", "imported_axiom_audit",
                           [*strict, spec["imported_axiom_path"]], source_root, env,
                           spec["imported_axiom_queries"], [*protected, target])
                require(fingerprint(target) == pin, "New object changed after imported axiom audit")
                self.stage(base + "_full_literal_audit", "leaf", "full_literal_audit",
                           [*strict, spec["audit_path"]], source_root, env,
                           spec["audit_queries"], [*protected, target])
                require(fingerprint(target) == pin, "New object changed after full literal audit")
                component["status"] = "FOURPASS_PENDING_FINAL_INPUT_BINDINGS"
                component["source_query_outputs"] = len(spec["source_queries"])
                component["audit_query_outputs"] = len(spec["audit_queries"])
                component["imported_axiom_query_outputs"] = len(spec["imported_axiom_queries"])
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
        errors=[]
        try:
            for r in self.ready["runtime_records"]:exact(r["path"],r)
            for r in self.ready["context_files"]:exact(safe(self.root,r["path"]),r)
            authority(self.config,self.target,self.providers)
            exact(__file__,self.config["adapter_pin"]);exact(ROOT/"CONFIG.local.json",self.config_pin)
            exact(self.consumption_path,self.consumption_pin)
            repair_files(self.config)
            expected={str(self.support.module_path(m,".olean")) for m in self.providers}
            t=str(self.support.module_path(self.target["module"],".olean"))
            found={str(p.relative_to(self.work/"objects")) for p in (self.work/"objects").rglob("*.olean")}
            need(expected<=found<=expected|{t},"Unexpected final project object scope")
        except BaseException as error:errors.append(type(error).__name__+": "+str(error))
        if errors:
            self.report["four_pass_prefix_before_local_integrity_rejection"]=list(self.report["component_verified_prefix"])
            self.report["component_verified_prefix"]=[]
        # Exact count-only successor preserves every original final integrity condition.
        original_ok=self.support.LOCAL_FINALIZE_125(self)
        rows=self.report["stages"]
        ordered=(len(rows)==4 and [r["kind"] for r in rows]==STAGES and
                 all(r["status"]=="PASS" and r["role"]=="leaf" for r in rows))
        ok=original_ok and not errors and ordered
        self.report["local_final_integrity_errors"]=errors
        if not ok:
            self.report["accepted_modules"]=[]
            for component in self.report["modules"]:component["accepted"]=False
        self.report["status"]="PASS_LOCAL_ALL_FOUR_GATES" if ok else "FAILED_OR_INCOMPLETE_PRESERVED"
        self.report["not_run_required_stages"]=[s for s in STAGES if s not in
            [r["kind"] for r in rows if r.get("started")]]
        for r in self.report.get("generated_objects_preserved",[]):
            r["logical_git_blob"]=exact(safe(self.evidence,r["path"]))["git_blob"];r["component_accepted"]=ok
        self.save()
        self.support.atomic_json(self.evidence/"COMPLETION.json",{
            "status":self.report["status"],"module":self.target["module"],"source":self.target["source"],
            "accepted":ok,"actual_stages":len(rows),"started_stages":sum(bool(r.get("started")) for r in rows),
            "not_run_stages":self.report["not_run_required_stages"],
            "result":pin((self.evidence/"LEAN_VERIFICATION.json").read_bytes()),
            "source_consumption":self.consumption_pin,"provider_executions":0})
        return ok

def run(C,CP,name,ready_sha,start_ns):
    global ENTRY_READY_PIN
    T,P,spec,providers,O,W,R,raw,A=prepared_context(C,CP,name,ready_sha)
    ENTRY_READY_PIN=pin(raw)
    exact(W/"READY.json",{**ENTRY_READY_PIN,"permissions":0o444})
    CONSUMPTION.mkdir(parents=True,exist_ok=True)
    with (CONSUMPTION/"native_lane.lock").open("a+b") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        need(not (CONSUMPTION/(T["source"]+".json")).exists(),"Source already entered locally")
        authority(C,T,providers)
        obj=LocalRun(C,CP,name,R,O,providers,start_ns)
        obj.report["copied_provider_context"]={"effective_provider_count":85,"ready":ENTRY_READY_PIN,
                                     "basis_ready":BASIS_READY,"preceding_run":C["preceding_run"],
                                     "source_review_packet":spec["source_review_packet"]}
        entry={"schema":"p196.root972.local-source-entry.v1","status":"ENTERED_RESULT_NOT_YET_KNOWN",
               "source":T["source"],"module":T["module"],"reservation":C["fresh_authority"]["pin"],
               "current_consumption":A["consumption"],"ready":pin(raw),
               "fresh_authority":C["fresh_authority"]["pin"],"copied_provider_ready":ENTRY_READY_PIN,
               "adapter":C["adapter_pin"],"config":CP,"entered_unix_ns":time.time_ns(),
               "entered_monotonic_ns":time.monotonic_ns(),"pid":os.getpid(),"context":str(W),
               "automatic_reentry_allowed":False,
               "qualification":"Actual exact actual-high-block source consumption;85 copied providers, no provider proof replay; no private task or GitHub identity inferred"}
        obj.consumption_path,obj.consumption_pin=consume_once(CONSUMPTION,T,entry)
        obj.report["source_consumption"]={"path":str(obj.consumption_path),"pin":obj.consumption_pin};obj.save()
        previous={}
        def interrupted(signum,frame):raise LocalError("Observed local signal "+str(signum))
        for sig in (signal.SIGTERM,signal.SIGINT):previous[sig]=signal.signal(sig,interrupted)
        try:obj.execute()
        except BaseException as error:
            obj.report["exception_type"],obj.report["exception"]=type(error).__name__,str(error)
            new(obj.evidence/"LOCAL_EXCEPTION.txt",traceback.format_exc().encode());obj.save()
        finally:
            for sig,handler in previous.items():signal.signal(sig,handler)
            ok=obj.finalize()
        return {"target":name,"status":obj.report["status"],"accepted":ok,
                "result":str(obj.evidence/"LEAN_VERIFICATION.json")}

def main():
    start=time.monotonic_ns();p=argparse.ArgumentParser()
    p.add_argument("action",choices=("prepare","run"))
    p.add_argument("--target",required=True,choices=tuple(SELECTED))
    p.add_argument("--config-sha256",required=True);p.add_argument("--ready-sha256")
    args=p.parse_args();C,CP=configuration(args.target,args.config_sha256)
    if args.action=="prepare":
        need(args.ready_sha256 is None,"Fresh copied-provider preparation takes no prior READY")
        result=prepare(C,CP,args.target)
    else:
        need(args.ready_sha256 is not None,"Explicit copied-provider READY pin required")
        result=run(C,CP,args.target,args.ready_sha256,start)
    print(json.dumps(result,sort_keys=True),flush=True)
    return 0 if args.action=="prepare" or result["accepted"] else 1
if __name__=="__main__":raise SystemExit(main())
