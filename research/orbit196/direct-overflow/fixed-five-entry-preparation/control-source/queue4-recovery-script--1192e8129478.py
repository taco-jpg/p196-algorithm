#!/usr/bin/env python3
"""Publish fixed original evidence from one separately selected fixed-five queue.
This is a disabled copy-only proposal until Root binds the actual original run,
artifact and record identities and reviews its exact immutable Git-blob writes.
Original failed/skipped outcomes remain explicit. This program never executes
archive payloads or writes refs, commits, trees, branches or workflows.
"""
import base64
import hashlib
import io
import json
import os
import re
import signal
import stat
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path, PurePosixPath


REPO="taco-jpg/p196-algorithm"
RUN=JOB=HEAD=ARTIFACT=SIZE=DIGEST=EXPECTED_FILES=ORIGINAL=None
PACKET="research/checkpoints/root972-fixed-five4-evidence-recover1"
CONTROL=PACKET+"/ACTIVATE.json"
WORKFLOW=".github/workflows/research-root972-fixed-five4-evidence-recover1.yml"
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-root972-fixed-five4-evidence-recover1"
BASE_CONTEXT="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five4_v1"
API="https://api.github.com/repos/"+REPO
POST_URL="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"
TOKEN=os.environ["GITHUB_TOKEN"]
DOWNLOAD_CAPTURE={"artifact_api_requests":0,"signed_download_requests":0,"automatic_retry":False}
PUBLICATION_QUEUE=[]
POST_ATTEMPTS=[]
PUBLISHED=[]
PREWRITE_AUTHORIZED=False
LOG_BYTES=0
MAX_LOG_BYTES=65536
PLAN_PIN=json.loads("{\"bytes\":79669,\"sha256\":\"af36ec210e97335267999a3d5466a8be063fc3e1eb7dc592ce63461891bde9e7\",\"git_blob\":\"328b0ab4508716a2b3cf95b4150f001615fc8c0a\"}")
FIXED=json.loads("[{\"index\":1,\"source\":{\"bytes\":19967,\"sha256\":\"5ee5f09292447c54cc8e57b8d75e3965c0361f3b5479de96d7e87ed9cf55619d\",\"git_blob\":\"58c3e67027b8d8d69b2b145c344c428b8ad236c1\"},\"module\":\"P196.Direct196Overflow.COneAOneG42FourConditionalNineCaps\",\"full\":{\"bytes\":12514,\"sha256\":\"b890b684ddba31c80cfc386711ce0998d3865914e5c9e225689d0af39bc34f51\",\"git_blob\":\"adebb91482630829a46d1877fbbe29febc07241f\"},\"imported\":{\"bytes\":888,\"sha256\":\"d2f370bdcf448eb7c994bd3ee97b34f836d4f21673fc5a102c2392ec637c45c6\",\"git_blob\":\"8637485236aa80a72ee372af18b691e203573309\"},\"events\":[5,0,10,5],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/01_58c3e670/SOURCE.lean.txt\",\"pin\":{\"bytes\":19967,\"sha256\":\"5ee5f09292447c54cc8e57b8d75e3965c0361f3b5479de96d7e87ed9cf55619d\",\"git_blob\":\"58c3e67027b8d8d69b2b145c344c428b8ad236c1\"}},\"imported_axiom\":{\"path\":\"inputs/targets/01_58c3e670/IMPORTED.lean.txt\",\"pin\":{\"bytes\":888,\"sha256\":\"d2f370bdcf448eb7c994bd3ee97b34f836d4f21673fc5a102c2392ec637c45c6\",\"git_blob\":\"8637485236aa80a72ee372af18b691e203573309\"}},\"audit\":{\"path\":\"inputs/targets/01_58c3e670/FULL.lean.txt\",\"pin\":{\"bytes\":12514,\"sha256\":\"b890b684ddba31c80cfc386711ce0998d3865914e5c9e225689d0af39bc34f51\",\"git_blob\":\"adebb91482630829a46d1877fbbe29febc07241f\"}},\"plan\":{\"path\":\"inputs/targets/01_58c3e670/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":176859,\"sha256\":\"ebee975a6f540c18f9d751db48fe555e25f858368ef5f31f7c1669cce9b27490\",\"git_blob\":\"edf3dcb33f7f07cc244e1ee8ab2345046fb37cc7\"}},\"peer\":{\"path\":\"inputs/targets/01_58c3e670/SOURCE_PEER.json\",\"pin\":{\"bytes\":3132,\"sha256\":\"b9a7dec1eefd906b5e82ab8e4b25ff854a3f50bb1be55be240747c5a4b1220d9\",\"git_blob\":\"f17385e1d9e0f86ed69ed2c746843dcf2472b1dd\"}},\"spec\":{\"path\":\"inputs/targets/01_58c3e670/TARGET.json\",\"pin\":{\"bytes\":6301,\"sha256\":\"f9289b09433b6a2dd3143f8e216308786a6cb79ab9e2a92c438d9a573a29d50e\",\"git_blob\":\"ccf8ee47ae3393a4681b349f29f71397ea8ff8ee\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneAOneG42FourConditionalNineCaps\",\"enabled\":false,\"activation_authority\":\"ONLY_FUTURE_EXACT_ROOT_SELECTION_AFTER_QUEUE3_OUTCOME_AND_CONTROL_REVIEW\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneAOneG42FourConditionalNineCaps.olean\",\"public_theorem_declarations\":3,\"predicate_declarations\":2,\"literal_declarations\":5,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"edf3dcb33f7f07cc244e1ee8ab2345046fb37cc7\",\"source_review_packet\":\"f17385e1d9e0f86ed69ed2c746843dcf2472b1dd\",\"source_review_report\":\"3f234763cf9505c8d5273486ac0b0b25f97d3d8b\",\"source_review_status\":\"CLOSED_SOURCE_API_ONLY\",\"source_path\":\"P196/Direct196Overflow/COneAOneG42FourConditionalNineCaps.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneAOneG42FourConditionalNineCaps.lean\",\"source_pin\":[19967,\"5ee5f09292447c54cc8e57b8d75e3965c0361f3b5479de96d7e87ed9cf55619d\"],\"source_git_sha1\":\"58c3e67027b8d8d69b2b145c344c428b8ad236c1\",\"source_commands\":[\"#print axioms familyHead\",\"#print axioms recordedBlocks\",\"#print axioms cached_tree_coverage\",\"#print axioms recorded_case\",\"#print axioms actual_four_heads_eighth_ne_nine\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.familyHead\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.recordedBlocks\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.cached_tree_coverage\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.recorded_case\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.actual_four_heads_eighth_ne_nine\"]],\"source_imports\":[\"Lean\",\"P196.Direct196Overflow.BActualFourEighteenFiveHighBlock\",\"P196.Direct196Overflow.ActualPrefixFromTwo\",\"P196.Direct196Overflow.EighthBoundaryTrace\"],\"imported_axiom_path\":\"audits/COneAOneG42FourConditionalNineCapsImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneAOneG42FourConditionalNineCapsImportedAxioms.lean\",\"imported_axiom_pin\":[888,\"d2f370bdcf448eb7c994bd3ee97b34f836d4f21673fc5a102c2392ec637c45c6\"],\"imported_axiom_git_sha1\":\"8637485236aa80a72ee372af18b691e203573309\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneAOneG42FourConditionalNineCaps.familyHead\",\"#print axioms Direct196Overflow.COneAOneG42FourConditionalNineCaps.familyHead\",\"#check Direct196Overflow.COneAOneG42FourConditionalNineCaps.recordedBlocks\",\"#print axioms Direct196Overflow.COneAOneG42FourConditionalNineCaps.recordedBlocks\",\"#check Direct196Overflow.COneAOneG42FourConditionalNineCaps.cached_tree_coverage\",\"#print axioms Direct196Overflow.COneAOneG42FourConditionalNineCaps.cached_tree_coverage\",\"#check Direct196Overflow.COneAOneG42FourConditionalNineCaps.recorded_case\",\"#print axioms Direct196Overflow.COneAOneG42FourConditionalNineCaps.recorded_case\",\"#check Direct196Overflow.COneAOneG42FourConditionalNineCaps.actual_four_heads_eighth_ne_nine\",\"#print axioms Direct196Overflow.COneAOneG42FourConditionalNineCaps.actual_four_heads_eighth_ne_nine\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.familyHead\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.familyHead\"],[\"check\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.recordedBlocks\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.recordedBlocks\"],[\"check\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.cached_tree_coverage\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.cached_tree_coverage\"],[\"check\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.recorded_case\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.recorded_case\"],[\"check\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.actual_four_heads_eighth_ne_nine\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.actual_four_heads_eighth_ne_nine\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneAOneG42FourConditionalNineCaps\"],\"audit_path\":\"audits/COneAOneG42FourConditionalNineCapsFullAudit.lean\",\"audit_relative_path\":\"audits/COneAOneG42FourConditionalNineCapsFullAudit.lean\",\"audit_pin\":[12514,\"b890b684ddba31c80cfc386711ce0998d3865914e5c9e225689d0af39bc34f51\"],\"audit_git_sha1\":\"adebb91482630829a46d1877fbbe29febc07241f\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneAOneG42FourConditionalNineCaps.familyHead\",\"#print axioms Direct196Overflow.COneAOneG42FourConditionalNineCaps.recordedBlocks\",\"#print axioms Direct196Overflow.COneAOneG42FourConditionalNineCaps.cached_tree_coverage\",\"#print axioms Direct196Overflow.COneAOneG42FourConditionalNineCaps.recorded_case\",\"#print axioms Direct196Overflow.COneAOneG42FourConditionalNineCaps.actual_four_heads_eighth_ne_nine\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.familyHead\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.recordedBlocks\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.cached_tree_coverage\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.recorded_case\"],[\"axioms\",\"Direct196Overflow.COneAOneG42FourConditionalNineCaps.actual_four_heads_eighth_ne_nine\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneAOneG42FourConditionalNineCaps\"],\"ordered_native_events\":[5,0,10,5],\"dependencies\":[],\"automatic_retry\":false}},{\"index\":2,\"source\":{\"bytes\":11611,\"sha256\":\"2d9a45dfb492034d65be4f4ae6262effd6904ed7b31559f34ab81004129c6555\",\"git_blob\":\"f9f5620e824293c164cfd44d2a981e62059ddefd\"},\"module\":\"P196.Direct196Overflow.BTwoCompleteEighthCaps\",\"full\":{\"bytes\":2609,\"sha256\":\"c12809682c7f84d6898bd316e7a7a511875ae58be1d2ea0b5033ea19fef6b1aa\",\"git_blob\":\"512dbf8e5666bafc8869aad338ec33867c3d0bd0\"},\"imported\":{\"bytes\":1049,\"sha256\":\"07a811fb4f51d7927379cdf10aad2439c8be5604122fb2de7759e539bdf205a9\",\"git_blob\":\"f36114a6045534131262f7b410462de5f0230a6b\"},\"events\":[6,0,12,6],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/02_f9f5620e/SOURCE.lean.txt\",\"pin\":{\"bytes\":11611,\"sha256\":\"2d9a45dfb492034d65be4f4ae6262effd6904ed7b31559f34ab81004129c6555\",\"git_blob\":\"f9f5620e824293c164cfd44d2a981e62059ddefd\"}},\"imported_axiom\":{\"path\":\"inputs/targets/02_f9f5620e/IMPORTED.lean.txt\",\"pin\":{\"bytes\":1049,\"sha256\":\"07a811fb4f51d7927379cdf10aad2439c8be5604122fb2de7759e539bdf205a9\",\"git_blob\":\"f36114a6045534131262f7b410462de5f0230a6b\"}},\"audit\":{\"path\":\"inputs/targets/02_f9f5620e/FULL.lean.txt\",\"pin\":{\"bytes\":2609,\"sha256\":\"c12809682c7f84d6898bd316e7a7a511875ae58be1d2ea0b5033ea19fef6b1aa\",\"git_blob\":\"512dbf8e5666bafc8869aad338ec33867c3d0bd0\"}},\"plan\":{\"path\":\"inputs/targets/02_f9f5620e/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":143128,\"sha256\":\"af1bf3cfe7fcaa0d9834bb37c54f481a9315d11a3546f215f7dd76e926a5303e\",\"git_blob\":\"0eccdd1e90b38d32d7b0e586ec23ed7324df7d36\"}},\"peer\":{\"path\":\"inputs/targets/02_f9f5620e/SOURCE_PEER.json\",\"pin\":{\"bytes\":2517,\"sha256\":\"705d52e30c16080f7e8fa199f2d519f6edf5ad7121a4db06645ae5109e6caae8\",\"git_blob\":\"9e04649e585c90ac0a67588abe03c6abb9bec56f\"}},\"spec\":{\"path\":\"inputs/targets/02_f9f5620e/TARGET.json\",\"pin\":{\"bytes\":6987,\"sha256\":\"690d6292789d2873899de3a9376bf628c1853bf0946812d21c6f914dcaf16e25\",\"git_blob\":\"519cca5b3ee34888d31498ff3d42ceea3f58a4b2\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.BTwoCompleteEighthCaps\",\"enabled\":false,\"activation_authority\":\"ONLY_FUTURE_EXACT_ROOT_SELECTION_AFTER_QUEUE3_OUTCOME_AND_CONTROL_REVIEW\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/BTwoCompleteEighthCaps.olean\",\"public_theorem_declarations\":4,\"predicate_declarations\":2,\"literal_declarations\":6,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"0eccdd1e90b38d32d7b0e586ec23ed7324df7d36\",\"source_review_packet\":\"9e04649e585c90ac0a67588abe03c6abb9bec56f\",\"source_review_report\":\"d85083daedd57d2e1e7ad4a6419be62326001127\",\"source_review_status\":\"PASS_SOURCE_API_REVIEW_ONLY\",\"source_path\":\"P196/Direct196Overflow/BTwoCompleteEighthCaps.lean\",\"source_relative_path\":\"P196/Direct196Overflow/BTwoCompleteEighthCaps.lean\",\"source_pin\":[11611,\"2d9a45dfb492034d65be4f4ae6262effd6904ed7b31559f34ab81004129c6555\"],\"source_git_sha1\":\"f9f5620e824293c164cfd44d2a981e62059ddefd\",\"source_commands\":[\"#print axioms firstCandidates\",\"#print axioms forbiddenBlocks\",\"#print axioms cached_raw_rows\",\"#print axioms recorded_blocks_empty\",\"#print axioms actual_fourteen_eleven_seventeen_four_twelve_impossible\",\"#print axioms actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.firstCandidates\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.forbiddenBlocks\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.cached_raw_rows\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.recorded_blocks_empty\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_four_twelve_impossible\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible\"]],\"source_imports\":[\"Lean\",\"P196.Direct196Overflow.BActualFourEighteenFiveHighBlock\",\"P196.Direct196Overflow.EighthBoundaryTrace\"],\"imported_axiom_path\":\"audits/BTwoCompleteEighthCapsImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/BTwoCompleteEighthCapsImportedAxioms.lean\",\"imported_axiom_pin\":[1049,\"07a811fb4f51d7927379cdf10aad2439c8be5604122fb2de7759e539bdf205a9\"],\"imported_axiom_git_sha1\":\"f36114a6045534131262f7b410462de5f0230a6b\",\"imported_axiom_commands\":[\"#check Direct196Overflow.BTwoCompleteEighthCaps.firstCandidates\",\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.firstCandidates\",\"#check Direct196Overflow.BTwoCompleteEighthCaps.forbiddenBlocks\",\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.forbiddenBlocks\",\"#check Direct196Overflow.BTwoCompleteEighthCaps.cached_raw_rows\",\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.cached_raw_rows\",\"#check Direct196Overflow.BTwoCompleteEighthCaps.recorded_blocks_empty\",\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.recorded_blocks_empty\",\"#check Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_four_twelve_impossible\",\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_four_twelve_impossible\",\"#check Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible\",\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.BTwoCompleteEighthCaps.firstCandidates\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.firstCandidates\"],[\"check\",\"Direct196Overflow.BTwoCompleteEighthCaps.forbiddenBlocks\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.forbiddenBlocks\"],[\"check\",\"Direct196Overflow.BTwoCompleteEighthCaps.cached_raw_rows\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.cached_raw_rows\"],[\"check\",\"Direct196Overflow.BTwoCompleteEighthCaps.recorded_blocks_empty\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.recorded_blocks_empty\"],[\"check\",\"Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_four_twelve_impossible\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_four_twelve_impossible\"],[\"check\",\"Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.BTwoCompleteEighthCaps\"],\"audit_path\":\"audits/BTwoCompleteEighthCapsFullAudit.lean\",\"audit_relative_path\":\"audits/BTwoCompleteEighthCapsFullAudit.lean\",\"audit_pin\":[2609,\"c12809682c7f84d6898bd316e7a7a511875ae58be1d2ea0b5033ea19fef6b1aa\"],\"audit_git_sha1\":\"512dbf8e5666bafc8869aad338ec33867c3d0bd0\",\"audit_commands\":[\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.firstCandidates\",\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.forbiddenBlocks\",\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.cached_raw_rows\",\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.recorded_blocks_empty\",\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_four_twelve_impossible\",\"#print axioms Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.firstCandidates\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.forbiddenBlocks\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.cached_raw_rows\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.recorded_blocks_empty\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_four_twelve_impossible\"],[\"axioms\",\"Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible\"]],\"audit_imports\":[\"P196.Direct196Overflow.BTwoCompleteEighthCaps\"],\"ordered_native_events\":[6,0,12,6],\"dependencies\":[],\"automatic_retry\":false}},{\"index\":3,\"source\":{\"bytes\":10947,\"sha256\":\"934e2c20635b96bf6839783249e5f27c3d6b2b65d2ac5dce5442a1c58af43c67\",\"git_blob\":\"aaa7ab06133679fb256099f5fc4a21eb1324c5bd\"},\"module\":\"P196.Direct196Overflow.COneAOneG47FirstLiveEighth\",\"full\":{\"bytes\":541,\"sha256\":\"8c9ecdb8c7dede338296f8f1a81f859e817ef3b742151f09df75a6b36b8fc26e\",\"git_blob\":\"93fd88a4a22ad5b01a0ab30c469aaed438d29233\"},\"imported\":{\"bytes\":232,\"sha256\":\"98a06db2860e93c40d64fa017737fb7871ddedb07ffa1e5c73bc932d35721906\",\"git_blob\":\"baccc76674e51c9938dcddcbba128852d6c93f96\"},\"events\":[1,0,2,1],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/03_aaa7ab06/SOURCE.lean.txt\",\"pin\":{\"bytes\":10947,\"sha256\":\"934e2c20635b96bf6839783249e5f27c3d6b2b65d2ac5dce5442a1c58af43c67\",\"git_blob\":\"aaa7ab06133679fb256099f5fc4a21eb1324c5bd\"}},\"imported_axiom\":{\"path\":\"inputs/targets/03_aaa7ab06/IMPORTED.lean.txt\",\"pin\":{\"bytes\":232,\"sha256\":\"98a06db2860e93c40d64fa017737fb7871ddedb07ffa1e5c73bc932d35721906\",\"git_blob\":\"baccc76674e51c9938dcddcbba128852d6c93f96\"}},\"audit\":{\"path\":\"inputs/targets/03_aaa7ab06/FULL.lean.txt\",\"pin\":{\"bytes\":541,\"sha256\":\"8c9ecdb8c7dede338296f8f1a81f859e817ef3b742151f09df75a6b36b8fc26e\",\"git_blob\":\"93fd88a4a22ad5b01a0ab30c469aaed438d29233\"}},\"plan\":{\"path\":\"inputs/targets/03_aaa7ab06/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":134157,\"sha256\":\"b52f8556a84b2e37a87b07568a202945db3afba9cbc539b22d8239aa703a6d39\",\"git_blob\":\"75b15fa7f032e10320ffbf839b9a851dba5cf810\"}},\"peer\":{\"path\":\"inputs/targets/03_aaa7ab06/SOURCE_PEER.json\",\"pin\":{\"bytes\":2272,\"sha256\":\"3f25812bd94f8d02d9138c1fdc576c52e2f57b439a14464484a16934dec2eecc\",\"git_blob\":\"a231bada3830c0502a3b345b04b0cd29cf808a24\"}},\"spec\":{\"path\":\"inputs/targets/03_aaa7ab06/TARGET.json\",\"pin\":{\"bytes\":3224,\"sha256\":\"df33c2ab8f67abcddb85f0938fa1315533527d299414dbbe6c1c7910ec99c472\",\"git_blob\":\"ff968970b037b300e69594758c9f0d4424c13151\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneAOneG47FirstLiveEighth\",\"enabled\":false,\"activation_authority\":\"ONLY_FUTURE_EXACT_ROOT_SELECTION_AFTER_QUEUE3_OUTCOME_AND_CONTROL_REVIEW\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneAOneG47FirstLiveEighth.olean\",\"public_theorem_declarations\":1,\"predicate_declarations\":0,\"literal_declarations\":1,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"75b15fa7f032e10320ffbf839b9a851dba5cf810\",\"source_review_packet\":\"a231bada3830c0502a3b345b04b0cd29cf808a24\",\"source_review_report\":\"0b9ca0d722614be5af12c293db7b4d5155d3b116\",\"source_review_status\":\"CLOSED_SOURCE_API_ONLY\",\"source_path\":\"P196/Direct196Overflow/COneAOneG47FirstLiveEighth.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneAOneG47FirstLiveEighth.lean\",\"source_pin\":[10947,\"934e2c20635b96bf6839783249e5f27c3d6b2b65d2ac5dce5442a1c58af43c67\"],\"source_git_sha1\":\"aaa7ab06133679fb256099f5fc4a21eb1324c5bd\",\"source_commands\":[\"#print axioms actual_first_live_eighth_ne_one\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG47FirstLiveEighth.actual_first_live_eighth_ne_one\"]],\"source_imports\":[\"Lean\",\"P196.Direct196Overflow.ZeroGapASecondActual\",\"P196.Direct196Overflow.ActualPrefixFromTwo\"],\"imported_axiom_path\":\"audits/COneAOneG47FirstLiveEighthImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneAOneG47FirstLiveEighthImportedAxioms.lean\",\"imported_axiom_pin\":[232,\"98a06db2860e93c40d64fa017737fb7871ddedb07ffa1e5c73bc932d35721906\"],\"imported_axiom_git_sha1\":\"baccc76674e51c9938dcddcbba128852d6c93f96\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneAOneG47FirstLiveEighth.actual_first_live_eighth_ne_one\",\"#print axioms Direct196Overflow.COneAOneG47FirstLiveEighth.actual_first_live_eighth_ne_one\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneAOneG47FirstLiveEighth.actual_first_live_eighth_ne_one\"],[\"axioms\",\"Direct196Overflow.COneAOneG47FirstLiveEighth.actual_first_live_eighth_ne_one\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneAOneG47FirstLiveEighth\"],\"audit_path\":\"audits/COneAOneG47FirstLiveEighthFullAudit.lean\",\"audit_relative_path\":\"audits/COneAOneG47FirstLiveEighthFullAudit.lean\",\"audit_pin\":[541,\"8c9ecdb8c7dede338296f8f1a81f859e817ef3b742151f09df75a6b36b8fc26e\"],\"audit_git_sha1\":\"93fd88a4a22ad5b01a0ab30c469aaed438d29233\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneAOneG47FirstLiveEighth.actual_first_live_eighth_ne_one\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG47FirstLiveEighth.actual_first_live_eighth_ne_one\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneAOneG47FirstLiveEighth\"],\"ordered_native_events\":[1,0,2,1],\"dependencies\":[],\"automatic_retry\":false}},{\"index\":4,\"source\":{\"bytes\":13631,\"sha256\":\"d5c0e1b0dab9fed06ce7f8a83e14c8b036c1b59979978041577d84f9a5189741\",\"git_blob\":\"16422e69f0822a7499c2984e4151aedc07a31d27\"},\"module\":\"P196.Direct196Overflow.COneAOneG47LastHeadNine\",\"full\":{\"bytes\":602,\"sha256\":\"3962669b51fb78934c7b285cf55744103a9457cc5403f894e22cd7f50a4933c6\",\"git_blob\":\"6aef007fa780cf42f533d056639c3c625109f907\"},\"imported\":{\"bytes\":241,\"sha256\":\"c44cb53e4f02be3cd6c7f2c2463116ba8076f147c2dec07e1255fddb6bafe940\",\"git_blob\":\"012ed3f6fa6d70a2dcc1994a09ce1c0b73b4c27c\"},\"events\":[1,0,2,1],\"queue_dependencies\":[\"aaa7ab06133679fb256099f5fc4a21eb1324c5bd\"],\"files\":{\"source\":{\"path\":\"inputs/targets/04_16422e69/SOURCE.lean.txt\",\"pin\":{\"bytes\":13631,\"sha256\":\"d5c0e1b0dab9fed06ce7f8a83e14c8b036c1b59979978041577d84f9a5189741\",\"git_blob\":\"16422e69f0822a7499c2984e4151aedc07a31d27\"}},\"imported_axiom\":{\"path\":\"inputs/targets/04_16422e69/IMPORTED.lean.txt\",\"pin\":{\"bytes\":241,\"sha256\":\"c44cb53e4f02be3cd6c7f2c2463116ba8076f147c2dec07e1255fddb6bafe940\",\"git_blob\":\"012ed3f6fa6d70a2dcc1994a09ce1c0b73b4c27c\"}},\"audit\":{\"path\":\"inputs/targets/04_16422e69/FULL.lean.txt\",\"pin\":{\"bytes\":602,\"sha256\":\"3962669b51fb78934c7b285cf55744103a9457cc5403f894e22cd7f50a4933c6\",\"git_blob\":\"6aef007fa780cf42f533d056639c3c625109f907\"}},\"plan\":{\"path\":\"inputs/targets/04_16422e69/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":137597,\"sha256\":\"92e20d893e7ba80ec2c433f43155caeb0fbc8cf91d98f753de7f50477c1540ba\",\"git_blob\":\"604233509da348b1d14bf2cc2f049cd4db436b75\"}},\"peer\":{\"path\":\"inputs/targets/04_16422e69/SOURCE_PEER.json\",\"pin\":{\"bytes\":3666,\"sha256\":\"f385cc110557b4f22e5ef3524f41904868e549725dcf0beb2efcf4755c6a8949\",\"git_blob\":\"bcb0e4445e48eeaa5556eb3285126e03a0e051e4\"}},\"spec\":{\"path\":\"inputs/targets/04_16422e69/TARGET.json\",\"pin\":{\"bytes\":3383,\"sha256\":\"bb5966a13e5d57673247a5f01c1d654993768a377ded687f00d116a4f9a1bbc9\",\"git_blob\":\"a0d8a8d75dc9fa77a3f4c0e232028edcdbca7c6c\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneAOneG47LastHeadNine\",\"enabled\":false,\"activation_authority\":\"ONLY_FUTURE_EXACT_ROOT_SELECTION_AFTER_QUEUE3_OUTCOME_AND_CONTROL_REVIEW\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneAOneG47LastHeadNine.olean\",\"public_theorem_declarations\":1,\"predicate_declarations\":0,\"literal_declarations\":1,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"604233509da348b1d14bf2cc2f049cd4db436b75\",\"source_review_packet\":\"bcb0e4445e48eeaa5556eb3285126e03a0e051e4\",\"source_review_report\":\"23e9b04c5e7b7ee5a3e4934eb9504eac4afcd3e0\",\"source_review_status\":\"CLOSED_SOURCE_API_REVIEW\",\"source_path\":\"P196/Direct196Overflow/COneAOneG47LastHeadNine.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneAOneG47LastHeadNine.lean\",\"source_pin\":[13631,\"d5c0e1b0dab9fed06ce7f8a83e14c8b036c1b59979978041577d84f9a5189741\"],\"source_git_sha1\":\"16422e69f0822a7499c2984e4151aedc07a31d27\",\"source_commands\":[\"#print axioms actual_last_live_eighth_ninth_impossible\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG47LastHeadNine.actual_last_live_eighth_ninth_impossible\"]],\"source_imports\":[\"P196.Direct196Overflow.COneAOneG47FirstLiveEighth\",\"P196.Direct196Overflow.EighthBoundaryLift\"],\"imported_axiom_path\":\"audits/COneAOneG47LastHeadNineImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneAOneG47LastHeadNineImportedAxioms.lean\",\"imported_axiom_pin\":[241,\"c44cb53e4f02be3cd6c7f2c2463116ba8076f147c2dec07e1255fddb6bafe940\"],\"imported_axiom_git_sha1\":\"012ed3f6fa6d70a2dcc1994a09ce1c0b73b4c27c\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneAOneG47LastHeadNine.actual_last_live_eighth_ninth_impossible\",\"#print axioms Direct196Overflow.COneAOneG47LastHeadNine.actual_last_live_eighth_ninth_impossible\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneAOneG47LastHeadNine.actual_last_live_eighth_ninth_impossible\"],[\"axioms\",\"Direct196Overflow.COneAOneG47LastHeadNine.actual_last_live_eighth_ninth_impossible\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneAOneG47LastHeadNine\"],\"audit_path\":\"audits/COneAOneG47LastHeadNineFullAudit.lean\",\"audit_relative_path\":\"audits/COneAOneG47LastHeadNineFullAudit.lean\",\"audit_pin\":[602,\"3962669b51fb78934c7b285cf55744103a9457cc5403f894e22cd7f50a4933c6\"],\"audit_git_sha1\":\"6aef007fa780cf42f533d056639c3c625109f907\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneAOneG47LastHeadNine.actual_last_live_eighth_ninth_impossible\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG47LastHeadNine.actual_last_live_eighth_ninth_impossible\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneAOneG47LastHeadNine\"],\"ordered_native_events\":[1,0,2,1],\"dependencies\":[{\"module\":\"P196.Direct196Overflow.COneAOneG47FirstLiveEighth\",\"source\":\"aaa7ab06133679fb256099f5fc4a21eb1324c5bd\"}],\"automatic_retry\":false}},{\"index\":5,\"source\":{\"bytes\":10279,\"sha256\":\"e89a4458d093e08f20dee5ee21710429b28304198b2c7b729224812e9154d0ea\",\"git_blob\":\"e4d955538e00b1e4865aab7ea369b4d3a8fc05b7\"},\"module\":\"P196.Direct196Overflow.COneAOneG42LowKBound\",\"full\":{\"bytes\":781,\"sha256\":\"7ed98476c1aca6f097b7ff0baa8380125cb6fd490373802c8d5f44439cc20d97\",\"git_blob\":\"455bafaf92951fdbd8c2b164f5d1648b771b592c\"},\"imported\":{\"bytes\":319,\"sha256\":\"93f4cf5ce1f4541735bc9c56f12d5e25a909c3e6fbea50ce28ef784eb2759ce0\",\"git_blob\":\"625e0789fcdb13928bff30abef84f1ddf94aa0a3\"},\"events\":[2,0,4,2],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/05_e4d95553/SOURCE.lean.txt\",\"pin\":{\"bytes\":10279,\"sha256\":\"e89a4458d093e08f20dee5ee21710429b28304198b2c7b729224812e9154d0ea\",\"git_blob\":\"e4d955538e00b1e4865aab7ea369b4d3a8fc05b7\"}},\"imported_axiom\":{\"path\":\"inputs/targets/05_e4d95553/IMPORTED.lean.txt\",\"pin\":{\"bytes\":319,\"sha256\":\"93f4cf5ce1f4541735bc9c56f12d5e25a909c3e6fbea50ce28ef784eb2759ce0\",\"git_blob\":\"625e0789fcdb13928bff30abef84f1ddf94aa0a3\"}},\"audit\":{\"path\":\"inputs/targets/05_e4d95553/FULL.lean.txt\",\"pin\":{\"bytes\":781,\"sha256\":\"7ed98476c1aca6f097b7ff0baa8380125cb6fd490373802c8d5f44439cc20d97\",\"git_blob\":\"455bafaf92951fdbd8c2b164f5d1648b771b592c\"}},\"plan\":{\"path\":\"inputs/targets/05_e4d95553/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":139144,\"sha256\":\"7804da658a23710231263b6ba0fe279c190482955203d0f5333612d5fa956d97\",\"git_blob\":\"d0cd1fe9710f2b18b26699f606ffbe18736f239a\"}},\"peer\":{\"path\":\"inputs/targets/05_e4d95553/SOURCE_PEER.json\",\"pin\":{\"bytes\":3011,\"sha256\":\"839f140bc618843bd519995fb3d3accfb7fd059a173208274363209daaca7318\",\"git_blob\":\"d7aee55d6280f4216c818845583335bd26d7bed9\"}},\"spec\":{\"path\":\"inputs/targets/05_e4d95553/TARGET.json\",\"pin\":{\"bytes\":3692,\"sha256\":\"d7eb68d7b42cc1dac3992a368713adcf394902138c3ebd627f630de6d7a87cb7\",\"git_blob\":\"7e8093d3c90b5a0e5b4767871f14ada8e1a844f5\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneAOneG42LowKBound\",\"enabled\":false,\"activation_authority\":\"ONLY_FUTURE_EXACT_ROOT_SELECTION_AFTER_QUEUE3_OUTCOME_AND_CONTROL_REVIEW\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneAOneG42LowKBound.olean\",\"public_theorem_declarations\":1,\"predicate_declarations\":1,\"literal_declarations\":2,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"d0cd1fe9710f2b18b26699f606ffbe18736f239a\",\"source_review_packet\":\"d7aee55d6280f4216c818845583335bd26d7bed9\",\"source_review_report\":\"f5b6b637201750da875236153d693e261c21d07b\",\"source_review_status\":\"PASS_SOURCE_API_REVIEW\",\"source_path\":\"P196/Direct196Overflow/COneAOneG42LowKBound.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneAOneG42LowKBound.lean\",\"source_pin\":[10279,\"e89a4458d093e08f20dee5ee21710429b28304198b2c7b729224812e9154d0ea\"],\"source_git_sha1\":\"e4d955538e00b1e4865aab7ea369b4d3a8fc05b7\",\"source_commands\":[\"#print axioms LowKHead\",\"#print axioms actual_low_k_eighth_bound\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG42LowKBound.LowKHead\"],[\"axioms\",\"Direct196Overflow.COneAOneG42LowKBound.actual_low_k_eighth_bound\"]],\"source_imports\":[\"Lean\",\"P196.Direct196Overflow.ZeroGapASecondActual\",\"P196.Direct196Overflow.ActualPrefixFromTwo\",\"P196.Direct196Overflow.EighthBoundaryLift\"],\"imported_axiom_path\":\"audits/COneAOneG42LowKBoundImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneAOneG42LowKBoundImportedAxioms.lean\",\"imported_axiom_pin\":[319,\"93f4cf5ce1f4541735bc9c56f12d5e25a909c3e6fbea50ce28ef784eb2759ce0\"],\"imported_axiom_git_sha1\":\"625e0789fcdb13928bff30abef84f1ddf94aa0a3\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneAOneG42LowKBound.LowKHead\",\"#print axioms Direct196Overflow.COneAOneG42LowKBound.LowKHead\",\"#check Direct196Overflow.COneAOneG42LowKBound.actual_low_k_eighth_bound\",\"#print axioms Direct196Overflow.COneAOneG42LowKBound.actual_low_k_eighth_bound\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneAOneG42LowKBound.LowKHead\"],[\"axioms\",\"Direct196Overflow.COneAOneG42LowKBound.LowKHead\"],[\"check\",\"Direct196Overflow.COneAOneG42LowKBound.actual_low_k_eighth_bound\"],[\"axioms\",\"Direct196Overflow.COneAOneG42LowKBound.actual_low_k_eighth_bound\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneAOneG42LowKBound\"],\"audit_path\":\"audits/COneAOneG42LowKBoundFullAudit.lean\",\"audit_relative_path\":\"audits/COneAOneG42LowKBoundFullAudit.lean\",\"audit_pin\":[781,\"7ed98476c1aca6f097b7ff0baa8380125cb6fd490373802c8d5f44439cc20d97\"],\"audit_git_sha1\":\"455bafaf92951fdbd8c2b164f5d1648b771b592c\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneAOneG42LowKBound.LowKHead\",\"#print axioms Direct196Overflow.COneAOneG42LowKBound.actual_low_k_eighth_bound\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG42LowKBound.LowKHead\"],[\"axioms\",\"Direct196Overflow.COneAOneG42LowKBound.actual_low_k_eighth_bound\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneAOneG42LowKBound\"],\"ordered_native_events\":[2,0,4,2],\"dependencies\":[],\"automatic_retry\":false}}]")
STAGES=["compile","default_replay","imported_axiom_audit","full_literal_audit"]
NATIVE_PATHS=json.loads("{\"adapter\":\"controls/queue_runner.py\",\"config\":\"CONFIG.local.json\",\"guard\":\"inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json\",\"input_map\":\"@OUT/INPUT_MAP.json\",\"policy\":\"controls/queue_policy.py\",\"authority\":\"controls/queue_authority.py\",\"finalizer\":\"controls/queue_finalizer.py\",\"selection\":\"inputs/QUEUE_SELECTION.json\",\"provider_plan\":\"inputs/PROVIDER_PLAN.json\"}")
KNOWN_NATIVE_CODE=json.loads("{\"adapter\":{\"bytes\":63328,\"sha256\":\"5647ee941cd1a3d3e0e406dcf9429caf521f6d9580c59e1d4ddded4b1692223e\",\"git_blob\":\"dbc104706e091b2a9d876a1d609a5960c7a6d5ba\"},\"config\":{\"bytes\":234283,\"sha256\":\"0007e85f855d9c1798111dd9a5a122fa3f1f87aac0d9290b412c0ca7327999aa\",\"git_blob\":\"b369b4055c233a71176d2137375b8d1084187f77\"},\"guard\":{\"bytes\":189671,\"sha256\":\"11b035107cd4556b37c73b18f5a2816e5c71757c71eb375bf25ddfcf43a816a0\",\"git_blob\":\"0b8fa816c4f53b1b6f70f9a974295a876c1e9587\"},\"input_map\":{\"bytes\":141639,\"sha256\":\"4df9089f15e3d2a79d808d426d2b30eeabb6d46d98bac87fa9a0da5bd8a4abd0\",\"git_blob\":\"d040ef4e792c34ea7d51fd52b188c57b2ff8b937\"},\"policy\":{\"bytes\":8379,\"sha256\":\"c64bc34d4cccc8930fa9e31869e1f163a5e38a7dd4a6a4d97cacb80b1e37daac\",\"git_blob\":\"5da9d33d80d8eaf6752ea6f10d77f97e4df790ad\"},\"authority\":{\"bytes\":31231,\"sha256\":\"eed613f1f187eaf4432cbb69b10d4269fa1a97192c8293534e72e84b3af56d81\",\"git_blob\":\"19cb984efa0fe22ebaddbf789d8f11df3366c5cf\"},\"finalizer\":{\"bytes\":3879,\"sha256\":\"aaeb90e916e6e47c80aa99b497cd9bcd208b503b8e73ad824652dc36820ad596\",\"git_blob\":\"f28363b67afe6a9397847827b40d51f552a7edb8\"},\"selection\":{\"bytes\":56378,\"sha256\":\"2e70cdcd975297b4ac786b651b9418984a1a9fb9ae33526301612960b93adec1\",\"git_blob\":\"3be75eebd3c78b8590e690320a139ddbc04cea7d\"},\"provider_plan\":{\"bytes\":221924,\"sha256\":\"43307f0dc46ad8c6fea207ff1738ca64a982767e04df863c03bc51de2ea0c43c\",\"git_blob\":\"17f1f32ea75fb112da4fb1bc8c6460177de32bb5\"}}")
NATIVE_PROFILE=json.loads("{\"workflow\":\".github/workflows/research-root972-fixed-five-queue4-once.yml\",\"packet\":\"research/checkpoints/root972-fixed-five-queue4-once\",\"output_prefix\":\"p196-root972-fixed-five-queue4-once-\",\"original_counts\":[14,8,18],\"additional_transport_count\":10,\"qualification\":\"Original queue4 evidence layout, all50 mandatory preflights and frozen controls. Exact original partial outcomes retained.\"}")
ORIGINAL_PREFLIGHTS=json.loads("[{\"directory\":\"pure_original_preflight\",\"count\":14},{\"directory\":\"pure_donor_preflight\",\"count\":8},{\"directory\":\"pure_fixed_queue_preflight\",\"count\":18},{\"directory\":\"pure_staged_transport_preflight\",\"count\":10}]")
WRITE_POLICY=json.loads("{\"repository\":\"taco-jpg/p196-algorithm\",\"method\":\"POST\",\"endpoint\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs\",\"encoding\":\"base64\",\"maximum_original_roles\":98,\"maximum_post_attempts_including_manifest\":99,\"deduplicate_identical_raw_bytes\":true,\"manifest_last\":true,\"all_original_members_verified_before_first_post\":true,\"whole_git_blob_readback_after_each_post\":true,\"automatic_retry\":false,\"unknown_outcome\":\"STOP_NO_RETRY_PRESERVE_ATTEMPT\",\"other_git_writes\":0,\"object_qualification\":\"PUBLISH_ONLY_ORIGINAL_FOUR_GATE_ACCEPTED_OBJECTS_QUALIFIED_BY_THE_ORIGINAL_QUEUE_AND_EXACT_PROMOTION\"}")
LIMITS=json.loads("{\"archive_entries\":1024,\"archive_total_raw_bytes\":134217728,\"member_raw_bytes\":16777216,\"member_path_bytes\":1024,\"publication_manifest_bytes\":1048576,\"total_selected_original_bytes\":33554432,\"post_response_bytes\":65536,\"controlled_terminal_bytes\":65536}")
IO_POLICY=json.loads("{\"git_blob_posts_maximum\":99,\"other_git_writes\":0,\"original_artifact_download_requests\":0,\"wrapper_artifact_download_requests\":1,\"job_log_requests\":0,\"compiler_calls\":0,\"provider_calls\":0,\"runtime_calls\":0,\"test_calls\":0,\"target_calls\":0,\"automatic_retry\":false}")
RECOVERY=json.loads("{\"schema\":\"P196_ROOT972_ORIGINAL_CAPTURE_WRAPPER_V1\",\"run\":53048793945,\"job\":164265838633,\"head\":\"d9bb790e587382ab56410b97e3cf18e95fa59ee5\",\"run_attempt\":1,\"conclusion\":\"failure\",\"artifact\":18364296483,\"bytes\":20028753,\"sha256\":\"bb4f7985f8c3e86585d2e6a205d580d743a6af7f28f6601ca006ba4b977e9fb9\",\"file_count\":118,\"prefix\":\"p196-root972-fixed-five4-evidence-publish1/\",\"original_zip\":\"archive/FIXED_FIVE_VERIFIED_ORIGINAL.zip\",\"failure_file\":\"PUBLICATION_FAILURE.json\",\"failure\":{\"bytes\":1127,\"sha256\":\"291ebbad206824d8038df4596a7e9bc838101a107fcc57573dda11cd2cafcfef\",\"git_blob\":\"6fec3e973aa5ff11cdc9d3f7194e1026b6a6b8fb\"},\"original_log\":{\"bytes\":10271,\"sha256\":\"c70feb1a7ec3af13a41659cb28afb313e38533921eb2a08094b5ecd4a7a82e3a\",\"git_blob\":\"cd6046c14542ed2d5f6ff15c7a82b355a7675a4a\"},\"metadata\":{\"PUBLISH.py\":{\"bytes\":97204,\"sha256\":\"5c74806d4aa68c2c12df8dde976764501d7fa722113a84301f11ee1905f27500\",\"git_blob\":\"bc30f2348e3599f65d55313ee8677e79bfc29759\"},\"PLAN.json\":{\"bytes\":76667,\"sha256\":\"6ea5310876d26106ebff7c7cc24f57df506c5d09d3ecd62921a65bca2ace6ee0\",\"git_blob\":\"64d23db78e468b1d6ce81398bffd7ae8294a1bfd\"},\"WORKFLOW.yml\":{\"bytes\":3813,\"sha256\":\"a95f29c2eb9c3663a7552af17fb5a65f77b7ba466b9cb7eed05c0587f7461490\",\"git_blob\":\"1501539d5d7a484f7dfa1084c65df901e20a7b3a\"},\"ACTIVATE.json\":{\"bytes\":2361,\"sha256\":\"4042a3abe614193b125c8404d592c318abfccfde99231c1a0792c07371d19347\",\"git_blob\":\"db5920bcb5b3b26ee7ac21b4c9e402135ac6b363\"},\"PEER.json\":{\"bytes\":8046,\"sha256\":\"81cb3d40791202cf2639e47246b7d12a1e3069658d6533f6d58359f57e5aac50\",\"git_blob\":\"654772bddc285e4fc76fd5b54552e554250e7f63\"}},\"original_archive_requests_by_capture\":1,\"capture_post_attempts\":0,\"capture_verified_blob_count\":0}")

def need(value,message):
    if not value: raise RuntimeError(message)


def serial(value):
    return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode("utf-8")


def pin(data):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
            "bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None


def request(path,maximum=2097152):
    need(path.startswith("/") and not path.startswith("//"),"Repository-relative API path required")
    headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
             "X-GitHub-Api-Version":"2022-11-28"}
    req=urllib.request.Request(API+path,headers=headers,method="GET")
    with urllib.request.build_opener(NoRedirect).open(req,timeout=180) as response:
        data=response.read(maximum+1)
    need(len(data)<=maximum,"Repository response bound exceeded")
    return data


def api(path,maximum=2097152): return json.loads(request(path,maximum))


def file_at(path,rev):
    value=api("/contents/"+urllib.parse.quote(path,safe="/")+"?ref="+rev)
    need(value["type"]=="file" and value["encoding"]=="base64","Expected exact control file")
    raw=base64.b64decode(value["content"])
    need(pin(raw)["git_blob"]==value["sha"],"Control byte identity differs")
    return raw,value["sha"]


def read_blob(expected):
    value=api("/git/blobs/"+expected["git_blob"],2*expected["bytes"]+4096)
    need(value["sha"]==expected["git_blob"] and value["size"]==expected["bytes"] and value["encoding"]=="base64","Stored blob envelope differs")
    raw=base64.b64decode("".join(value["content"].split()),validate=True)
    need(pin(raw)==expected,"Stored blob bytes differ")
    return raw


def download():
    """Recover the already captured original ZIP from one exact wrapper; no original ZIP request."""
    capture=RECOVERY
    reference=json.loads(read_blob(capture["failure"]))
    need(reference["original_artifact"]==ORIGINAL and reference["post_attempts"]==0 and
         reference["verified_blob_count"]==0 and reference["original_archive_preserved"] is True and
         reference["original_artifact_requests"]==1 and reference["wrapper_artifact_requests"]==0 and
         reference["last_attempt_outcome"]=="NOT_STARTED","Prior capture was not a known pre-POST stop")
    run=api("/actions/runs/"+str(capture["run"]))
    job=api("/actions/jobs/"+str(capture["job"]))
    artifact=api("/actions/artifacts/"+str(capture["artifact"]))
    need(run["id"]==capture["run"] and run["head_sha"]==capture["head"] and run["run_attempt"]==1 and
         run["status"]=="completed" and run["conclusion"]=="failure","Capture run differs")
    need(job["id"]==capture["job"] and job["run_id"]==capture["run"] and job["head_sha"]==capture["head"] and
         job["run_attempt"]==1 and job["status"]=="completed" and job["conclusion"]=="failure","Capture job differs")
    need(artifact["id"]==capture["artifact"] and artifact["size_in_bytes"]==capture["bytes"] and
         artifact["digest"]=="sha256:"+capture["sha256"] and not artifact["expired"] and
         artifact["workflow_run"]["id"]==capture["run"] and
         artifact["workflow_run"]["head_sha"]==capture["head"],"Capture artifact differs")
    for name,value in [("CAPTURE_RUN.json",run),("CAPTURE_JOB.json",job),("CAPTURE_ARTIFACT.json",artifact),
                       ("CAPTURE_PRIOR_FAILURE.json",reference)]:
        save_local("metadata/"+name,serial(value))
    DOWNLOAD_CAPTURE["artifact_api_requests"]+=1
    need(DOWNLOAD_CAPTURE["artifact_api_requests"]==1,"Capture-wrapper request budget exceeded")
    req=urllib.request.Request(API+"/actions/artifacts/"+str(capture["artifact"])+"/zip",
        headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json"})
    try:
        with urllib.request.build_opener(NoRedirect).open(req,timeout=120) as response:
            data=response.read(capture["bytes"]+1)
    except urllib.error.HTTPError as exc:
        need(exc.code in (301,302,303,307,308),"Capture wrapper did not return a redirect")
        url=exc.headers.get("Location","");parsed=urllib.parse.urlsplit(url)
        need(parsed.scheme=="https" and bool(parsed.hostname),"Invalid capture redirect")
        DOWNLOAD_CAPTURE["signed_download_requests"]=1
        with urllib.request.urlopen(urllib.request.Request(url),timeout=180) as response:
            data=response.read(capture["bytes"]+1)
    need(len(data)==capture["bytes"] and hashlib.sha256(data).hexdigest()==capture["sha256"],
         "Capture wrapper size/digest differs")
    save_local("archive/CAPTURE_WRAPPER.zip",data)
    with zipfile.ZipFile(io.BytesIO(data)) as reader:
        infos=reader.infolist();seen=set();files={};total=0
        need(0<len(infos)<=LIMITS["archive_entries"],"Capture entry bound exceeded")
        for item in infos:
            name=item.filename;parts=PurePosixPath(name)
            need(name and not parts.is_absolute() and "\\" not in name and
                 all(p not in ("",".","..") for p in name.rstrip("/").split("/")) and
                 len(name.encode())<=LIMITS["member_path_bytes"] and name not in seen,
                 "Unsafe or duplicate capture member")
            seen.add(name)
            mode=(item.external_attr>>16)&0o170000
            need(mode in (0,stat.S_IFREG,stat.S_IFDIR) and not (item.flag_bits&1) and
                 item.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),
                 "Unsupported capture member type")
            if item.is_dir():continue
            need(0<=item.file_size<=LIMITS["member_raw_bytes"],"Capture member size bound exceeded")
            total+=item.file_size;files[name]=item
        need(len(files)==capture["file_count"] and total<=LIMITS["archive_total_raw_bytes"],
             "Capture inventory count/size differs")
        def member(relative,maximum):
            name=capture["prefix"]+relative
            need(name in files and files[name].file_size<=maximum,"Exact capture member missing or oversized")
            with reader.open(files[name]) as stream:raw=stream.read(maximum+1)
            need(len(raw)==files[name].file_size and len(raw)<=maximum,"Capture member byte count differs")
            return raw
        for name,want in capture["metadata"].items():
            need(pin(member("metadata/"+name,want["bytes"]))==want,"Original capture control copy differs")
        failure=json.loads(member(capture["failure_file"],65536))
        need(failure==reference,"Preserved capture failure differs from original log record")
        original=member(capture["original_zip"],SIZE)
        need(len(original)==SIZE and hashlib.sha256(original).hexdigest()==DIGEST,
             "Captured original ZIP identity differs")
    save_local("CAPTURE_RECOVERY.json",serial({"status":"PASS_EXACT_ORIGINAL_CAPTURE_RECOVERY",
        "capture":capture,"wrapper":pin(data),"original":pin(original),
        "original_artifact_requests":0,"wrapper_artifact_requests":1,
        "prior_original_artifact_requests":1,"original_payload_execution":False}))
    return original

def save_local(path,raw):
    target=OUT.joinpath(*PurePosixPath(path).parts)
    target.parent.mkdir(parents=True,exist_ok=True)
    with target.open("xb") as output: output.write(raw)
    return pin(raw)


def member_pin(reader,item,retain):
    sha=hashlib.sha256()
    git=hashlib.sha1(b"blob "+str(item.file_size).encode()+b"\0")
    count=0
    pieces=[] if retain else None
    with reader.open(item) as stream:
        while True:
            piece=stream.read(65536)
            if not piece: break
            count+=len(piece)
            need(count<=item.file_size,"Member exceeds declared length")
            sha.update(piece)
            git.update(piece)
            if retain: pieces.append(piece)
    need(count==item.file_size,"Member size differs")
    result={"git_blob":git.hexdigest(),"bytes":count,"sha256":sha.hexdigest()}
    return result,b"".join(pieces) if retain else None


def exact_pin(value):
    need(isinstance(value,dict) and set(value)=={"git_blob","bytes","sha256"},"Exact pin triple required")
    need(isinstance(value["bytes"],int) and not isinstance(value["bytes"],bool) and 0<=value["bytes"]<=1048576,
         "Control payload bound exceeded")
    need(re.fullmatch("[0-9a-f]{40}",value["git_blob"]) and re.fullmatch("[0-9a-f]{64}",value["sha256"]),
         "Control hash syntax differs")
    return value


def validate_members(items):
    need(0<len(items)<=1024 and sum(x.file_size for x in items)<=134217728,"Archive inventory bound exceeded")
    names={}
    for item in items:
        name=item.filename
        need(item.orig_filename==name and name and len(name.encode("utf-8"))<=1024,
             "Truncated or excessive member path")
        need("\0" not in name and "\\" not in name and ":" not in name and not name.startswith("/"),
             "Unsafe archive member path")
        parts=(name[:-1] if item.is_dir() and name.endswith("/") else name).split("/")
        need(all(part not in ("",".","..") for part in parts),"Noncanonical archive member path")
        canonical="/".join(parts)
        need(canonical not in names,"Duplicate archive member")
        mode=item.external_attr>>16
        need(stat.S_IFMT(mode) in (0,stat.S_IFREG,stat.S_IFDIR) and not stat.S_ISLNK(mode),
             "Symlink or special archive member")
        need(not(item.flag_bits&1),"Encrypted archive member")
        need(0<=item.file_size<=16777216 and (not item.is_dir() or item.file_size==0),
             "Member size or directory length differs")
        need(stat.S_IFMT(mode)!=stat.S_IFDIR or item.is_dir(),"Inconsistent directory mode")
        names[canonical]=item
    for name in names:
        parts=name.split("/")
        for index in range(1,len(parts)):
            parent=names.get("/".join(parts[:index]))
            need(parent is None or parent.is_dir(),"Archive file/parent collision")
    if EXPECTED_FILES is not None:
        need(sum(not item.is_dir() for item in items)==EXPECTED_FILES,"Pinned original file count differs")


def bind_original(raw,want,label):
    measured=pin(raw)
    need(isinstance(want,dict) and measured["bytes"]==want["bytes"] and
         measured["sha256"]==want["sha256"],"Original evidence pin differs: "+label)
    for key in ("git_blob","logical_git_blob"):
        if key in want:
            need(measured["git_blob"]==want[key],"Original Git identity differs: "+label)
    return measured



def require_raw_pin(value,maximum=16777216):
    need(isinstance(value,dict) and set(value)=={"git_blob","bytes","sha256"} and
         type(value["bytes"]) is int and 0<=value["bytes"]<=maximum and
         isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"]) and
         isinstance(value["sha256"],str) and re.fullmatch("[0-9a-f]{64}",value["sha256"]),
         "Exact bounded original byte pin required")
    return value

def bind_selected_plan(plan):
    global RUN,JOB,HEAD,ARTIFACT,SIZE,DIGEST,EXPECTED_FILES,ORIGINAL
    need(plan["schema"]=="P196_ROOT972_FIXED_FIVE_ORIGINAL_BLOB_PUBLICATION_PLAN_V1" and
         plan["status"]=="ROOT_SELECTED_ORIGINAL_FIXED_FIVE_EVIDENCE" and
         plan["execution_authorized"] is True,"Queue publication remains disabled")
    need(plan["repository"]==REPO and plan["permissions"]=={"contents":"write","actions":"read"} and
         plan["write_policy"]==WRITE_POLICY and plan["limits"]==LIMITS and
         plan["io_policy"]==IO_POLICY and plan["fixed_sources"]==FIXED and
         plan["native_evidence_profile"]==NATIVE_PROFILE and plan["original_preflights"]==ORIGINAL_PREFLIGHTS,
         "Exact fixed publication scope differs")
    need(plan["recovery_capture"]==RECOVERY,"Exact preserved capture selection differs")
    original=plan["original_artifact"]
    need(set(original)=={"run","job","head","run_attempt","conclusion","artifact","archive_bytes",
                          "archive_sha256","expected_file_count"} and
         all(type(original[k]) is int and original[k]>0 for k in ("run","job","artifact","archive_bytes")) and
         original["archive_bytes"]<=134217728 and original["run_attempt"]==1 and
         isinstance(original["head"],str) and re.fullmatch("[0-9a-f]{40}",original["head"]) and
         isinstance(original["archive_sha256"],str) and re.fullmatch("[0-9a-f]{64}",original["archive_sha256"]) and
         original["conclusion"] in ("success","failure","cancelled","timed_out") and
         (original["expected_file_count"] is None or
          type(original["expected_file_count"]) is int and 0<original["expected_file_count"]<=1024),
         "Original run/artifact remains unknown or outside fixed bounds")
    need(set(plan["native_controls"])==set(NATIVE_PATHS),"Exact nine original native controls required")
    for key,path in NATIVE_PATHS.items():
        need(plan["native_controls"][key]["path"]==path,"Original native control path changed")
        require_raw_pin(plan["native_controls"][key]["pin"])
        if key in KNOWN_NATIVE_CODE:
            need(plan["native_controls"][key]["pin"]==KNOWN_NATIVE_CODE[key],
                 "Reviewed original native operational code changed")
    for field in ("native_hosted_plan","native_activation","native_final_review","native_adapter_review"):
        require_raw_pin(plan[field])
    for want in plan["aggregate_expectations"].values():
        if want is not None:require_raw_pin(want)
    need(isinstance(plan["observed_member_pins"],dict) and len(plan["observed_member_pins"])<=98,
         "Original observed-member pin scope differs")
    for want in plan["observed_member_pins"].values():require_raw_pin(want)
    need(len(plan["source_expectations"])==5,"Fixed five observed source rows required")
    states={"NOT_OBSERVED","NOT_ENTERED","ENTERED","ACCEPTED_FOUR_GATES","FAILED_CONSUMED",
            "FAILED_BEFORE_CONSUMPTION","CONTROL_FAILURE_REQUIRES_REVIEW",
            "SKIPPED_DEPENDENCY","SKIPPED_QUEUE_BUDGET","SKIPPED_QUEUE_ABORT"}
    for row,fixed in zip(plan["source_expectations"],FIXED):
        need(row["source"]==fixed["source"]["git_blob"] and row["module"]==fixed["module"] and
             row["recorded_state"] in states,"Original source observation remains unbound")
        for key in ("expected_report","expected_completion","expected_consumption","expected_ready"):
            if row[key] is not None:require_raw_pin(row[key])
        if row["expected_object"] is not None:
            require_raw_pin(row["expected_object"])
    ORIGINAL=original
    RUN,JOB,HEAD,ARTIFACT,SIZE,DIGEST,EXPECTED_FILES=[original[k] for k in
        ("run","job","head","artifact","archive_bytes","archive_sha256","expected_file_count")]
    return original

def guard():
    need(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository differs")
    need(os.environ.get("GITHUB_EVENT_NAME")=="push" and os.environ.get("GITHUB_REF")=="refs/heads/main",
         "Only the reviewed main push activation is permitted")
    need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1" and os.environ.get("GITHUB_RUN_NUMBER")=="1",
         "Publication rerun or prior workflow run disabled")
    trigger=os.environ["GITHUB_SHA"];source=pin(Path(__file__).read_bytes())
    need(len(sys.argv)==2 and source["git_blob"]==sys.argv[1],"Script identity differs")
    plan_raw=read_blob(PLAN_PIN);plan=json.loads(plan_raw);bind_selected_plan(plan)
    control_raw,control_blob=file_at(CONTROL,trigger);control=json.loads(control_raw)
    parent=control["expected_parent"]
    need(isinstance(parent,str) and re.fullmatch("[0-9a-f]{40}",parent),"Actual sole parent required")
    workflow_pin=exact_pin(control["workflow"]);peer_pin=exact_pin(control["independent_peer"])
    expected={"schema":"P196_ROOT972_FIXED_FIVE_BLOB_PUBLICATION_ACTIVATION_V1",
        "status":"ROOT_AUTHORIZED_ORIGINAL_FIXED_FIVE_BLOB_WRITES",
        "script":source,"workflow":workflow_pin,"plan":PLAN_PIN,"independent_peer":peer_pin,
        "expected_parent":parent,"original_artifact":ORIGINAL,"write_policy":WRITE_POLICY,"io_policy":IO_POLICY}
    need(control==expected,"Exact bounded-write activation differs")
    event=json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    need(event["before"]==parent and event["after"]==trigger and event["ref"]=="refs/heads/main",
         "Event parent/head differs")
    head=api("/git/commits/"+trigger)
    need(head["sha"]==trigger and [p["sha"] for p in head["parents"]]==[parent],
         "Activation must have its exact sole parent")
    diff=api("/compare/"+parent+"..."+trigger)
    need(len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and
         diff["files"][0]["sha"]==control_blob and diff["files"][0]["status"]=="added",
         "Activation must add only its control")
    workflow_raw,_=file_at(WORKFLOW,trigger);need(pin(workflow_raw)==workflow_pin,"Workflow differs")
    for path,want in [(WORKFLOW,workflow_pin),(PACKET+"/PUBLISH.py",source),(PACKET+"/PLAN.json",PLAN_PIN)]:
        raw,_=file_at(path,parent);need(pin(raw)==want,"Exact staged file differs")
    peer_raw=read_blob(peer_pin);peer=json.loads(peer_raw)
    need(peer["status"]=="PASS_FIXED_FIVE_ORIGINAL_BOUNDED_BLOB_PUBLICATION_REVIEW" and
         peer["failed"]==0 and peer["script"]==source and peer["workflow"]==workflow_pin and
         peer["plan"]==PLAN_PIN and peer["write_policy"]==WRITE_POLICY,
         "Distinct review does not bind exact publisher controls")
    for name,raw in [("ACTIVATE.json",control_raw),("PLAN.json",plan_raw),("PEER.json",peer_raw),
                     ("PUBLISH.py",Path(__file__).read_bytes()),("WORKFLOW.yml",workflow_raw)]:
        save_local("metadata/"+name,raw)
    run=api("/actions/runs/"+str(RUN))
    need(run["id"]==RUN and run["head_sha"]==HEAD and run["run_attempt"]==1 and
         run["status"]=="completed" and run["conclusion"]==ORIGINAL["conclusion"],
         "Original run metadata differs")
    job=api("/actions/jobs/"+str(JOB))
    need(job["id"]==JOB and job["run_id"]==RUN and job["head_sha"]==HEAD and
         job["run_attempt"]==1 and job["status"]=="completed" and job["conclusion"]==ORIGINAL["conclusion"],
         "Original job metadata differs")
    artifact=api("/actions/artifacts/"+str(ARTIFACT))
    need(artifact["id"]==ARTIFACT and artifact["size_in_bytes"]==SIZE and not artifact["expired"] and
         artifact["digest"]=="sha256:"+DIGEST and artifact["workflow_run"]["id"]==RUN and
         artifact["workflow_run"]["head_sha"]==HEAD,"Original artifact metadata differs")
    metadata={}
    for name,value in [("ORIGINAL_RUN.json",run),("ORIGINAL_JOB.json",job),("ORIGINAL_ARTIFACT.json",artifact)]:
        metadata[name]=save_local("metadata/"+name,serial(value))
    save_local("PUBLICATION_STARTED.json",serial({"original_artifact":ORIGINAL,
        "publication_run":int(os.environ["GITHUB_RUN_ID"]),"publication_head":trigger,
        "script":source,"plan":PLAN_PIN,"write_policy":WRITE_POLICY,
        "original_artifact_requests":0,"original_payload_execution":False}))
    return plan,source,trigger,metadata

def fixed_selectors():
    rows=[];root="fixed_five_native_queue4_v1";context="local_firstentry_646137_v2/contexts/fixed_five4_v1"
    out=NATIVE_PROFILE["output_prefix"]+str(RUN)
    common={"queue_ready":context+"/QUEUE_READY.json","queue_started":root+"/QUEUE_STARTED.json",
        "queue_result":root+"/evidence/QUEUE_RESULT.json","queue_completion":root+"/evidence/QUEUE_COMPLETION.json",
        "queue_dispatch":out+"/QUEUE_DISPATCH_ONCE.json","queue_observation":out+"/QUEUE_OBSERVATION.json",
        "queue_entry_process":out+"/fixed_queue_entry/PROCESS_RESULT.json",
        "envelope_failure":out+"/ENVELOPE_FAILURE.json","transport":out+"/TRANSPORT.json",
        "prepare_process":out+"/queue_copy_prepare/PROCESS_RESULT.json",
        "prepare_stdout":out+"/queue_copy_prepare/STDOUT.txt","prepare_stderr":out+"/queue_copy_prepare/STDERR.txt",
        "queue_entry_stdout":out+"/fixed_queue_entry/STDOUT.txt","queue_entry_stderr":out+"/fixed_queue_entry/STDERR.txt"}
    for role,path in common.items():rows.append({"role":role,"suffix":path,"publish":True})
    for name in ("pure_original_preflight","pure_donor_preflight","pure_fixed_queue_preflight","pure_staged_transport_preflight"):
        rows.extend([{"role":name+"_process","suffix":out+"/"+name+"/PROCESS_RESULT.json","publish":True},
                     {"role":name+"_stderr","suffix":out+"/"+name+"/STDERR.txt","publish":True}])
    for row in FIXED:
        source=row["source"]["git_blob"];module=row["module"];base=root+"/evidence/"+source;prefix=source+"/"
        for role,name in (("report","LEAN_VERIFICATION.json"),("completion","COMPLETION.json"),
                          ("ready","READY.json"),("promotion","PROMOTION.json"),("skipped","SKIPPED.json"),
                          ("control_failure","QUEUE_CONTROL_FAILURE.txt"),("local_exception","LOCAL_EXCEPTION.txt"),
                          ("rejected_object_removal","REJECTED_OBJECT_REMOVAL.json")):
            rows.append({"role":prefix+role,"suffix":base+"/"+name,"publish":True})
        rows.append({"role":prefix+"source_consumption","suffix":"local_first_entry_consumption/"+source+".json","publish":True})
        for kind,suffix in (("compile","compile"),("default_replay","default_same_object_replay"),
                            ("imported_axiom_audit","imported_axiom_audit"),("full_literal_audit","full_literal_audit")):
            rows.append({"role":prefix+"stage_"+kind,"suffix":base+"/logs/01_"+module+"_"+suffix+".log","publish":True})
        object_path=module.replace(".","/")+".olean"
        rows.extend([{"role":prefix+"accepted_object","suffix":base+"/objects/"+object_path,"publish":True},
                     {"role":prefix+"work_object","suffix":context+"/work/objects/"+object_path,"publish":True}])
    rows.append({"role":"staged_transport_tests","suffix":out+"/STAGED_TRANSPORT_TESTS.json","publish":True})
    need(len(rows)==98 and len({r["role"] for r in rows})==98,"Fixed98-role allowlist differs")
    for key,path in NATIVE_PATHS.items():
        suffix=out+path[4:] if path.startswith("@OUT/") else root+"/"+path
        rows.append({"role":"control/"+key,"suffix":suffix,"publish":False})
    for role,name in (("native_hosted_plan","PLAN.json"),("native_activation","ACTIVATE.json"),
                      ("native_final_review","INDEPENDENT_CONTROL_REVIEW.json"),
                      ("native_adapter_review","INDEPENDENT_ADAPTER_REVIEW.json")):
        rows.append({"role":role,"suffix":out+"/"+name,"publish":False})
    for row in FIXED:
        for role,item in row["files"].items():
            rows.append({"role":"input/"+row["source"]["git_blob"]+"/"+role,
                         "suffix":root+"/"+item["path"],"publish":False})
    return rows

def optional_suffix(items,suffix):
    pieces=suffix.split("/")
    need(all(p not in ("",".","..") for p in pieces) and not suffix.startswith("/") and
         "\\" not in suffix and ":" not in suffix,"Invalid fixed suffix")
    matches=[x for x in items if not x.is_dir() and (x.filename==suffix or x.filename.endswith("/"+suffix))]
    need(len(matches)<=1,"Ambiguous fixed evidence suffix")
    return matches[0] if matches else None


def validate_native_controls(plan,verified,entered):
    def raw(role,required=True):
        item=verified.get(role)
        need(item is not None or not required,"Missing original auxiliary control: "+role)
        return item["raw"] if item else None
    found={}
    for key,descriptor in plan["native_controls"].items():
        data=raw("control/"+key,entered)
        if data is not None:
            bind_original(data,descriptor["pin"],"original native "+key)
            found[key]=json.loads(data) if key in ("config","guard","input_map","selection","provider_plan") else None
    for key in ("native_hosted_plan","native_activation","native_final_review","native_adapter_review"):
        data=raw(key,False)
        if plan[key] is not None:
            need(data is not None,"Pinned native review/activation missing")
            bind_original(data,plan[key],key)
    hosted=json.loads(raw("native_hosted_plan"))
    activation=json.loads(raw("native_activation"))
    review=json.loads(raw("native_final_review"))
    adapter_review=json.loads(raw("native_adapter_review"))
    need(hosted["status"]=="ROOT_FROZEN_HOSTED_FIXED_FIVE_QUEUE" and
         hosted["execution"]["authorized"] is True and hosted["sources"]==[x["source"]["git_blob"] for x in FIXED] and
         hosted["preflight"]["counts"]==[14,8,18] and hosted["preflight"]["transport_count"]==10,
         "Original queue4 hosted plan or pure preflight counts differ")
    for key in NATIVE_PATHS:
        need(hosted["fresh"][key]==plan["native_controls"][key]["pin"],
             "Original hosted/native control binding differs")
    need(hosted["fresh"]["independent_adapter_peer"]==plan["native_adapter_review"] and
         activation["schema"]=="P196_ROOT972_FIXED_FIVE_QUEUE_ACTIVATION_V1" and
         activation["status"]=="ROOT_ACTIVATED" and activation["source_order"]==[x["source"]["git_blob"] for x in FIXED] and
         activation["plan"]==plan["native_hosted_plan"] and
         activation["independent_control_review"]==plan["native_final_review"],
         "Original activation or acyclic adapter peer differs")
    need(review["status"]=="PASS_HOSTED_FIXED_FIVE_QUEUE_ENVELOPE_REVIEW" and review["failed"]==0 and
         review["controller"]==activation["controller"] and review["workflow"]==activation["workflow"] and
         review["plan"]==plan["native_hosted_plan"] and review["tests"]==hosted["preflight"]["queue_pin"] and
         review["original_tests"]==hosted["preflight"]["original_pin"] and
         review["donor_tests"]==hosted["preflight"]["donor_pin"] and
         review["transport_tests"]==hosted["preflight"]["transport_pin"] and
         review["adapter_peer"]==plan["native_adapter_review"],
         "Original final hosted review differs")
    need(adapter_review["status"]=="PASS_FIXED_FIVE_QUEUE_ADAPTER_SELECTION_REVIEW" and
         adapter_review["failed"]==0,"Original adapter peer is not closed")
    for key in NATIVE_PATHS:
        need(review[key]==adapter_review[key]==plan["native_controls"][key]["pin"],
             "Original reviewer control tuple differs")
    if not entered:return {"present_control_roles":sorted(found),"native_entry_controls_required":False}
    C=found["config"];S=found["selection"];P=found["provider_plan"];G=found["guard"]
    need(C["adapter_pin"]==plan["native_controls"]["adapter"]["pin"] and
         C["fresh_authority"]["pin"]==plan["native_controls"]["guard"]["pin"] and
         C["selection"]["pin"]==plan["native_controls"]["selection"]["pin"] and
         C["provider_plan"]["pin"]==plan["native_controls"]["provider_plan"]["pin"] and
         C["context"]==BASE_CONTEXT and C["status"]=="ROOT_FROZEN_FIXED_FIVE_QUEUE" and
         C["execution_authorized"] is True,"Original frozen native config differs")
    need(G["status"]=="ROOT_FROZEN_FIXED_FIVE_SOURCE_ENTRIES" and G["execution_authorized"] is True and
         G["targets"]==[{"source":x["source"]["git_blob"],"module":x["module"]} for x in FIXED] and
         S["status"]=="ROOT_FROZEN_FIXED_FIVE_QUEUE" and S["execution_authorized"] is True,
         "Original queue authority/selection differs")
    need(S["initial_provider_count"]==89 and len(S["targets"])==5 and
         P["provider_count"]==89 and P["pending_provider_count"]==0 and len(P["providers"])==89 and
         len(P["targets"])==5 and S["trace_scope"]=="QUALIFIED_COPY_ONLY_PROVIDER_REQUIRED_BY_SELECTED_CAPS",
         "Original89-provider queue union differs")
    for fixed,selected in zip(FIXED,S["targets"]):
        need(selected["source"]==fixed["source"] and selected["module"]==fixed["module"] and
             selected["events"]==fixed["events"] and selected["queue_dependencies"]==fixed["queue_dependencies"] and
             selected["spec"]==fixed["spec"] and selected["files"]==fixed["files"],
             "Original selected mathematical source or spec differs")
        source=fixed["source"]["git_blob"]
        for role,item in fixed["files"].items():
            bind_original(raw("input/"+source+"/"+role),item["pin"],"original unchanged "+source+"/"+role)
        need(json.loads(raw("input/"+source+"/spec"))==fixed["spec"],"Original per-source spec differs")
    return {"present_control_roles":sorted(found),"native_entry_controls_required":True,
        "original_provider_count":89,"source_contracts_verified":5,
        "native_code":{k:plan["native_controls"][k]["pin"] for k in plan["native_controls"]}}


def validate_leaf(fixed,expected,verified,queue,plan,aggregate_qualified,prior_promotions):
    source=fixed["source"]["git_blob"];module=fixed["module"];prefix=source+"/"
    def raw(role,required=False):
        item=verified.get(prefix+role)
        need(item is not None or not required,"Missing original leaf evidence: "+prefix+role)
        return item["raw"] if item else None
    def document(role):
        data=raw(role);return json.loads(data) if data is not None else None
    report=document("report");done=document("completion");marker=document("source_consumption")
    ready=document("ready");promotion=document("promotion");skipped=document("skipped")
    state=queue["targets"][source] if queue else None
    observed=state["status"] if state else "NOT_OBSERVED"
    need(expected["recorded_state"]==observed,"Root-pinned original source state differs")
    for role,field in (("report","expected_report"),("completion","expected_completion"),
                       ("source_consumption","expected_consumption"),("ready","expected_ready")):
        if expected[field] is not None:bind_original(raw(role,True),expected[field],source+" external "+role)
    if marker:
        need(marker["schema"]=="p196.root972.local-source-entry.v1" and marker["source"]==source and
             marker["module"]==module and marker["automatic_reentry_allowed"] is False and
             marker["context"]==BASE_CONTEXT,"Original source marker differs")
        need(marker["adapter"]==plan["native_controls"]["adapter"]["pin"] and
             marker["config"]==plan["native_controls"]["config"]["pin"] and
             marker["fresh_authority"]==plan["native_controls"]["guard"]["pin"],
             "Original marker control pins differ")
        if ready:
            bind_original(raw("ready"),marker["ready"],"marker READY")
            bind_original(raw("ready"),marker["fixed_queue_ready"],"fixed queue READY")
        if "queue_started" in verified:
            bind_original(verified["queue_started"]["raw"],marker["queue_started"],"queue-start marker")
    if state:
        need(state["module"]==module and 0<=state["native_processes"]<=4,"Original leaf state differs")
        if state.get("consumption") is not None:
            bind_original(raw("source_consumption",True),state["consumption"],"aggregate leaf entry")
        if state.get("completion") is not None:
            bind_original(raw("completion",True),state["completion"],"aggregate leaf completion")
    if observed.startswith("SKIPPED_"):
        need(marker is None and report is None and done is None and
             all(raw("stage_"+k) is None for k in STAGES) and (skipped is None or skipped==state),
             "Skipped leaf unexpectedly has native evidence")
        if observed=="SKIPPED_DEPENDENCY":
            need(bool(fixed["queue_dependencies"]) and
                 any(queue["targets"][dep]["status"]!="ACCEPTED_FOUR_GATES" for dep in fixed["queue_dependencies"]),
                 "Dependency skip lacks a failed or skipped supplier")
    if ready:
        need(ready["schema"]=="p196.root972.fixed-queue-leaf-ready.v1" and ready["source"]==source and
             ready["module"]==module and ready["context"]==BASE_CONTEXT and
             ready["selected_target"]==fixed["spec"] and len(ready["runtime_records"])==1497,
             "Original per-leaf READY differs")
        need(ready["provider_count"]==89+len(prior_promotions) and
             len(ready["restored_accepted_objects"])==ready["provider_count"] and
             len(ready["context_files"])==193+len(prior_promotions),
             "Original per-leaf provider/context count differs")
        base=json.loads(verified["queue_ready"]["raw"])
        need(ready["runtime_records"]==base["runtime_records"],"Original runtime metadata differs")
        expected_pairs={r["module"]:r for r in base["restored_accepted_objects"]}
        for pr in prior_promotions:
            expected_pairs[pr["module"]]={"module":pr["module"],"source_git_blob":pr["source"]["git_blob"],
                "object_git_blob":pr["protected_shared_object"]["git_blob"],
                "bytes":pr["protected_shared_object"]["bytes"],"sha256":pr["protected_shared_object"]["sha256"],
                "source_identity":{"bytes":pr["source"]["bytes"],"sha256":pr["source"]["sha256"],"permissions":0o444}}
        need({r["module"] for r in ready["restored_accepted_objects"]}==set(expected_pairs),
             "Original leaf provider modules differ")
        for row in ready["restored_accepted_objects"]:
            want=expected_pairs[row["module"]]
            need(row["source_git_blob"]==want["source_git_blob"] and row["object_git_blob"]==want["object_git_blob"] and
                 row["bytes"]==want["bytes"] and row["sha256"]==want["sha256"] and
                 row["source_identity"]==want["source_identity"] and row["provider_compilation_or_replay"] is False,
                 "Original leaf provider identity changed")
    stages=[];four_pass=False
    if report:
        need(report["target_order"]==[module] and len(report["stages"])<=4 and
             [r["kind"] for r in report["stages"]]==STAGES[:len(report["stages"])] and
             report["accepted_provider_stage_reruns_started"]==0 and
             report["accepted_source_recompilations_started"]==0 and
             report["accepted_provider_replays_started"]==0,"Original leaf stage or nonexecution scope differs")
        if marker:bind_original(raw("source_consumption"),report["source_consumption"]["pin"],"report entry")
        if ready:bind_original(raw("ready"),report["fixed_queue_context"]["ready"],"report leaf READY")
        for i,row in enumerate(report["stages"]):
            if row.get("started"):
                data=raw("stage_"+row["kind"],True)
                measured=bind_original(data,row["log"],"original stage log")
                label="01_"+module+"_"+("default_same_object_replay" if row["kind"]=="default_replay" else row["kind"])
                need(row["role"]=="leaf" and row["label"]==label and row["log"]["path"]=="logs/"+label+".log" and
                     row["effective_limits"]["cpu_count"]==1 and row["effective_limits"]["cpu_seconds"]==600 and
                     row["effective_limits"]["memory_bytes"]==8589934592 and
                     0<float(row["effective_limits"]["wall_seconds"])<=600,
                     "Original stage role, exact path or resource binding differs")
                if row["status"]=="PASS":
                    need(row["returncode"]==0 and row.get("query_outputs",0)==fixed["events"][i],
                         "Original passing stage events differ")
                stages.append({"kind":row["kind"],"log":measured,"status":row["status"],
                               "returncode":row["returncode"],"started":True})
    if done:
        need(report is not None and done["source"]==source and
             done["module"]==module and done["provider_executions"]==0,
             "Original completion lacks its exact report or source identity")
        bind_original(raw("report"),done["result"],"leaf completion result")
        if done.get("source_consumption") is not None:
            bind_original(raw("source_consumption",True),done["source_consumption"],"leaf completion entry")
        four_pass=(marker is not None and done.get("source_consumption") is not None and
             done["accepted"] is True and done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
             done["actual_stages"]==done["started_stages"]==4 and done["not_run_stages"]==[] and
             report["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and report["accepted_modules"]==[module] and
             report["final_input_integrity_errors"]==report["local_final_integrity_errors"]==[] and
             len(stages)==4 and all(r["status"]=="PASS" and r["returncode"]==0 for r in stages))
        if done["accepted"] is True:need(four_pass,"Claimed original acceptance lacks all four gates")
    eligible=(four_pass and source in aggregate_qualified and state is not None and
              state["status"]=="ACCEPTED_FOUR_GATES" and promotion is not None)
    object_identity=None
    if eligible:
        objects=[r for r in report["generated_objects_preserved"] if r["module"]==module]
        need(len(objects)==1 and objects[0]["component_accepted"] is True and
             objects[0]["path"]=="objects/"+fixed["spec"]["object_relative_path"],
             "Unique original accepted object missing")
        object_identity={"bytes":objects[0]["bytes"],"sha256":objects[0]["sha256"],
                         "git_blob":objects[0]["logical_git_blob"]}
        require_raw_pin(object_identity)
        archived=bind_original(raw("accepted_object",True),object_identity,"accepted archive object")
        work=bind_original(raw("work_object",True),object_identity,"accepted shared object")
        need(archived==work and raw("accepted_object")==raw("work_object"),"Original object aliases differ")
        if expected["expected_object"] is not None:
            need(object_identity==expected["expected_object"],"Externally pinned object differs")
        need(promotion["status"]=="FOUR_GATE_OBJECT_REUSED_NO_REPLAY" and
             promotion["source"]==fixed["source"] and promotion["module"]==module and
             promotion["native_provider_calls"]==0 and promotion["protected_shared_object"]["permissions"]==0o444 and
             all(promotion["protected_shared_object"][k]==object_identity[k] for k in object_identity) and
             all(promotion["original_object"][k]==object_identity[k] for k in object_identity) and
             all(promotion["archive"][k]==object_identity[k] for k in object_identity),
             "Original promotion object binding differs")
        bind_original(raw("report"),promotion["authority"]["report"],"promotion report")
        bind_original(raw("completion"),promotion["authority"]["completion"],"promotion completion")
        bind_original(raw("source_consumption"),promotion["authority"]["source_consumption"],"promotion entry")
        need(any(p==promotion for p in queue["promotions"]),"Promotion is absent from original aggregate")
        for dep in fixed["queue_dependencies"]:
            need(queue["targets"][dep]["status"]=="ACCEPTED_FOUR_GATES" and dep in aggregate_qualified,
                 "Dependent accepted leaf lacks an original qualified supplier")
    else:
        for role in ("accepted_object","work_object"):
            if prefix+role in verified:verified[prefix+role]["publish"]=False
    return {"source":source,"module":module,"observed_aggregate_state":observed,
        "original_four_gate_accepted":four_pass,"original_queue_qualified":source in aggregate_qualified,
        "object_publication_eligible":eligible,"object":object_identity,
        "marker_present":marker is not None,"report_present":report is not None,
        "completion_present":done is not None,"ready_present":ready is not None,"stages":stages,
        "source_contract":{k:fixed[k] for k in ("source","full","imported","events","queue_dependencies")},
        "absence_qualification":"Missing members are archive observations only; absence alone does not establish a source was never entered."}


def choose_and_bind(reader,items,plan):
    specs=fixed_selectors();picked={}
    for spec in specs:
        item=optional_suffix(items,spec["suffix"])
        if item is not None:picked[spec["role"]]=(spec,item)
    need(len({x[1].filename for x in picked.values()})==len(picked),
         "Fixed evidence roles alias one archive path")
    retained={item.filename for _spec,item in picked.values()}
    inventory=[];raw_by_name={}
    for item in sorted(items,key=lambda x:x.filename):
        measured,raw=member_pin(reader,item,item.filename in retained)
        inventory.append({"name":item.filename,**measured,"is_directory":item.is_dir(),
            "zip_crc32":item.CRC,"compressed_bytes":item.compress_size,"compression":item.compress_type,
            "flags":item.flag_bits,"external_attr":item.external_attr,"header_offset":item.header_offset,
            "date_time":list(item.date_time)})
        if raw is not None:raw_by_name[item.filename]=raw
    verified={}
    for role,(spec,item) in picked.items():
        raw=raw_by_name[item.filename]
        measured=save_local("original/"+item.filename,raw)
        verified[role]={"role":role,"member":item.filename,"original":measured,"raw":raw,"publish":spec["publish"]}
    def raw(role,required=False):
        row=verified.get(role)
        need(row is not None or not required,"Missing exact original evidence: "+role)
        return row["raw"] if row else None
    def doc(role):
        value=raw(role);return json.loads(value) if value is not None else None
    for role,want in plan["aggregate_expectations"].items():
        if want is not None:bind_original(raw(role,True),want,"external aggregate "+role)
    allowed_roles={r["role"] for r in specs if r["publish"]}
    need(set(plan["observed_member_pins"])<=allowed_roles,"Observed original role is outside the fixed allowlist")
    for role,want in plan["observed_member_pins"].items():
        bind_original(raw(role,True),want,"Root-bound original diagnostic "+role)
    queue=doc("queue_result");done=doc("queue_completion");base=doc("queue_ready")
    start=doc("queue_started");dispatch=doc("queue_dispatch")
    entered=any(raw(r["source"]["git_blob"]+"/source_consumption") is not None for r in FIXED)
    control_links=validate_native_controls(plan,verified,entered)
    sources=[x["source"]["git_blob"] for x in FIXED]
    if base:
        need(base["schema"]=="p196.root972.fixed-five-shared-preparation.v1" and
             base["status"]=="PASS_COPY_ONLY_FIXED_FIVE_PREPARATION_UNENTERED" and
             base["source_order"]==sources and base["provider_count"]==89 and
             len(base["restored_accepted_objects"])==89 and len(base["context_files"])==193 and
             len(base["runtime_records"])==1497 and base["native_actions"]==base["provider_builds"]==base["provider_replays"]==0,
             "Original shared copy-only READY differs")
        need(base["config"]==plan["native_controls"]["config"]["pin"] and
             base["adapter"]==plan["native_controls"]["adapter"]["pin"] and
             base["selection"]==plan["native_controls"]["selection"]["pin"],"Original shared READY controls differ")
        if entered:
            providers=json.loads(raw("control/provider_plan",True))["providers"]
            need({r["module"] for r in base["restored_accepted_objects"]}==set(providers),
                 "Original88 provider modules differ")
            for row in base["restored_accepted_objects"]:
                want=providers[row["module"]]
                need(row["provider_compilation_or_replay"] is False and
                     row["source_git_blob"]==want["source"]["git_blob"] and
                     row["source_identity"]["bytes"]==want["source"]["bytes"] and
                     row["source_identity"]["sha256"]==want["source"]["sha256"] and
                     row["object_git_blob"]==want["object"]["git_blob"] and
                     row["bytes"]==want["object"]["bytes"] and row["sha256"]==want["object"]["sha256"],
                     "Original initial provider pair differs")
    if start:
        need(start["status"]=="STARTED_NO_AUTOMATIC_RETRY" and start["source_order"]==sources and
             start["automatic_retry"] is False,"Original queue-start record differs")
        bind_original(raw("queue_ready",True),start["ready"],"queue-start READY")
    if dispatch:
        need(dispatch["source_order"]==sources and dispatch["automatic_retry"] is False and
             dispatch["adapter"]==plan["native_controls"]["adapter"]["pin"] and
             dispatch["config"]==plan["native_controls"]["config"]["pin"],"Original queue dispatch differs")
        bind_original(raw("queue_ready",True),dispatch["ready"],"queue dispatch READY")
    qualified=[]
    if queue:
        need(queue["schema"]=="p196.root972.fixed-five-queue-result.v1" and
             set(queue["targets"])==set(sources) and queue["provider_builds"]==queue["provider_replays"]==0 and
             queue["automatic_source_retry"] is False and queue["automatic_queue_retry"] is False and
             queue["native_processes"]<=20 and
             queue["native_processes"]==sum(x["native_processes"] for x in queue["targets"].values()),
             "Original aggregate source/process accounting differs")
        bind_original(raw("queue_ready",True),queue["initial_ready"],"aggregate initial READY")
        need(queue["config"]==plan["native_controls"]["config"]["pin"] and
             queue["adapter"]==plan["native_controls"]["adapter"]["pin"] and
             queue["selection"]==plan["native_controls"]["selection"]["pin"],
             "Original aggregate controls differ")
    if done:
        need(queue is not None and done["source_order"]==sources and done["automatic_retry"] is False and
             done["provider_builds"]==done["provider_replays"]==0 and
             done["status"]==queue["status"] and done["native_processes"]==queue["native_processes"] and
             done["final_shared_integrity_errors"]==queue["final_shared_integrity_errors"],
             "Original aggregate completion differs")
        bind_original(raw("queue_result"),done["result"],"aggregate completion result")
        need(done["accepted"]==queue["qualified_accepted_sources"] and
             len(set(done["accepted"]))==len(done["accepted"]) and set(done["accepted"])<=set(sources),
             "Original qualified source set differs")
        if done["accepted"]:
            require_raw_pin(plan["aggregate_expectations"]["queue_result"])
            require_raw_pin(plan["aggregate_expectations"]["queue_completion"])
            need(done["final_shared_integrity_errors"]==[],"Original qualified set has shared integrity errors")
            qualified=done["accepted"]
    preflights=[]
    for specification in plan["original_preflights"]:
        directory=specification["directory"];process=doc(directory+"_process");transcript=raw(directory+"_stderr")
        passed=False
        if process is not None:
            need(transcript is not None,"Original preflight transcript missing")
            text=transcript.decode("utf-8")
            passed=(process["exit_code"]==0 and process["processes_started"]==1 and process["reaped"] is True and
                    process["timed_out"] is False and process["interrupted_or_failed"] is False and
                    bool(re.search(r"Ran "+str(specification["count"])+r" tests in ",text)) and text.rstrip().endswith("OK"))
        preflights.append({"directory":directory,"expected_original_count":specification["count"],
            "process_present":process is not None,"recorded_pass":passed,
            "process":verified.get(directory+"_process",{}).get("original"),
            "transcript":verified.get(directory+"_stderr",{}).get("original"),
            "qualification":"Original transcript only; this publisher invokes no test."})
    if entered:need(all(x["recorded_pass"] for x in preflights),"Original native entry lacks original passed pure preflights")
    transport_tests=doc("staged_transport_tests")
    if entered:
        need(transport_tests is not None and transport_tests["status"]=="PASS" and
             transport_tests["expected_tests"]==transport_tests["tests_run"]==10 and
             transport_tests["failures"]==transport_tests["errors"]==0 and
             transport_tests["network_requests"]==transport_tests["artifact_requests"]==
             transport_tests["native_calls"]==transport_tests["provider_calls"]==0,
             "Original pure staged-transport regression report differs")
        bind_original(raw("native_hosted_plan",True),transport_tests["plan"],"staged transport test plan")
        activation=json.loads(raw("native_activation",True))
        hosted=json.loads(raw("native_hosted_plan",True))
        need(transport_tests["controller"]==activation["controller"] and
             transport_tests["transport"]==hosted["original"]["transport_controller"],
             "Original pure staged-transport controller/transport pins differ")

    observation=doc("queue_observation");process=doc("queue_entry_process")
    if observation:
        if observation["result"] is not None:bind_original(raw("queue_result",True),observation["result"],"envelope queue result")
        if observation["completion"] is not None:bind_original(raw("queue_completion",True),observation["completion"],"envelope queue completion")
        need(process==observation["process"],"Original envelope process record differs")
    leaves=[];prior=[]
    for fixed,expected in zip(FIXED,plan["source_expectations"]):
        leaf=validate_leaf(fixed,expected,verified,queue,plan,qualified,prior);leaves.append(leaf)
        role=fixed["source"]["git_blob"]+"/promotion"
        if role in verified and queue:
            promotion=json.loads(raw(role))
            if promotion in queue.get("promotions",[]):prior.append(promotion)
    if queue and "promotions" in queue:
        need(prior==queue["promotions"] and queue["final_provider_count"]==89+len(prior),
             "Original promotion order or final provider count differs")
    need(queue is not None and done is not None and queue["status"]==plan["expected_aggregate_status"] and
         queue["native_processes"]==plan["expected_native_processes"] and
         queue["provider_builds"]==queue["provider_replays"]==plan["expected_provider_executions"] and
         qualified==plan["expected_qualified_sources"],
         "Original selected partial outcome or qualified source set differs")
    if queue and queue["status"]=="PASS_ALL_FIVE_FOUR_GATES":
        need(done is not None and qualified==sources and len(prior)==5 and queue["native_processes"]==20 and
             not queue["queue_aborted"] and not queue.get("control_failures") and
             all(x["object_publication_eligible"] for x in leaves),
             "Original aggregate PASS lacks all five qualified object chains")
    presence=[{"role":x["role"],"suffix":x["suffix"],"present":x["role"] in verified,
               "original":verified.get(x["role"],{}).get("original"),
               "will_publish":bool(verified.get(x["role"],{}).get("publish"))}
              for x in specs if x["publish"]]
    selected={r["role"]:r for r in verified.values() if r["publish"]}
    copies=[{"role":r["role"],"original_member":r["member"],"original":r["original"]} for r in selected.values()]
    need(1<=len(copies)<=98 and sum(r["original"]["bytes"] for r in copies)<=33554432,
         "Fixed original publication total differs or exceeds its bound")
    auxiliary=[{"role":r["role"],"original_member":r["member"],"original":r["original"],
        "qualification":"Verified original bytes, not posted; unqualified objects remain only in preserved originals."}
        for r in verified.values() if not r["publish"]]
    links={"recorded_aggregate_status":queue["status"] if queue else None,
        "recorded_aggregate_completion_present":done is not None,"original_qualified_sources":qualified,
        "leaf_outcomes":leaves,"source_order":sources,"controls":control_links,"preflights":preflights,
        "presence":presence,"original_entry_marker_seen":entered,
        "qualification":"Only immutable original record links are assessed. Publication success is byte custody, not a new source acceptance. Missing files do not prove non-entry; failed or unqualified object bytes are never posted."}
    return selected,copies,inventory,auxiliary,links

def verified_original(raw,plan):
    """Read only the fixed original archive, including partial outcomes; no nested archive."""
    with zipfile.ZipFile(io.BytesIO(raw)) as reader:
        items=reader.infolist()
        validate_members(items)
        selected,copies,inventory,auxiliary,links=choose_and_bind(reader,items,plan)
    archive_pin=bind_original(raw,{"bytes":SIZE,"sha256":DIGEST},"complete original archive")
    save_local("ORIGINAL_INVENTORY.json",serial({"archive":archive_pin,"members":inventory}))
    save_local("VERIFIED_ORIGINAL_LINKS.json",serial(links))
    return selected,copies,archive_pin,inventory,auxiliary,links


def terminal_member(value):
    return {key:value[key] for key in ("index","roles","original","whole_readback_verified")}

def terminal_line(kind,value):
    if kind=="MEMBER":value=terminal_member(value)
    return "P196_FIXED_FIVE_BLOBS_"+kind+" "+json.dumps(value,ensure_ascii=True,separators=(",",":"))

def emit(kind,value):
    global LOG_BYTES
    line=terminal_line(kind,value)
    size=len(line.encode("utf-8"))+1
    need(size<=16384 and LOG_BYTES+size<=MAX_LOG_BYTES,"Compact publication log bound exceeded")
    LOG_BYTES+=size
    print(line,flush=True)


def publish_one(index):
    """Exactly one bounded POST to the fixed repository endpoint; never retry."""
    need(PREWRITE_AUTHORIZED,"All original byte verification must precede every POST")
    need(index==len(POST_ATTEMPTS) and 0<=index<len(PUBLICATION_QUEUE)<=99,
         "Publication order or attempt budget differs")
    entry=PUBLICATION_QUEUE[index]
    raw=entry["raw"]
    expected=entry["original"]
    need(pin(raw)==expected and len(raw)<=16777216,"Fixed publication payload changed")
    need(POST_URL=="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs" and
         API=="https://api.github.com/repos/taco-jpg/p196-algorithm",
         "Only the fixed repository Git-blob endpoint is writable")
    wire=json.dumps({"content":base64.b64encode(raw).decode("ascii"),"encoding":"base64"},
                    ensure_ascii=True,separators=(",",":")).encode("ascii")
    need(len(wire)<=22369752,"Git-blob request body bound exceeded")
    attempt={"index":index,"roles":entry["roles"],"original":expected,
        "method":"POST","endpoint":POST_URL,"encoding":"base64","wire":pin(wire),
        "outcome_if_interrupted":"UNKNOWN_NO_RETRY","automatic_retry":False}
    save_local("publication/"+str(index).zfill(2)+".started.json",serial(attempt))
    POST_ATTEMPTS.append(attempt)
    req=urllib.request.Request(POST_URL,data=wire,headers={
        "Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
        "Content-Type":"application/json","X-GitHub-Api-Version":"2022-11-28"},method="POST")
    with urllib.request.build_opener(NoRedirect).open(req,timeout=180) as response:
        status=response.status
        response_raw=response.read(65537)
    need(status==201 and len(response_raw)<=65536,"Git-blob response status or bound differs")
    save_local("publication/"+str(index).zfill(2)+".response.json",response_raw)
    value=json.loads(response_raw)
    need(value["sha"]==expected["git_blob"],"Git-blob response identity differs")
    remote_raw=read_blob(expected)
    need(remote_raw==raw,"Whole Git-blob readback differs")
    verified={"index":index,"roles":entry["roles"],"original":expected,
        "remote_api":POST_URL+"/"+expected["git_blob"],"post_status":status,
        "post_response":pin(response_raw),"whole_readback_verified":True}
    save_local("publication/"+str(index).zfill(2)+".verified.json",serial(verified))
    PUBLISHED.append(verified)
    emit("MEMBER",verified)
    return verified


def interrupted(_signum,_frame):
    raise InterruptedError("Publication interrupted; no automatic retry")


def main():
    global PUBLICATION_QUEUE,PREWRITE_AUTHORIZED
    OUT.mkdir(parents=True,exist_ok=False)
    plan,source,trigger,metadata=guard()
    original_raw=download()
    archive_pin=save_local("archive/FIXED_FIVE_VERIFIED_ORIGINAL.zip",original_raw)
    selected,copies,verified_archive,inventory,auxiliary,links=verified_original(original_raw,plan)
    need(archive_pin==verified_archive,"Saved original archive identity differs")
    queue=[];aliases=[];seen={}
    for row in copies:
        role=row["role"];raw=selected[role]["raw"];key=row["original"]["git_blob"]
        if key in seen:
            prior=queue[seen[key]]
            need(prior["original"]==row["original"] and prior["raw"]==raw,
                 "Git identity alias has different original bytes")
            prior["roles"].append(role)
            aliases.append({"role":role,"same_post_as":prior["roles"][0],"original":row["original"]})
        else:
            seen[key]=len(queue)
            queue.append({"roles":[role],"original":row["original"],"raw":raw})
    need(1<=len(copies)<=98 and 1<=len(queue)<=98,"Fixed original publication set differs")
    manifest={"schema":"P196_ROOT972_FIXED_FIVE_ORIGINAL_BLOB_MANIFEST_V1",
        "status":"ORIGINAL_BYTES_VERIFIED_BEFORE_PUBLICATION",
        "repository":REPO,"original_artifact":ORIGINAL,"original_archive":archive_pin,
        "recovery_capture":RECOVERY,
        "original_run":RUN,"original_job":JOB,"original_head":HEAD,
        "fixed_source_order":[x["source"]["git_blob"] for x in FIXED],
        "fixed_source_contracts":FIXED,"selected":copies,"identical_payload_aliases":aliases,
        "original_links":links,"original_inventory":inventory,
        "auxiliary_original_members_verified_not_posted":auxiliary,
        "publication_run":int(os.environ["GITHUB_RUN_ID"]),"publication_head":trigger,
        "script":source,"plan":PLAN_PIN,"metadata":metadata,
        "write_policy":WRITE_POLICY,"io_policy":IO_POLICY,
        "qualification":"This is original byte custody only. Every selected original member and all required qualification links were checked before the first POST. Failed, skipped and absent outcomes remain explicit; absence alone does not prove non-entry. Unqualified objects are preserved locally and in the full original archive, never posted. No future write, new acceptance or registry admission is claimed by this prewrite manifest."}
    manifest_raw=serial(manifest)
    need(len(manifest_raw)<=1048576,"Publication manifest bound exceeded")
    manifest_pin=save_local("PUBLICATION_MANIFEST.json",manifest_raw)
    need(manifest_pin["git_blob"] not in seen,"Manifest aliases an original payload")
    queue.append({"roles":["manifest"],"original":manifest_pin,"raw":manifest_raw})
    need(len(queue)<=99 and all(pin(x["raw"])==x["original"] for x in queue),
         "Complete prewrite queue identity or count differs")
    projection_bytes=0
    for index,item in enumerate(queue):
        line=terminal_line("MEMBER",{"index":index,"roles":item["roles"],"original":item["original"],
                                    "whole_readback_verified":True})
        size=len(line.encode("utf-8"))+1
        need(size<=16384,"A compact member receipt exceeds the terminal line bound")
        projection_bytes+=size
    need(projection_bytes+16384<=MAX_LOG_BYTES,"Complete receipt projection exceeds reserved terminal budget")
    PUBLICATION_QUEUE=queue
    prewrite={"status":"PASS_ALL_FIXED_ORIGINAL_BYTES_AND_LINKS_VERIFIED",
        "original_archive":archive_pin,"selected":copies,"manifest":manifest_pin,
        "unique_original_payloads":len(queue)-1,"observed_original_status":links["recorded_aggregate_status"],
        "post_queue":[{"index":i,"roles":x["roles"],"original":x["original"]} for i,x in enumerate(queue)],
        "write_policy":WRITE_POLICY,"post_attempts":0,"original_artifact_requests":0,"wrapper_artifact_requests":1,
        "member_terminal_projection_bytes":projection_bytes,"reserved_final_terminal_bytes":16384,
        "native_calls":0,"test_calls":0,"download":DOWNLOAD_CAPTURE}
    save_local("PREWRITE_VERIFIED.json",serial(prewrite))
    PREWRITE_AUTHORIZED=True
    for index in range(len(PUBLICATION_QUEUE)):
        publish_one(index)
    need(len(PUBLISHED)==len(queue) and PUBLISHED[-1]["roles"]==["manifest"],
         "Complete original-member and final-manifest publication differs")
    objects=[{"source":row["source"],"module":row["module"],"object":row["object"]}
             for row in links["leaf_outcomes"] if row["object_publication_eligible"]]
    summary={"status":"PASS_FIXED_ORIGINAL_GIT_BLOB_PUBLICATION",
        "original_artifact":ORIGINAL,"original_archive":archive_pin,
        "selected_original_members":len(copies),"fixed_possible_roles":98,
        "unique_original_payloads":len(queue)-1,"post_attempts":len(POST_ATTEMPTS),"verified_blobs":len(PUBLISHED),
        "manifest":manifest_pin,"manifest_api":POST_URL+"/"+manifest_pin["git_blob"],
        "recorded_original_aggregate_status":links["recorded_aggregate_status"],
        "original_qualified_sources":links["original_qualified_sources"],
        "original_source_outcomes":[{"source":row["source"],"recorded_state":row["observed_aggregate_state"],
            "original_four_gate_accepted":row["original_four_gate_accepted"],
            "object_published":row["object_publication_eligible"]} for row in links["leaf_outcomes"]],
        "published_original_objects":objects,
        "all_selected_members_and_links_verified_before_first_post":True,
        "every_post_has_whole_readback":True,"original_artifact_requests":0,
        "wrapper_artifact_requests":DOWNLOAD_CAPTURE["artifact_api_requests"],"original_job_log_requests":0,"other_git_writes":0,
        "native_calls":0,"test_calls":0,"automatic_retry":False,"download":DOWNLOAD_CAPTURE,
        "qualification":"Publication and byte custody only. Native outcomes belong to the original fixed-five run. Partial or failed native outcomes remain partial or failed; no source, provider, runtime, compiler or test was executed."}
    save_local("PUBLICATION_COMPLETE.json",serial(summary))
    emit("COMPLETE",summary)
    return 0


if __name__=="__main__":
    signal.signal(signal.SIGTERM,interrupted)
    try:
        raise SystemExit(main())
    except SystemExit:
        raise
    except BaseException as error:
        record={"status":"FAILED_OR_INCOMPLETE_BOUNDED_BLOB_PUBLICATION",
            "error_type":type(error).__name__,
            "http_status":int(error.code) if isinstance(error,urllib.error.HTTPError) else None,
            "owned_message":str(error)[:500] if type(error) is RuntimeError else None,
            "original_artifact":ORIGINAL,"download":DOWNLOAD_CAPTURE,
            "post_attempts":len(POST_ATTEMPTS),"verified_blob_count":len(PUBLISHED),
            "last_attempt":POST_ATTEMPTS[-1] if POST_ATTEMPTS else None,
            "last_attempt_outcome":("NOT_STARTED" if not POST_ATTEMPTS else
                "VERIFIED" if len(POST_ATTEMPTS)==len(PUBLISHED) else "UNKNOWN_OR_UNCONFIRMED_NO_RETRY"),
            "all_original_bytes_verified_before_writes":PREWRITE_AUTHORIZED,
            "original_archive_preserved":(OUT/"archive/FIXED_FIVE_VERIFIED_ORIGINAL.zip").is_file(),
            "original_artifact_requests":0,
            "wrapper_artifact_requests":DOWNLOAD_CAPTURE["artifact_api_requests"],"job_log_requests":0,"other_git_writes":0,
            "compiler_calls":0,"provider_calls":0,"runtime_calls":0,"test_calls":0,"target_calls":0,
            "automatic_retry":False}
        try:
            save_local("PUBLICATION_FAILURE.json",serial(record))
        except BaseException:
            pass
        try:
            emit("STOPPED",record)
        except BaseException:
            pass
        raise SystemExit(1)
