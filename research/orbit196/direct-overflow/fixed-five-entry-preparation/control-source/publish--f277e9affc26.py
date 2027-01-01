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
PACKET="research/checkpoints/root972-fixed-five3-evidence-publish1"
CONTROL=PACKET+"/ACTIVATE.json"
WORKFLOW=".github/workflows/research-root972-fixed-five3-evidence-publish1.yml"
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-root972-fixed-five3-evidence-publish1"
BASE_CONTEXT="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five3_v1"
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
PLAN_PIN=json.loads("{\"bytes\":74148,\"sha256\":\"7f19bfe6a70029101d79bc088489cf7074739de5d13a3cbb7b6167c1cf423285\",\"git_blob\":\"aa38250d3ee30ceff089425c17e5f3d74fcc143a\"}")
FIXED=json.loads("[{\"index\":1,\"source\":{\"bytes\":7953,\"sha256\":\"a31e28c6d08d4cb8d0fdcd3eeeb9ad500ee91da319ec69f888334f05d85dcd9a\",\"git_blob\":\"d763f5fc1b6482235e14553f21e68b75fb62ddab\"},\"module\":\"P196.Direct196Overflow.COneAOneFiveParentActual\",\"full\":{\"bytes\":1482,\"sha256\":\"01f27e284992077d3cf59e5703fc9fc6013e754af00358658c06d424663eccea\",\"git_blob\":\"b4a736a75d57017e85e271e199ef1e78a38644e2\"},\"imported\":{\"bytes\":212,\"sha256\":\"93c05b8a4a919cdbfcc6903d8d3f77e70e9ce47868b0a45bc874471d95470d01\",\"git_blob\":\"abf4d72f696eb2cf1a87d67cf84924c97ea6b090\"},\"events\":[1,0,2,1],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/01_d763f5fc/SOURCE.lean.txt\",\"pin\":{\"bytes\":7953,\"sha256\":\"a31e28c6d08d4cb8d0fdcd3eeeb9ad500ee91da319ec69f888334f05d85dcd9a\",\"git_blob\":\"d763f5fc1b6482235e14553f21e68b75fb62ddab\"}},\"imported_axiom\":{\"path\":\"inputs/targets/01_d763f5fc/IMPORTED.lean.txt\",\"pin\":{\"bytes\":212,\"sha256\":\"93c05b8a4a919cdbfcc6903d8d3f77e70e9ce47868b0a45bc874471d95470d01\",\"git_blob\":\"abf4d72f696eb2cf1a87d67cf84924c97ea6b090\"}},\"audit\":{\"path\":\"inputs/targets/01_d763f5fc/FULL.lean.txt\",\"pin\":{\"bytes\":1482,\"sha256\":\"01f27e284992077d3cf59e5703fc9fc6013e754af00358658c06d424663eccea\",\"git_blob\":\"b4a736a75d57017e85e271e199ef1e78a38644e2\"}},\"plan\":{\"path\":\"inputs/targets/01_d763f5fc/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":136497,\"sha256\":\"b990b1ff32703a889aa0adf2f4491e9e0f6fbe9ff6bd30fb96df83a383153a39\",\"git_blob\":\"81d874ec3a00c2c9de56b12bf69c6aef5dd16299\"}},\"peer\":{\"path\":\"inputs/targets/01_d763f5fc/SOURCE_PEER.json\",\"pin\":{\"bytes\":2123,\"sha256\":\"c04f7f0d0bccf167f29b94f334e9747ccfa59b22d7bf44f89a9b94759eb32328\",\"git_blob\":\"ca8125c74755ff69c8bfc3a8ef56f95803ac937f\"}},\"spec\":{\"path\":\"inputs/targets/01_d763f5fc/TARGET.json\",\"pin\":{\"bytes\":3030,\"sha256\":\"5016c88c820cef325ccb1d79e245ebf41a08ca065a907efd9cb92d372b845aeb\",\"git_blob\":\"6fd511119cf8c2524fffbea6ad2d6187a2bb2ab7\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneAOneFiveParentActual\",\"enabled\":false,\"activation_authority\":\"ONLY_EXACT_ROOT_FIXED_FIVE_QUEUE3\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneAOneFiveParentActual.olean\",\"public_theorem_declarations\":1,\"predicate_declarations\":0,\"literal_declarations\":1,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"81d874ec3a00c2c9de56b12bf69c6aef5dd16299\",\"source_review_packet\":\"ca8125c74755ff69c8bfc3a8ef56f95803ac937f\",\"source_review_status\":\"CLOSED_SOURCE_API_ONLY\",\"source_path\":\"P196/Direct196Overflow/COneAOneFiveParentActual.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneAOneFiveParentActual.lean\",\"source_pin\":[7953,\"a31e28c6d08d4cb8d0fdcd3eeeb9ad500ee91da319ec69f888334f05d85dcd9a\"],\"source_git_sha1\":\"d763f5fc1b6482235e14553f21e68b75fb62ddab\",\"source_commands\":[\"#print axioms actual_c1a1_five_parents\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneFiveParentActual.actual_c1a1_five_parents\"]],\"source_imports\":[\"Lean\",\"P196.Direct196Overflow.ZeroGapASecondActual\",\"P196.Direct196Overflow.ActualPrefixFromTwo\",\"P196.Direct196Overflow.COneAOneFiveParentFinite\"],\"imported_axiom_path\":\"audits/COneAOneFiveParentActualImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneAOneFiveParentActualImportedAxioms.lean\",\"imported_axiom_pin\":[212,\"93c05b8a4a919cdbfcc6903d8d3f77e70e9ce47868b0a45bc874471d95470d01\"],\"imported_axiom_git_sha1\":\"abf4d72f696eb2cf1a87d67cf84924c97ea6b090\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneAOneFiveParentActual.actual_c1a1_five_parents\",\"#print axioms Direct196Overflow.COneAOneFiveParentActual.actual_c1a1_five_parents\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneAOneFiveParentActual.actual_c1a1_five_parents\"],[\"axioms\",\"Direct196Overflow.COneAOneFiveParentActual.actual_c1a1_five_parents\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneAOneFiveParentActual\"],\"audit_path\":\"audits/COneAOneFiveParentActualFullAudit.lean\",\"audit_relative_path\":\"audits/COneAOneFiveParentActualFullAudit.lean\",\"audit_pin\":[1482,\"01f27e284992077d3cf59e5703fc9fc6013e754af00358658c06d424663eccea\"],\"audit_git_sha1\":\"b4a736a75d57017e85e271e199ef1e78a38644e2\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneAOneFiveParentActual.actual_c1a1_five_parents\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneFiveParentActual.actual_c1a1_five_parents\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneAOneFiveParentActual\"],\"ordered_native_events\":[1,0,2,1]}},{\"index\":2,\"source\":{\"bytes\":11670,\"sha256\":\"793b6604d3357a6c9426db14c2fe32490349e6e223139f110b214ca7fbba83a6\",\"git_blob\":\"e2d2c53fad7ac81f1690fe213d918a6cb264dd76\"},\"module\":\"P196.Direct196Overflow.COneAOneG42PairedHistory\",\"full\":{\"bytes\":1848,\"sha256\":\"21defd1fd2e4a36f2491ab35295827789ad1fa33e6027db8efa29af28e10129f\",\"git_blob\":\"8a2a4f420223dd61ca5c6e27344fe11fea37e323\"},\"imported\":{\"bytes\":214,\"sha256\":\"7cc8c33c36b4654c296094dcb9e74584463734ce34030528fa3d61cfea0e2630\",\"git_blob\":\"8f67ec8e5790dd23e1100e592d2b0e92f26fce22\"},\"events\":[1,0,2,1],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/02_e2d2c53f/SOURCE.lean.txt\",\"pin\":{\"bytes\":11670,\"sha256\":\"793b6604d3357a6c9426db14c2fe32490349e6e223139f110b214ca7fbba83a6\",\"git_blob\":\"e2d2c53fad7ac81f1690fe213d918a6cb264dd76\"}},\"imported_axiom\":{\"path\":\"inputs/targets/02_e2d2c53f/IMPORTED.lean.txt\",\"pin\":{\"bytes\":214,\"sha256\":\"7cc8c33c36b4654c296094dcb9e74584463734ce34030528fa3d61cfea0e2630\",\"git_blob\":\"8f67ec8e5790dd23e1100e592d2b0e92f26fce22\"}},\"audit\":{\"path\":\"inputs/targets/02_e2d2c53f/FULL.lean.txt\",\"pin\":{\"bytes\":1848,\"sha256\":\"21defd1fd2e4a36f2491ab35295827789ad1fa33e6027db8efa29af28e10129f\",\"git_blob\":\"8a2a4f420223dd61ca5c6e27344fe11fea37e323\"}},\"plan\":{\"path\":\"inputs/targets/02_e2d2c53f/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":138980,\"sha256\":\"7f3d9c6a17d3d155dd8521584bd0da19637e3ced5ea16b15acfaa391d42dedb5\",\"git_blob\":\"cd219f8317758f92ec3f8e4c92c3fcd080c1d0e8\"}},\"peer\":{\"path\":\"inputs/targets/02_e2d2c53f/SOURCE_PEER.json\",\"pin\":{\"bytes\":10434,\"sha256\":\"ded9b710345b3720b0b30b6e32040cc716de887f9b604cd275b006a4c586ce44\",\"git_blob\":\"075855353d6f5edd3c6079969a56094ec4644c8b\"}},\"spec\":{\"path\":\"inputs/targets/02_e2d2c53f/TARGET.json\",\"pin\":{\"bytes\":2939,\"sha256\":\"91c8c2da2dc84bca683026ed65e209e726b3cfb64f20dfb9ef632aaa86ac2eaf\",\"git_blob\":\"ab160df7671503063b935504f80f1c359175c777\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneAOneG42PairedHistory\",\"enabled\":false,\"activation_authority\":\"ONLY_EXACT_ROOT_FIXED_FIVE_QUEUE3\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneAOneG42PairedHistory.olean\",\"public_theorem_declarations\":1,\"predicate_declarations\":0,\"literal_declarations\":1,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"cd219f8317758f92ec3f8e4c92c3fcd080c1d0e8\",\"source_review_packet\":\"075855353d6f5edd3c6079969a56094ec4644c8b\",\"source_review_status\":\"CLOSED_SOURCE_API_ONLY\",\"source_path\":\"P196/Direct196Overflow/COneAOneG42PairedHistory.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneAOneG42PairedHistory.lean\",\"source_pin\":[11670,\"793b6604d3357a6c9426db14c2fe32490349e6e223139f110b214ca7fbba83a6\"],\"source_git_sha1\":\"e2d2c53fad7ac81f1690fe213d918a6cb264dd76\",\"source_commands\":[\"#print axioms actual_g42_paired_history\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG42PairedHistory.actual_g42_paired_history\"]],\"source_imports\":[\"Lean\",\"P196.Direct196Overflow.COneAOneG42G47EighthLower\"],\"imported_axiom_path\":\"audits/COneAOneG42PairedHistoryImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneAOneG42PairedHistoryImportedAxioms.lean\",\"imported_axiom_pin\":[214,\"7cc8c33c36b4654c296094dcb9e74584463734ce34030528fa3d61cfea0e2630\"],\"imported_axiom_git_sha1\":\"8f67ec8e5790dd23e1100e592d2b0e92f26fce22\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneAOneG42PairedHistory.actual_g42_paired_history\",\"#print axioms Direct196Overflow.COneAOneG42PairedHistory.actual_g42_paired_history\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneAOneG42PairedHistory.actual_g42_paired_history\"],[\"axioms\",\"Direct196Overflow.COneAOneG42PairedHistory.actual_g42_paired_history\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneAOneG42PairedHistory\"],\"audit_path\":\"audits/COneAOneG42PairedHistoryFullAudit.lean\",\"audit_relative_path\":\"audits/COneAOneG42PairedHistoryFullAudit.lean\",\"audit_pin\":[1848,\"21defd1fd2e4a36f2491ab35295827789ad1fa33e6027db8efa29af28e10129f\"],\"audit_git_sha1\":\"8a2a4f420223dd61ca5c6e27344fe11fea37e323\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneAOneG42PairedHistory.actual_g42_paired_history\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG42PairedHistory.actual_g42_paired_history\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneAOneG42PairedHistory\"],\"ordered_native_events\":[1,0,2,1]}},{\"index\":3,\"source\":{\"bytes\":21626,\"sha256\":\"b47b2ef53462c7d3662eab95726ba81d5f5b1d9ba851651bf5eb98aa19899a7d\",\"git_blob\":\"41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0\"},\"module\":\"P196.Direct196Overflow.COneAOneG47PairedHistory\",\"full\":{\"bytes\":3880,\"sha256\":\"a39f2b44fa4649483572d60e3040e4f2f2ba1e29c35a5c8babc11df2eced173b\",\"git_blob\":\"1331e4ae87ed614ebe799c308d573420ec1540af\"},\"imported\":{\"bytes\":522,\"sha256\":\"59f82491171dfd247bfcc7a5b75aa116f12569f067d93aae0c0a53f425a7618f\",\"git_blob\":\"4cdee8f27416abe62ed0891153cd179f46451558\"},\"events\":[3,0,6,3],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/03_41c82a15/SOURCE.lean.txt\",\"pin\":{\"bytes\":21626,\"sha256\":\"b47b2ef53462c7d3662eab95726ba81d5f5b1d9ba851651bf5eb98aa19899a7d\",\"git_blob\":\"41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0\"}},\"imported_axiom\":{\"path\":\"inputs/targets/03_41c82a15/IMPORTED.lean.txt\",\"pin\":{\"bytes\":522,\"sha256\":\"59f82491171dfd247bfcc7a5b75aa116f12569f067d93aae0c0a53f425a7618f\",\"git_blob\":\"4cdee8f27416abe62ed0891153cd179f46451558\"}},\"audit\":{\"path\":\"inputs/targets/03_41c82a15/FULL.lean.txt\",\"pin\":{\"bytes\":3880,\"sha256\":\"a39f2b44fa4649483572d60e3040e4f2f2ba1e29c35a5c8babc11df2eced173b\",\"git_blob\":\"1331e4ae87ed614ebe799c308d573420ec1540af\"}},\"plan\":{\"path\":\"inputs/targets/03_41c82a15/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":145665,\"sha256\":\"696418806a8eca45a9f6a85a916aa83b58ae7f9f9dcd99f55882c2c51728a9a7\",\"git_blob\":\"cbb55401ca0d521b4f2437e1fdc23f3e5ca1c7c4\"}},\"peer\":{\"path\":\"inputs/targets/03_41c82a15/SOURCE_PEER.json\",\"pin\":{\"bytes\":2342,\"sha256\":\"8be021b032ba2c3d3f8c5e3dec5c8f68fab5a32e59ac7e4740febe7535c27f69\",\"git_blob\":\"b32c883c1d18b183bbacaa3fd0f31a36b7bbfad2\"}},\"spec\":{\"path\":\"inputs/targets/03_41c82a15/TARGET.json\",\"pin\":{\"bytes\":4401,\"sha256\":\"b6d56bf3626d213571694f2759d59e6f6c9ae704d25ae9f3941d72a3ed3f402b\",\"git_blob\":\"3ef9a3f7de78fe9fed916ba04f5a320dcfa7c514\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneAOneG47PairedHistory\",\"enabled\":false,\"activation_authority\":\"ONLY_EXACT_ROOT_FIXED_FIVE_QUEUE3\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneAOneG47PairedHistory.olean\",\"public_theorem_declarations\":2,\"predicate_declarations\":1,\"literal_declarations\":3,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"cbb55401ca0d521b4f2437e1fdc23f3e5ca1c7c4\",\"source_review_packet\":\"b32c883c1d18b183bbacaa3fd0f31a36b7bbfad2\",\"source_review_status\":\"CLOSED_SOURCE_API_ONLY\",\"source_path\":\"P196/Direct196Overflow/COneAOneG47PairedHistory.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneAOneG47PairedHistory.lean\",\"source_pin\":[21626,\"b47b2ef53462c7d3662eab95726ba81d5f5b1d9ba851651bf5eb98aa19899a7d\"],\"source_git_sha1\":\"41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0\",\"source_commands\":[\"#print axioms G47PairedHistoryAt\",\"#print axioms actual_g47_paired_history\",\"#print axioms actual_g47_paired_successor\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG47PairedHistory.G47PairedHistoryAt\"],[\"axioms\",\"Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_history\"],[\"axioms\",\"Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_successor\"]],\"source_imports\":[\"P196.Direct196Overflow.COneAOneG42G47EighthLower\",\"P196.Direct196Overflow.COneOnePairedNine\"],\"imported_axiom_path\":\"audits/COneAOneG47PairedHistoryImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneAOneG47PairedHistoryImportedAxioms.lean\",\"imported_axiom_pin\":[522,\"59f82491171dfd247bfcc7a5b75aa116f12569f067d93aae0c0a53f425a7618f\"],\"imported_axiom_git_sha1\":\"4cdee8f27416abe62ed0891153cd179f46451558\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneAOneG47PairedHistory.G47PairedHistoryAt\",\"#print axioms Direct196Overflow.COneAOneG47PairedHistory.G47PairedHistoryAt\",\"#check Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_history\",\"#print axioms Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_history\",\"#check Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_successor\",\"#print axioms Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_successor\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneAOneG47PairedHistory.G47PairedHistoryAt\"],[\"axioms\",\"Direct196Overflow.COneAOneG47PairedHistory.G47PairedHistoryAt\"],[\"check\",\"Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_history\"],[\"axioms\",\"Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_history\"],[\"check\",\"Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_successor\"],[\"axioms\",\"Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_successor\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneAOneG47PairedHistory\"],\"audit_path\":\"audits/COneAOneG47PairedHistoryFullAudit.lean\",\"audit_relative_path\":\"audits/COneAOneG47PairedHistoryFullAudit.lean\",\"audit_pin\":[3880,\"a39f2b44fa4649483572d60e3040e4f2f2ba1e29c35a5c8babc11df2eced173b\"],\"audit_git_sha1\":\"1331e4ae87ed614ebe799c308d573420ec1540af\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneAOneG47PairedHistory.G47PairedHistoryAt\",\"#print axioms Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_history\",\"#print axioms Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_successor\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG47PairedHistory.G47PairedHistoryAt\"],[\"axioms\",\"Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_history\"],[\"axioms\",\"Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_successor\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneAOneG47PairedHistory\"],\"ordered_native_events\":[3,0,6,3]}},{\"index\":4,\"source\":{\"bytes\":2712,\"sha256\":\"68bfbc3f5624a68a67a91bf2f8b992089bb066a842c414c884e3f9fbff81b001\",\"git_blob\":\"c29fcf45f47990a4db0651b446ef437cec6319c7\"},\"module\":\"P196.Direct196Overflow.COneAOneG42EightGrandparentsFinite\",\"full\":{\"bytes\":1319,\"sha256\":\"1d7d2cb4e2520bbdd2f960feb9163af4c92954bbda7f559c9f7e2ed1727801bd\",\"git_blob\":\"33f2bf54338641587ebc969122aa5bbfd1baae29\"},\"imported\":{\"bytes\":550,\"sha256\":\"2e74b7eb02451c766bd9d3acf38b4ddc40d42067e94f1a44970cbc1df1ab746a\",\"git_blob\":\"f03a35ed2a827310cefe3ddf40cb9e1515f046a2\"},\"events\":[3,0,6,3],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/04_c29fcf45/SOURCE.lean.txt\",\"pin\":{\"bytes\":2712,\"sha256\":\"68bfbc3f5624a68a67a91bf2f8b992089bb066a842c414c884e3f9fbff81b001\",\"git_blob\":\"c29fcf45f47990a4db0651b446ef437cec6319c7\"}},\"imported_axiom\":{\"path\":\"inputs/targets/04_c29fcf45/IMPORTED.lean.txt\",\"pin\":{\"bytes\":550,\"sha256\":\"2e74b7eb02451c766bd9d3acf38b4ddc40d42067e94f1a44970cbc1df1ab746a\",\"git_blob\":\"f03a35ed2a827310cefe3ddf40cb9e1515f046a2\"}},\"audit\":{\"path\":\"inputs/targets/04_c29fcf45/FULL.lean.txt\",\"pin\":{\"bytes\":1319,\"sha256\":\"1d7d2cb4e2520bbdd2f960feb9163af4c92954bbda7f559c9f7e2ed1727801bd\",\"git_blob\":\"33f2bf54338641587ebc969122aa5bbfd1baae29\"}},\"plan\":{\"path\":\"inputs/targets/04_c29fcf45/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":27446,\"sha256\":\"275bb0e80f54d6b5576460d92b688ecb3fb0d861b539f7b314a971ba1230f8c1\",\"git_blob\":\"ca3eac3fd5eb9aa0d22bd7fa47bf67373af90b8e\"}},\"peer\":{\"path\":\"inputs/targets/04_c29fcf45/SOURCE_PEER.json\",\"pin\":{\"bytes\":1655,\"sha256\":\"dd31171880db1035360e036bfbccc137ceac5ddf94112229bc9cf666762817de\",\"git_blob\":\"4c9fbd13b4fb63fbb56bfde848e246c1f1e623ea\"}},\"spec\":{\"path\":\"inputs/targets/04_c29fcf45/TARGET.json\",\"pin\":{\"bytes\":4539,\"sha256\":\"c0ae808be7ba29ff3830a7dbcf8654ec47458046f2b036098df38f51331d9ea5\",\"git_blob\":\"4ab7e3c7c08477534ba6bdbc9e457cf2e1420b77\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneAOneG42EightGrandparentsFinite\",\"enabled\":false,\"activation_authority\":\"ONLY_EXACT_ROOT_FIXED_FIVE_QUEUE3\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneAOneG42EightGrandparentsFinite.olean\",\"public_theorem_declarations\":1,\"predicate_declarations\":2,\"literal_declarations\":3,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"ca3eac3fd5eb9aa0d22bd7fa47bf67373af90b8e\",\"source_review_packet\":\"4c9fbd13b4fb63fbb56bfde848e246c1f1e623ea\",\"source_review_status\":\"PASS_DISTINCT_SOURCE_API_REVIEW\",\"source_path\":\"P196/Direct196Overflow/COneAOneG42EightGrandparentsFinite.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneAOneG42EightGrandparentsFinite.lean\",\"source_pin\":[2712,\"68bfbc3f5624a68a67a91bf2f8b992089bb066a842c414c884e3f9fbff81b001\"],\"source_git_sha1\":\"c29fcf45f47990a4db0651b446ef437cec6319c7\",\"source_commands\":[\"#print axioms EightJHeads\",\"#print axioms filteredPredecessors\",\"#print axioms eight_of_five_back\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.EightJHeads\"],[\"axioms\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.filteredPredecessors\"],[\"axioms\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.eight_of_five_back\"]],\"source_imports\":[\"P196.Agent104P620Witness.FastInverse\",\"P196.Agent124ForwardInvariant.A124W3Tree\"],\"imported_axiom_path\":\"audits/COneAOneG42EightGrandparentsFiniteImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneAOneG42EightGrandparentsFiniteImportedAxioms.lean\",\"imported_axiom_pin\":[550,\"2e74b7eb02451c766bd9d3acf38b4ddc40d42067e94f1a44970cbc1df1ab746a\"],\"imported_axiom_git_sha1\":\"f03a35ed2a827310cefe3ddf40cb9e1515f046a2\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneAOneG42EightGrandparentsFinite.EightJHeads\",\"#print axioms Direct196Overflow.COneAOneG42EightGrandparentsFinite.EightJHeads\",\"#check Direct196Overflow.COneAOneG42EightGrandparentsFinite.filteredPredecessors\",\"#print axioms Direct196Overflow.COneAOneG42EightGrandparentsFinite.filteredPredecessors\",\"#check Direct196Overflow.COneAOneG42EightGrandparentsFinite.eight_of_five_back\",\"#print axioms Direct196Overflow.COneAOneG42EightGrandparentsFinite.eight_of_five_back\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.EightJHeads\"],[\"axioms\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.EightJHeads\"],[\"check\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.filteredPredecessors\"],[\"axioms\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.filteredPredecessors\"],[\"check\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.eight_of_five_back\"],[\"axioms\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.eight_of_five_back\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneAOneG42EightGrandparentsFinite\"],\"audit_path\":\"audits/COneAOneG42EightGrandparentsFiniteFullAudit.lean\",\"audit_relative_path\":\"audits/COneAOneG42EightGrandparentsFiniteFullAudit.lean\",\"audit_pin\":[1319,\"1d7d2cb4e2520bbdd2f960feb9163af4c92954bbda7f559c9f7e2ed1727801bd\"],\"audit_git_sha1\":\"33f2bf54338641587ebc969122aa5bbfd1baae29\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneAOneG42EightGrandparentsFinite.EightJHeads\",\"#print axioms Direct196Overflow.COneAOneG42EightGrandparentsFinite.filteredPredecessors\",\"#print axioms Direct196Overflow.COneAOneG42EightGrandparentsFinite.eight_of_five_back\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.EightJHeads\"],[\"axioms\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.filteredPredecessors\"],[\"axioms\",\"Direct196Overflow.COneAOneG42EightGrandparentsFinite.eight_of_five_back\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneAOneG42EightGrandparentsFinite\"],\"ordered_native_events\":[3,0,6,3]}},{\"index\":5,\"source\":{\"bytes\":2372,\"sha256\":\"314b5366e8b166f3910d4dc7b35bec465e0d6025e63150b86398cce525ebe89e\",\"git_blob\":\"00210b496b9558d6cdaabf160ea7ea06b955fde5\"},\"module\":\"P196.Direct196Overflow.COneAOneG47ParentFinite\",\"full\":{\"bytes\":1050,\"sha256\":\"a84906bc15f2d1bd7e40e3d795b929cd68e73b645e28188ed12699fc70e9326c\",\"git_blob\":\"3d04291ac07427a0e08fc9ee46b46fca75370415\"},\"imported\":{\"bytes\":481,\"sha256\":\"ec934bfd91f21649f05dcfc18484b101f25c0330f0e37b6e335c7c1d9d4fa2ed\",\"git_blob\":\"cec6aea9b8d872c3ea8f90f83b42024ed677b145\"},\"events\":[3,0,6,3],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/05_00210b49/SOURCE.lean.txt\",\"pin\":{\"bytes\":2372,\"sha256\":\"314b5366e8b166f3910d4dc7b35bec465e0d6025e63150b86398cce525ebe89e\",\"git_blob\":\"00210b496b9558d6cdaabf160ea7ea06b955fde5\"}},\"imported_axiom\":{\"path\":\"inputs/targets/05_00210b49/IMPORTED.lean.txt\",\"pin\":{\"bytes\":481,\"sha256\":\"ec934bfd91f21649f05dcfc18484b101f25c0330f0e37b6e335c7c1d9d4fa2ed\",\"git_blob\":\"cec6aea9b8d872c3ea8f90f83b42024ed677b145\"}},\"audit\":{\"path\":\"inputs/targets/05_00210b49/FULL.lean.txt\",\"pin\":{\"bytes\":1050,\"sha256\":\"a84906bc15f2d1bd7e40e3d795b929cd68e73b645e28188ed12699fc70e9326c\",\"git_blob\":\"3d04291ac07427a0e08fc9ee46b46fca75370415\"}},\"plan\":{\"path\":\"inputs/targets/05_00210b49/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":27953,\"sha256\":\"f4b195efd8b258547c50046a2e478c179afa3accebcf458e6336083130276dcb\",\"git_blob\":\"f6020a7ae3a944a7153bab989d0b8bd521c566be\"}},\"peer\":{\"path\":\"inputs/targets/05_00210b49/SOURCE_PEER.json\",\"pin\":{\"bytes\":2492,\"sha256\":\"a4f6cef8b1299d35fee2dbb9e401c32da0ee422126668f4efb3a7f57a102c4fa\",\"git_blob\":\"9c9f1c2488aa59ef6cb3523586cd61635a8cd5e6\"}},\"spec\":{\"path\":\"inputs/targets/05_00210b49/TARGET.json\",\"pin\":{\"bytes\":4221,\"sha256\":\"f267b5ba04667df7d79efebef4296e24bc9ee8adcc7827264b8d4ee6bc81d75b\",\"git_blob\":\"3f440335ae23d8c470b6c46f840ced6d721c7cbf\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneAOneG47ParentFinite\",\"enabled\":false,\"activation_authority\":\"ONLY_EXACT_ROOT_FIXED_FIVE_QUEUE3\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneAOneG47ParentFinite.olean\",\"public_theorem_declarations\":1,\"predicate_declarations\":2,\"literal_declarations\":3,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"f6020a7ae3a944a7153bab989d0b8bd521c566be\",\"source_review_packet\":\"9c9f1c2488aa59ef6cb3523586cd61635a8cd5e6\",\"source_review_status\":\"CLOSED_SOURCE_API_ONLY\",\"source_path\":\"P196/Direct196Overflow/COneAOneG47ParentFinite.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneAOneG47ParentFinite.lean\",\"source_pin\":[2372,\"314b5366e8b166f3910d4dc7b35bec465e0d6025e63150b86398cce525ebe89e\"],\"source_git_sha1\":\"00210b496b9558d6cdaabf160ea7ea06b955fde5\",\"source_commands\":[\"#print axioms FourParentHeads\",\"#print axioms filteredPredecessors\",\"#print axioms four_of_three_back\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG47ParentFinite.FourParentHeads\"],[\"axioms\",\"Direct196Overflow.COneAOneG47ParentFinite.filteredPredecessors\"],[\"axioms\",\"Direct196Overflow.COneAOneG47ParentFinite.four_of_three_back\"]],\"source_imports\":[\"P196.Agent104P620Witness.FastInverse\",\"P196.Agent124ForwardInvariant.A124W3Tree\"],\"imported_axiom_path\":\"audits/COneAOneG47ParentFiniteImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneAOneG47ParentFiniteImportedAxioms.lean\",\"imported_axiom_pin\":[481,\"ec934bfd91f21649f05dcfc18484b101f25c0330f0e37b6e335c7c1d9d4fa2ed\"],\"imported_axiom_git_sha1\":\"cec6aea9b8d872c3ea8f90f83b42024ed677b145\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneAOneG47ParentFinite.FourParentHeads\",\"#print axioms Direct196Overflow.COneAOneG47ParentFinite.FourParentHeads\",\"#check Direct196Overflow.COneAOneG47ParentFinite.filteredPredecessors\",\"#print axioms Direct196Overflow.COneAOneG47ParentFinite.filteredPredecessors\",\"#check Direct196Overflow.COneAOneG47ParentFinite.four_of_three_back\",\"#print axioms Direct196Overflow.COneAOneG47ParentFinite.four_of_three_back\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneAOneG47ParentFinite.FourParentHeads\"],[\"axioms\",\"Direct196Overflow.COneAOneG47ParentFinite.FourParentHeads\"],[\"check\",\"Direct196Overflow.COneAOneG47ParentFinite.filteredPredecessors\"],[\"axioms\",\"Direct196Overflow.COneAOneG47ParentFinite.filteredPredecessors\"],[\"check\",\"Direct196Overflow.COneAOneG47ParentFinite.four_of_three_back\"],[\"axioms\",\"Direct196Overflow.COneAOneG47ParentFinite.four_of_three_back\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneAOneG47ParentFinite\"],\"audit_path\":\"audits/COneAOneG47ParentFiniteFullAudit.lean\",\"audit_relative_path\":\"audits/COneAOneG47ParentFiniteFullAudit.lean\",\"audit_pin\":[1050,\"a84906bc15f2d1bd7e40e3d795b929cd68e73b645e28188ed12699fc70e9326c\"],\"audit_git_sha1\":\"3d04291ac07427a0e08fc9ee46b46fca75370415\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneAOneG47ParentFinite.FourParentHeads\",\"#print axioms Direct196Overflow.COneAOneG47ParentFinite.filteredPredecessors\",\"#print axioms Direct196Overflow.COneAOneG47ParentFinite.four_of_three_back\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneG47ParentFinite.FourParentHeads\"],[\"axioms\",\"Direct196Overflow.COneAOneG47ParentFinite.filteredPredecessors\"],[\"axioms\",\"Direct196Overflow.COneAOneG47ParentFinite.four_of_three_back\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneAOneG47ParentFinite\"],\"ordered_native_events\":[3,0,6,3]}}]")
STAGES=["compile","default_replay","imported_axiom_audit","full_literal_audit"]
NATIVE_PATHS=json.loads("{\"adapter\":\"controls/queue_runner.py\",\"config\":\"CONFIG.local.json\",\"guard\":\"inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json\",\"input_map\":\"@OUT/INPUT_MAP.json\",\"policy\":\"controls/queue_policy.py\",\"authority\":\"controls/queue_authority.py\",\"finalizer\":\"controls/queue_finalizer.py\",\"selection\":\"inputs/QUEUE_SELECTION.json\",\"provider_plan\":\"inputs/PROVIDER_PLAN.json\"}")
KNOWN_NATIVE_CODE=json.loads("{\"adapter\":{\"bytes\":56979,\"sha256\":\"a4936dccc6bf8eeebbba9200aa6ccac4de2bdb67f355254b02ae3921252d6e1c\",\"git_blob\":\"2d854e1744523d4f42a79e3b35bee79a1023aedb\"},\"config\":{\"bytes\":222443,\"sha256\":\"8e2d42f5722ef0183520e0e5d1775177cfff3c02ebb2cbf0e3de5f7f3032aaf7\",\"git_blob\":\"5fb0745959bf6e60b83804b97db27aefe8a32a41\"},\"guard\":{\"bytes\":178837,\"sha256\":\"17c3cc365e80cf62d9ae933a0999c0bbf01baf7f1a854b9f70dfd33e3c81fb4e\",\"git_blob\":\"75ca5508ba9195e873dc92092c4629e40166e8be\"},\"input_map\":{\"bytes\":119438,\"sha256\":\"38127b2eb62ed0363e274c6e3696f370a7dcea4ca1cf9403c5bdba948ade3220\",\"git_blob\":\"39a1e0ebb840f577550124b52d1286034624a294\"},\"policy\":{\"bytes\":8246,\"sha256\":\"2543484273932b48736fb9c768fac21e4187f32fed7201466ed7ee07aed67cab\",\"git_blob\":\"04454ac2427418076469f7372a5f6a8c85edd5cb\"},\"authority\":{\"bytes\":26610,\"sha256\":\"01275af456ee06f96f31d7b0b4e0ffb57e5f3102aa909b5d41a9c0b5695908bd\",\"git_blob\":\"d0699e69ab396c578e5e94bfe4424f5927cc6569\"},\"finalizer\":{\"bytes\":3879,\"sha256\":\"aaeb90e916e6e47c80aa99b497cd9bcd208b503b8e73ad824652dc36820ad596\",\"git_blob\":\"f28363b67afe6a9397847827b40d51f552a7edb8\"},\"selection\":{\"bytes\":49275,\"sha256\":\"4c9dd923f8d44896d352cba2c18c769da4d09f658b2c07e46af09fcd18451154\",\"git_blob\":\"e37fb108d73d8b1917297610882ff5c9640eb2b8\"},\"provider_plan\":{\"bytes\":236847,\"sha256\":\"6c8bf27b7b3080c2a9bef4aa37deb485051a1bbca774136681c67506666b7ad8\",\"git_blob\":\"5110a478ff89d3b211ddb70fa2e241c9845dd900\"}}")
NATIVE_PROFILE=json.loads("{\"workflow\":\".github/workflows/research-root972-fixed-five-queue3-once.yml\",\"packet\":\"research/checkpoints/root972-fixed-five-queue3-once\",\"output_prefix\":\"p196-root972-fixed-five-queue3-once-\",\"original_counts\":[14,8,18],\"additional_transport_count\":10,\"qualification\":\"Original queue3 evidence layout, all50 mandatory preflights and frozen controls. Exact original partial outcomes retained.\"}")
ORIGINAL_PREFLIGHTS=json.loads("[{\"directory\":\"pure_original_preflight\",\"count\":14},{\"directory\":\"pure_donor_preflight\",\"count\":8},{\"directory\":\"pure_fixed_queue_preflight\",\"count\":18},{\"directory\":\"pure_staged_transport_preflight\",\"count\":10}]")
WRITE_POLICY=json.loads("{\"repository\":\"taco-jpg/p196-algorithm\",\"method\":\"POST\",\"endpoint\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs\",\"encoding\":\"base64\",\"maximum_original_roles\":98,\"maximum_post_attempts_including_manifest\":99,\"deduplicate_identical_raw_bytes\":true,\"manifest_last\":true,\"all_original_members_verified_before_first_post\":true,\"whole_git_blob_readback_after_each_post\":true,\"automatic_retry\":false,\"unknown_outcome\":\"STOP_NO_RETRY_PRESERVE_ATTEMPT\",\"other_git_writes\":0,\"object_qualification\":\"PUBLISH_ONLY_ORIGINAL_FOUR_GATE_ACCEPTED_OBJECTS_QUALIFIED_BY_THE_ORIGINAL_QUEUE_AND_EXACT_PROMOTION\"}")
LIMITS=json.loads("{\"archive_entries\":1024,\"archive_total_raw_bytes\":134217728,\"member_raw_bytes\":16777216,\"member_path_bytes\":1024,\"publication_manifest_bytes\":1048576,\"total_selected_original_bytes\":33554432,\"post_response_bytes\":65536,\"controlled_terminal_bytes\":65536}")
IO_POLICY=json.loads("{\"git_blob_posts_maximum\":99,\"other_git_writes\":0,\"original_artifact_download_requests\":1,\"wrapper_artifact_download_requests\":0,\"job_log_requests\":0,\"compiler_calls\":0,\"provider_calls\":0,\"runtime_calls\":0,\"test_calls\":0,\"target_calls\":0,\"automatic_retry\":false}")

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
    """One exact original-artifact GET; no original-job log request or automatic retry."""
    DOWNLOAD_CAPTURE["artifact_api_requests"]+=1
    need(DOWNLOAD_CAPTURE["artifact_api_requests"]==1,"Original artifact request budget exceeded")
    req=urllib.request.Request(API+"/actions/artifacts/"+str(ARTIFACT)+"/zip",
        headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json"})
    try:
        with urllib.request.build_opener(NoRedirect).open(req,timeout=120) as response:
            data=response.read(SIZE+1)
    except urllib.error.HTTPError as exc:
        need(exc.code in (301,302,303,307,308),"Artifact download did not return a redirect")
        url=exc.headers.get("Location","")
        parsed=urllib.parse.urlsplit(url)
        need(parsed.scheme=="https" and bool(parsed.hostname),"Invalid artifact redirect")
        DOWNLOAD_CAPTURE["signed_download_requests"]=1
        # The signed-host request deliberately has no GitHub authorization header.
        with urllib.request.urlopen(urllib.request.Request(url),timeout=180) as response:
            data=response.read(SIZE+1)
    need(len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST,"Archive size/digest differs")
    return data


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
    rows=[];root="fixed_five_native_queue3_v1";context="local_firstentry_646137_v2/contexts/fixed_five3_v1"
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
         "Original queue3 hosted plan or pure preflight counts differ")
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
    need(S["initial_provider_count"]==88 and len(S["targets"])==5 and
         P["provider_count"]==88 and P["pending_provider_count"]==0 and len(P["providers"])==88 and
         len(P["targets"])==5 and S["trace_scope"]=="CONSUMPTION_ONLY_NOT_A_PROVIDER",
         "Original88-provider queue union differs")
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
        "original_provider_count":88,"source_contracts_verified":5,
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
        need(ready["provider_count"]==88+len(prior_promotions) and
             len(ready["restored_accepted_objects"])==ready["provider_count"] and
             len(ready["context_files"])==191+len(prior_promotions),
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
             base["source_order"]==sources and base["provider_count"]==88 and
             len(base["restored_accepted_objects"])==88 and len(base["context_files"])==191 and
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
        need(prior==queue["promotions"] and queue["final_provider_count"]==88+len(prior),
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
        "write_policy":WRITE_POLICY,"post_attempts":0,"original_artifact_requests":1,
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
        "every_post_has_whole_readback":True,"original_artifact_requests":1,
        "wrapper_artifact_requests":0,"original_job_log_requests":0,"other_git_writes":0,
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
            "original_artifact_requests":DOWNLOAD_CAPTURE["artifact_api_requests"],
            "wrapper_artifact_requests":0,"job_log_requests":0,"other_git_writes":0,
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
