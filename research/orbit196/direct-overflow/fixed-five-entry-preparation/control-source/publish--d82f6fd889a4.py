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
PACKET="research/checkpoints/root972-fixed-five-evidence-publish1"
CONTROL=PACKET+"/ACTIVATE.json"
WORKFLOW=".github/workflows/research-root972-fixed-five-evidence-publish1.yml"
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-root972-fixed-five-evidence-publish1"
BASE_CONTEXT="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five_v1"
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
PLAN_PIN=json.loads("{\"bytes\":64131,\"sha256\":\"1469fa6061cd43252cdea99c703de7a1f30bad12ec5fdb5cc37413888284a77d\",\"git_blob\":\"b9dfc393d89ba3a4daa7a7e5565e715470fe08b9\"}")
FIXED=json.loads("[{\"index\":1,\"source\":{\"bytes\":3273,\"sha256\":\"9bd91a261bec876d2a4a67a9047449eb8d3fb836e29d588d0d18edb922588d39\",\"git_blob\":\"4f713ce24b7362d985a5bd3d0178d1f714734bb3\"},\"module\":\"P196.Direct196Overflow.BActualFourEighteenFiveHighBlockAll\",\"full\":{\"bytes\":551,\"sha256\":\"971f7647ea4c09f805f9377d49b018d426df34b2de4af79d6f177245e64c5e13\",\"git_blob\":\"dce84156e51a340276db522d3a8cb55b09a068c6\"},\"imported\":{\"bytes\":291,\"sha256\":\"496462b77f6300184e91366f3552f5ba36d4855b691960d54c512c267108c17a\",\"git_blob\":\"a1f784ad2edc18773d49e51db972b48f5a53ae59\"},\"events\":[1,0,2,1],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/01_4f713ce2/SOURCE.lean.txt\",\"pin\":{\"bytes\":3273,\"sha256\":\"9bd91a261bec876d2a4a67a9047449eb8d3fb836e29d588d0d18edb922588d39\",\"git_blob\":\"4f713ce24b7362d985a5bd3d0178d1f714734bb3\"}},\"imported_axiom\":{\"path\":\"inputs/targets/01_4f713ce2/IMPORTED.lean.txt\",\"pin\":{\"bytes\":291,\"sha256\":\"496462b77f6300184e91366f3552f5ba36d4855b691960d54c512c267108c17a\",\"git_blob\":\"a1f784ad2edc18773d49e51db972b48f5a53ae59\"}},\"audit\":{\"path\":\"inputs/targets/01_4f713ce2/FULL.lean.txt\",\"pin\":{\"bytes\":551,\"sha256\":\"971f7647ea4c09f805f9377d49b018d426df34b2de4af79d6f177245e64c5e13\",\"git_blob\":\"dce84156e51a340276db522d3a8cb55b09a068c6\"}},\"plan\":{\"path\":\"inputs/targets/01_4f713ce2/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":137524,\"sha256\":\"a3d656f81d30641c6bdd233cc28ca8e2b7ecbfbdf6936c3a511226fec0b0965f\",\"git_blob\":\"dd29139fd5acdca8e92e0c5506e95b7126ab3b3c\"}},\"peer\":{\"path\":\"inputs/targets/01_4f713ce2/SOURCE_PEER.json\",\"pin\":{\"bytes\":1998,\"sha256\":\"835cf8f221a226cc603181625e3f7d37d0e9173bc9b40bee740b07dbe90d5b9c\",\"git_blob\":\"b6f35e8cfb6125ac889e3df54c08cbf7b9f0572f\"}},\"spec\":{\"path\":\"inputs/targets/01_4f713ce2/TARGET.json\",\"pin\":{\"bytes\":3299,\"sha256\":\"f4a67c2678984098d079e7ce364dd1a767baf9f3f09cf0390e2340092915ff80\",\"git_blob\":\"c70b8056a633d03ef5ec0069dabc97ffbd48a056\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.BActualFourEighteenFiveHighBlockAll\",\"enabled\":false,\"activation_authority\":\"ONLY_EXACT_ROOT_FIXED_FIVE_QUEUE\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/BActualFourEighteenFiveHighBlockAll.olean\",\"public_theorem_declarations\":1,\"predicate_declarations\":0,\"literal_declarations\":1,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"dd29139fd5acdca8e92e0c5506e95b7126ab3b3c\",\"source_review_packet\":\"b6f35e8cfb6125ac889e3df54c08cbf7b9f0572f\",\"source_review_status\":\"PASS_SOURCE_API_REVIEW_ONLY\",\"ordered_native_events\":[1,0,2,1],\"source_path\":\"P196/Direct196Overflow/BActualFourEighteenFiveHighBlockAll.lean\",\"source_relative_path\":\"P196/Direct196Overflow/BActualFourEighteenFiveHighBlockAll.lean\",\"source_pin\":[3273,\"9bd91a261bec876d2a4a67a9047449eb8d3fb836e29d588d0d18edb922588d39\"],\"source_git_sha1\":\"4f713ce24b7362d985a5bd3d0178d1f714734bb3\",\"source_commands\":[\"#print axioms actual_four_eighteen_five_high_block_impossible\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.BActualFourEighteenFiveHighBlockAll.actual_four_eighteen_five_high_block_impossible\"]],\"source_imports\":[\"P196.Direct196Overflow.BActualFourEighteenFiveHighBlock\"],\"imported_axiom_path\":\"audits/BActualFourEighteenFiveHighBlockAllImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/BActualFourEighteenFiveHighBlockAllImportedAxioms.lean\",\"imported_axiom_pin\":[291,\"496462b77f6300184e91366f3552f5ba36d4855b691960d54c512c267108c17a\"],\"imported_axiom_git_sha1\":\"a1f784ad2edc18773d49e51db972b48f5a53ae59\",\"imported_axiom_commands\":[\"#check Direct196Overflow.BActualFourEighteenFiveHighBlockAll.actual_four_eighteen_five_high_block_impossible\",\"#print axioms Direct196Overflow.BActualFourEighteenFiveHighBlockAll.actual_four_eighteen_five_high_block_impossible\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.BActualFourEighteenFiveHighBlockAll.actual_four_eighteen_five_high_block_impossible\"],[\"axioms\",\"Direct196Overflow.BActualFourEighteenFiveHighBlockAll.actual_four_eighteen_five_high_block_impossible\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.BActualFourEighteenFiveHighBlockAll\"],\"audit_path\":\"audits/BActualFourEighteenFiveHighBlockAllFullAudit.lean\",\"audit_relative_path\":\"audits/BActualFourEighteenFiveHighBlockAllFullAudit.lean\",\"audit_pin\":[551,\"971f7647ea4c09f805f9377d49b018d426df34b2de4af79d6f177245e64c5e13\"],\"audit_git_sha1\":\"dce84156e51a340276db522d3a8cb55b09a068c6\",\"audit_commands\":[\"#print axioms Direct196Overflow.BActualFourEighteenFiveHighBlockAll.actual_four_eighteen_five_high_block_impossible\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.BActualFourEighteenFiveHighBlockAll.actual_four_eighteen_five_high_block_impossible\"]],\"audit_imports\":[\"P196.Direct196Overflow.BActualFourEighteenFiveHighBlockAll\"]}},{\"index\":2,\"source\":{\"bytes\":4090,\"sha256\":\"aaf900a4561ad95d4ca972a7edaa7332304182773b77d376f5a14ef76ec4f6c8\",\"git_blob\":\"d6ffaa829d3183f222733477c9484956cdc45aa3\"},\"module\":\"P196.Direct196Overflow.BNineSixteenTwelveFourCap\",\"full\":{\"bytes\":759,\"sha256\":\"ada25d8bf1d7e70fd2b35c80d8cbb648fef024596d56f32f274e08d08b87b12d\",\"git_blob\":\"beee5900c6333ac795bf73eb7b04035ace4b114a\"},\"imported\":{\"bytes\":412,\"sha256\":\"4916513fcec89ee6c9ffb59dcfbceb20f329a336ab3f6e4919c6ca8c2c36966e\",\"git_blob\":\"a2b46ef393423e3dc454eb213c6707c233d84360\"},\"events\":[2,0,4,2],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/02_d6ffaa82/SOURCE.lean.txt\",\"pin\":{\"bytes\":4090,\"sha256\":\"aaf900a4561ad95d4ca972a7edaa7332304182773b77d376f5a14ef76ec4f6c8\",\"git_blob\":\"d6ffaa829d3183f222733477c9484956cdc45aa3\"}},\"imported_axiom\":{\"path\":\"inputs/targets/02_d6ffaa82/IMPORTED.lean.txt\",\"pin\":{\"bytes\":412,\"sha256\":\"4916513fcec89ee6c9ffb59dcfbceb20f329a336ab3f6e4919c6ca8c2c36966e\",\"git_blob\":\"a2b46ef393423e3dc454eb213c6707c233d84360\"}},\"audit\":{\"path\":\"inputs/targets/02_d6ffaa82/FULL.lean.txt\",\"pin\":{\"bytes\":759,\"sha256\":\"ada25d8bf1d7e70fd2b35c80d8cbb648fef024596d56f32f274e08d08b87b12d\",\"git_blob\":\"beee5900c6333ac795bf73eb7b04035ace4b114a\"}},\"plan\":{\"path\":\"inputs/targets/02_d6ffaa82/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":139302,\"sha256\":\"aedd030463b83e1d880faf6a59d4efeabd5bdfc67f739283729fc8805149f6ab\",\"git_blob\":\"42fda7ab39199b1afe268069860a83db47898f04\"}},\"peer\":{\"path\":\"inputs/targets/02_d6ffaa82/SOURCE_PEER.json\",\"pin\":{\"bytes\":2304,\"sha256\":\"e53d1d290be2f356eebbe18d480165d3f7e2215bcd5737afdb3f5799e7fa3dfd\",\"git_blob\":\"e98197ebea5328ce01f77d97bfb6fee707929864\"}},\"spec\":{\"path\":\"inputs/targets/02_d6ffaa82/TARGET.json\",\"pin\":{\"bytes\":3841,\"sha256\":\"ecd26b76b599a33cc2b745f6e8ebf2bcc2ff3a902dafea7fbebd3472a5c33861\",\"git_blob\":\"45b0ef846885634a82d1ec48f1f14144eb5d61af\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.BNineSixteenTwelveFourCap\",\"enabled\":false,\"activation_authority\":\"ONLY_EXACT_ROOT_FIXED_FIVE_QUEUE\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/BNineSixteenTwelveFourCap.olean\",\"public_theorem_declarations\":2,\"predicate_declarations\":0,\"literal_declarations\":2,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"42fda7ab39199b1afe268069860a83db47898f04\",\"source_review_packet\":\"e98197ebea5328ce01f77d97bfb6fee707929864\",\"source_review_status\":\"PASS_SOURCE_API_REVIEW_ONLY\",\"ordered_native_events\":[2,0,4,2],\"source_path\":\"P196/Direct196Overflow/BNineSixteenTwelveFourCap.lean\",\"source_relative_path\":\"P196/Direct196Overflow/BNineSixteenTwelveFourCap.lean\",\"source_pin\":[4090,\"aaf900a4561ad95d4ca972a7edaa7332304182773b77d376f5a14ef76ec4f6c8\"],\"source_git_sha1\":\"d6ffaa829d3183f222733477c9484956cdc45aa3\",\"source_commands\":[\"#print axioms cached_single_predecessor\",\"#print axioms actual_nine_sixteen_twelve_four_impossible\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.BNineSixteenTwelveFourCap.cached_single_predecessor\"],[\"axioms\",\"Direct196Overflow.BNineSixteenTwelveFourCap.actual_nine_sixteen_twelve_four_impossible\"]],\"source_imports\":[\"Lean\",\"P196.Direct196Overflow.BActualFourEighteenFiveHighBlock\"],\"imported_axiom_path\":\"audits/BNineSixteenTwelveFourCapImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/BNineSixteenTwelveFourCapImportedAxioms.lean\",\"imported_axiom_pin\":[412,\"4916513fcec89ee6c9ffb59dcfbceb20f329a336ab3f6e4919c6ca8c2c36966e\"],\"imported_axiom_git_sha1\":\"a2b46ef393423e3dc454eb213c6707c233d84360\",\"imported_axiom_commands\":[\"#check Direct196Overflow.BNineSixteenTwelveFourCap.cached_single_predecessor\",\"#check Direct196Overflow.BNineSixteenTwelveFourCap.actual_nine_sixteen_twelve_four_impossible\",\"#print axioms Direct196Overflow.BNineSixteenTwelveFourCap.cached_single_predecessor\",\"#print axioms Direct196Overflow.BNineSixteenTwelveFourCap.actual_nine_sixteen_twelve_four_impossible\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.BNineSixteenTwelveFourCap.cached_single_predecessor\"],[\"check\",\"Direct196Overflow.BNineSixteenTwelveFourCap.actual_nine_sixteen_twelve_four_impossible\"],[\"axioms\",\"Direct196Overflow.BNineSixteenTwelveFourCap.cached_single_predecessor\"],[\"axioms\",\"Direct196Overflow.BNineSixteenTwelveFourCap.actual_nine_sixteen_twelve_four_impossible\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.BNineSixteenTwelveFourCap\"],\"audit_path\":\"audits/BNineSixteenTwelveFourCapFullAudit.lean\",\"audit_relative_path\":\"audits/BNineSixteenTwelveFourCapFullAudit.lean\",\"audit_pin\":[759,\"ada25d8bf1d7e70fd2b35c80d8cbb648fef024596d56f32f274e08d08b87b12d\"],\"audit_git_sha1\":\"beee5900c6333ac795bf73eb7b04035ace4b114a\",\"audit_commands\":[\"#print axioms Direct196Overflow.BNineSixteenTwelveFourCap.cached_single_predecessor\",\"#print axioms Direct196Overflow.BNineSixteenTwelveFourCap.actual_nine_sixteen_twelve_four_impossible\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.BNineSixteenTwelveFourCap.cached_single_predecessor\"],[\"axioms\",\"Direct196Overflow.BNineSixteenTwelveFourCap.actual_nine_sixteen_twelve_four_impossible\"]],\"audit_imports\":[\"P196.Direct196Overflow.BNineSixteenTwelveFourCap\"]}},{\"index\":3,\"source\":{\"bytes\":5118,\"sha256\":\"124b0f8f414c33051b3ea60d2be8269b2fcef0a4901144e69ff6a0587ea812d4\",\"git_blob\":\"0382f5497e8824105c94d5fe58310c170c4cfaa5\"},\"module\":\"P196.Direct196Overflow.COneAOneEighthNonzero\",\"full\":{\"bytes\":857,\"sha256\":\"5b80f29bfa83006cad18d17bf6da931135744fab437156fdb840bf83f552d1eb\",\"git_blob\":\"cafee803d55f2186768a97ec9e888553016432c3\"},\"imported\":{\"bytes\":356,\"sha256\":\"34f1594e21a3495e1db7692a2916c21d3e5eef55ef5a17eb0ef7857e6c93abb6\",\"git_blob\":\"eea1c2098511c42be4fb1f0f4a6b2873f4e76c0b\"},\"events\":[2,0,4,2],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/03_0382f549/SOURCE.lean.txt\",\"pin\":{\"bytes\":5118,\"sha256\":\"124b0f8f414c33051b3ea60d2be8269b2fcef0a4901144e69ff6a0587ea812d4\",\"git_blob\":\"0382f5497e8824105c94d5fe58310c170c4cfaa5\"}},\"imported_axiom\":{\"path\":\"inputs/targets/03_0382f549/IMPORTED.lean.txt\",\"pin\":{\"bytes\":356,\"sha256\":\"34f1594e21a3495e1db7692a2916c21d3e5eef55ef5a17eb0ef7857e6c93abb6\",\"git_blob\":\"eea1c2098511c42be4fb1f0f4a6b2873f4e76c0b\"}},\"audit\":{\"path\":\"inputs/targets/03_0382f549/FULL.lean.txt\",\"pin\":{\"bytes\":857,\"sha256\":\"5b80f29bfa83006cad18d17bf6da931135744fab437156fdb840bf83f552d1eb\",\"git_blob\":\"cafee803d55f2186768a97ec9e888553016432c3\"}},\"plan\":{\"path\":\"inputs/targets/03_0382f549/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":132570,\"sha256\":\"532b05528f0be40f994e309fe27427052987892f7acc0c193abb4489c7d03161\",\"git_blob\":\"610ce532b1d741a4d7aa8e0dd0e9fe09ca22e5ab\"}},\"peer\":{\"path\":\"inputs/targets/03_0382f549/SOURCE_PEER.json\",\"pin\":{\"bytes\":2372,\"sha256\":\"126fb71fff02d2d56e023f88b488059d2714babb0d70deb84cf3ad283923f17d\",\"git_blob\":\"defb3dcf490bcd61257ab244f952fd3ee9bba056\"}},\"spec\":{\"path\":\"inputs/targets/03_0382f549/TARGET.json\",\"pin\":{\"bytes\":3682,\"sha256\":\"dfa3efe3509ca28c8d29d8a4af7088bd3e62b8f5638f9cd4b4af54ca10ca7e99\",\"git_blob\":\"c4e4ba1be68dcef96c4df902039141482f526220\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneAOneEighthNonzero\",\"enabled\":false,\"activation_authority\":\"ONLY_EXACT_ROOT_FIXED_FIVE_QUEUE\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneAOneEighthNonzero.olean\",\"public_theorem_declarations\":2,\"predicate_declarations\":0,\"literal_declarations\":2,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"610ce532b1d741a4d7aa8e0dd0e9fe09ca22e5ab\",\"source_review_packet\":\"defb3dcf490bcd61257ab244f952fd3ee9bba056\",\"source_review_status\":\"PASS_SOURCE_API_REVIEW_ONLY\",\"ordered_native_events\":[2,0,4,2],\"source_path\":\"P196/Direct196Overflow/COneAOneEighthNonzero.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneAOneEighthNonzero.lean\",\"source_pin\":[5118,\"124b0f8f414c33051b3ea60d2be8269b2fcef0a4901144e69ff6a0587ea812d4\"],\"source_git_sha1\":\"0382f5497e8824105c94d5fe58310c170c4cfaa5\",\"source_commands\":[\"#print axioms raw_zero_boundary_empty\",\"#print axioms actual_c1a1_eighth_ne_zero\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneEighthNonzero.raw_zero_boundary_empty\"],[\"axioms\",\"Direct196Overflow.COneAOneEighthNonzero.actual_c1a1_eighth_ne_zero\"]],\"source_imports\":[\"Lean\",\"P196.Agent104P620Witness.FastInverse\",\"P196.Direct196Overflow.ZeroGapASecondActual\",\"P196.Direct196Overflow.EighthBoundaryLift\"],\"imported_axiom_path\":\"audits/COneAOneEighthNonzeroImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneAOneEighthNonzeroImportedAxioms.lean\",\"imported_axiom_pin\":[356,\"34f1594e21a3495e1db7692a2916c21d3e5eef55ef5a17eb0ef7857e6c93abb6\"],\"imported_axiom_git_sha1\":\"eea1c2098511c42be4fb1f0f4a6b2873f4e76c0b\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneAOneEighthNonzero.raw_zero_boundary_empty\",\"#print axioms Direct196Overflow.COneAOneEighthNonzero.raw_zero_boundary_empty\",\"#check Direct196Overflow.COneAOneEighthNonzero.actual_c1a1_eighth_ne_zero\",\"#print axioms Direct196Overflow.COneAOneEighthNonzero.actual_c1a1_eighth_ne_zero\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneAOneEighthNonzero.raw_zero_boundary_empty\"],[\"axioms\",\"Direct196Overflow.COneAOneEighthNonzero.raw_zero_boundary_empty\"],[\"check\",\"Direct196Overflow.COneAOneEighthNonzero.actual_c1a1_eighth_ne_zero\"],[\"axioms\",\"Direct196Overflow.COneAOneEighthNonzero.actual_c1a1_eighth_ne_zero\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneAOneEighthNonzero\"],\"audit_path\":\"audits/COneAOneEighthNonzeroFullAudit.lean\",\"audit_relative_path\":\"audits/COneAOneEighthNonzeroFullAudit.lean\",\"audit_pin\":[857,\"5b80f29bfa83006cad18d17bf6da931135744fab437156fdb840bf83f552d1eb\"],\"audit_git_sha1\":\"cafee803d55f2186768a97ec9e888553016432c3\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneAOneEighthNonzero.raw_zero_boundary_empty\",\"#print axioms Direct196Overflow.COneAOneEighthNonzero.actual_c1a1_eighth_ne_zero\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneEighthNonzero.raw_zero_boundary_empty\"],[\"axioms\",\"Direct196Overflow.COneAOneEighthNonzero.actual_c1a1_eighth_ne_zero\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneAOneEighthNonzero\"]}},{\"index\":4,\"source\":{\"bytes\":5796,\"sha256\":\"90ef07650095a9970edc213c872f3dc2e4dd69f5651cd8a8dc5a8cad2c1befaf\",\"git_blob\":\"e30d2edb784e27ee9a662bd16328ef557ff004ac\"},\"module\":\"P196.Direct196Overflow.COneOnePairedNine\",\"full\":{\"bytes\":1851,\"sha256\":\"a961333d474979fd3e0ff5ca43c62fa12fb5470eb969ce1138e6d58be2e52616\",\"git_blob\":\"077960cccc050b1aa2b1531c3c937a3ca88e027b\"},\"imported\":{\"bytes\":447,\"sha256\":\"efc4eeb8b8c4d1d0943499368e1375ed23f654c41543d983abe6b2b986361897\",\"git_blob\":\"c78cff79954a9295b79f62e49ee0b8539fb37af1\"},\"events\":[3,0,6,3],\"queue_dependencies\":[],\"files\":{\"source\":{\"path\":\"inputs/targets/04_e30d2edb/SOURCE.lean.txt\",\"pin\":{\"bytes\":5796,\"sha256\":\"90ef07650095a9970edc213c872f3dc2e4dd69f5651cd8a8dc5a8cad2c1befaf\",\"git_blob\":\"e30d2edb784e27ee9a662bd16328ef557ff004ac\"}},\"imported_axiom\":{\"path\":\"inputs/targets/04_e30d2edb/IMPORTED.lean.txt\",\"pin\":{\"bytes\":447,\"sha256\":\"efc4eeb8b8c4d1d0943499368e1375ed23f654c41543d983abe6b2b986361897\",\"git_blob\":\"c78cff79954a9295b79f62e49ee0b8539fb37af1\"}},\"audit\":{\"path\":\"inputs/targets/04_e30d2edb/FULL.lean.txt\",\"pin\":{\"bytes\":1851,\"sha256\":\"a961333d474979fd3e0ff5ca43c62fa12fb5470eb969ce1138e6d58be2e52616\",\"git_blob\":\"077960cccc050b1aa2b1531c3c937a3ca88e027b\"}},\"plan\":{\"path\":\"inputs/targets/04_e30d2edb/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":12107,\"sha256\":\"fc2ffb788c64c4de3fa05a872c4533dde33b9049799d7df68c656b4e2b30eb35\",\"git_blob\":\"e754c7a21f79e28cbb945e0e6142c6b6cbd89e44\"}},\"peer\":{\"path\":\"inputs/targets/04_e30d2edb/SOURCE_PEER.json\",\"pin\":{\"bytes\":2392,\"sha256\":\"8afdd1557b22264658bc93cb0bf770e5d9ea4f897aabf8adb9f09b47d176e679\",\"git_blob\":\"2ff7b998db83fda5c7a153e7843ba8d06e8d28eb\"}},\"spec\":{\"path\":\"inputs/targets/04_e30d2edb/TARGET.json\",\"pin\":{\"bytes\":4049,\"sha256\":\"418fe18f0bfacaf412512dd80337ad8e4a61c60a5e1a2284bcc7f8ec46ced49d\",\"git_blob\":\"2c5b3302b70525fc0f4e463d2f670136e3dfc6bc\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneOnePairedNine\",\"enabled\":false,\"activation_authority\":\"ONLY_EXACT_ROOT_FIXED_FIVE_QUEUE\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneOnePairedNine.olean\",\"public_theorem_declarations\":2,\"predicate_declarations\":1,\"literal_declarations\":3,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"e754c7a21f79e28cbb945e0e6142c6b6cbd89e44\",\"source_review_packet\":\"2ff7b998db83fda5c7a153e7843ba8d06e8d28eb\",\"source_review_status\":\"PASS_SOURCE_API_IDENTITY_REVIEW_ONLY\",\"ordered_native_events\":[3,0,6,3],\"source_path\":\"P196/Direct196Overflow/COneOnePairedNine.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneOnePairedNine.lean\",\"source_pin\":[5796,\"90ef07650095a9970edc213c872f3dc2e4dd69f5651cd8a8dc5a8cad2c1befaf\"],\"source_git_sha1\":\"e30d2edb784e27ee9a662bd16328ef557ff004ac\",\"source_commands\":[\"#print axioms OneZeroCut\",\"#print axioms one_zero_cut_advance\",\"#print axioms growing_paired_nine_advance\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneOnePairedNine.OneZeroCut\"],[\"axioms\",\"Direct196Overflow.COneOnePairedNine.one_zero_cut_advance\"],[\"axioms\",\"Direct196Overflow.COneOnePairedNine.growing_paired_nine_advance\"]],\"source_imports\":[\"Lean\",\"P196.Direct196Overflow.EighthBoundaryLift\"],\"imported_axiom_path\":\"audits/COneOnePairedNineImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneOnePairedNineImportedAxioms.lean\",\"imported_axiom_pin\":[447,\"efc4eeb8b8c4d1d0943499368e1375ed23f654c41543d983abe6b2b986361897\"],\"imported_axiom_git_sha1\":\"c78cff79954a9295b79f62e49ee0b8539fb37af1\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneOnePairedNine.OneZeroCut\",\"#check Direct196Overflow.COneOnePairedNine.one_zero_cut_advance\",\"#check Direct196Overflow.COneOnePairedNine.growing_paired_nine_advance\",\"#print axioms Direct196Overflow.COneOnePairedNine.OneZeroCut\",\"#print axioms Direct196Overflow.COneOnePairedNine.one_zero_cut_advance\",\"#print axioms Direct196Overflow.COneOnePairedNine.growing_paired_nine_advance\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneOnePairedNine.OneZeroCut\"],[\"check\",\"Direct196Overflow.COneOnePairedNine.one_zero_cut_advance\"],[\"check\",\"Direct196Overflow.COneOnePairedNine.growing_paired_nine_advance\"],[\"axioms\",\"Direct196Overflow.COneOnePairedNine.OneZeroCut\"],[\"axioms\",\"Direct196Overflow.COneOnePairedNine.one_zero_cut_advance\"],[\"axioms\",\"Direct196Overflow.COneOnePairedNine.growing_paired_nine_advance\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneOnePairedNine\"],\"audit_path\":\"audits/COneOnePairedNineFullAudit.lean\",\"audit_relative_path\":\"audits/COneOnePairedNineFullAudit.lean\",\"audit_pin\":[1851,\"a961333d474979fd3e0ff5ca43c62fa12fb5470eb969ce1138e6d58be2e52616\"],\"audit_git_sha1\":\"077960cccc050b1aa2b1531c3c937a3ca88e027b\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneOnePairedNine.OneZeroCut\",\"#print axioms Direct196Overflow.COneOnePairedNine.one_zero_cut_advance\",\"#print axioms Direct196Overflow.COneOnePairedNine.growing_paired_nine_advance\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneOnePairedNine.OneZeroCut\"],[\"axioms\",\"Direct196Overflow.COneOnePairedNine.one_zero_cut_advance\"],[\"axioms\",\"Direct196Overflow.COneOnePairedNine.growing_paired_nine_advance\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneOnePairedNine\"]}},{\"index\":5,\"source\":{\"bytes\":5801,\"sha256\":\"8dedfc9d7e51840394f0cada7e3c9ca3e081efc0fb1a4aec9caf7c7a0ed8350e\",\"git_blob\":\"58f76812bc65a3dbabee7c5afc8f94f35e03ae4a\"},\"module\":\"P196.Direct196Overflow.COneAOneActualNinePair\",\"full\":{\"bytes\":1683,\"sha256\":\"302f4e64ab99d3f7568c9edef428a882e1d456adc43ba4f6ee80cfabfddd7e7e\",\"git_blob\":\"55a96fc17ed895e985546c1b0f70cbbf2b41a04e\"},\"imported\":{\"bytes\":355,\"sha256\":\"2f83c0f1a14b5b16a787dfd4605124f46eed06d2fa698219183b9767d50eb02e\",\"git_blob\":\"0f1c0524544bd69f8c26f74514e84b14b4cfe67a\"},\"events\":[2,0,4,2],\"queue_dependencies\":[\"0382f5497e8824105c94d5fe58310c170c4cfaa5\",\"e30d2edb784e27ee9a662bd16328ef557ff004ac\"],\"files\":{\"source\":{\"path\":\"inputs/targets/05_58f76812/SOURCE.lean.txt\",\"pin\":{\"bytes\":5801,\"sha256\":\"8dedfc9d7e51840394f0cada7e3c9ca3e081efc0fb1a4aec9caf7c7a0ed8350e\",\"git_blob\":\"58f76812bc65a3dbabee7c5afc8f94f35e03ae4a\"}},\"imported_axiom\":{\"path\":\"inputs/targets/05_58f76812/IMPORTED.lean.txt\",\"pin\":{\"bytes\":355,\"sha256\":\"2f83c0f1a14b5b16a787dfd4605124f46eed06d2fa698219183b9767d50eb02e\",\"git_blob\":\"0f1c0524544bd69f8c26f74514e84b14b4cfe67a\"}},\"audit\":{\"path\":\"inputs/targets/05_58f76812/FULL.lean.txt\",\"pin\":{\"bytes\":1683,\"sha256\":\"302f4e64ab99d3f7568c9edef428a882e1d456adc43ba4f6ee80cfabfddd7e7e\",\"git_blob\":\"55a96fc17ed895e985546c1b0f70cbbf2b41a04e\"}},\"plan\":{\"path\":\"inputs/targets/05_58f76812/ORIGINAL_PLAN.json\",\"pin\":{\"bytes\":139738,\"sha256\":\"225ecf2da747880f90154e140d4e77bfdd1c95687ac5cbcc89c14d6e5c2a7a04\",\"git_blob\":\"95f37c1aeeef91ff229cfcf1eded9502bca1e785\"}},\"peer\":{\"path\":\"inputs/targets/05_58f76812/SOURCE_PEER.json\",\"pin\":{\"bytes\":2351,\"sha256\":\"6ab5c6c7c4c8485c3c02d4640f5656fc2cdaa9227c59042cd90d8959a7c5a75f\",\"git_blob\":\"7e787b96e8d62447ed0c877a98c9147521c408ab\"}},\"spec\":{\"path\":\"inputs/targets/05_58f76812/TARGET.json\",\"pin\":{\"bytes\":3636,\"sha256\":\"2a744a3ccc0d4255d19fd857a26a9147900b715d11f7651e25bd642b0b8cc943\",\"git_blob\":\"7b9692e0b0768d4451c9d2eddb2e9652a0b83afd\"}}},\"spec\":{\"module\":\"P196.Direct196Overflow.COneAOneActualNinePair\",\"enabled\":false,\"activation_authority\":\"ONLY_EXACT_ROOT_FIXED_FIVE_QUEUE\",\"source_status\":\"SOURCE_ONLY_UNCOMPILED\",\"object_relative_path\":\"P196/Direct196Overflow/COneAOneActualNinePair.olean\",\"public_theorem_declarations\":2,\"predicate_declarations\":0,\"literal_declarations\":2,\"required_leaf_stage_count\":4,\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"imported_axiom_audit\",\"full_literal_audit\"],\"source_plan_git_sha1\":\"95f37c1aeeef91ff229cfcf1eded9502bca1e785\",\"source_review_packet\":\"7e787b96e8d62447ed0c877a98c9147521c408ab\",\"source_review_status\":\"CLOSED_NO_SOURCE_FINDING\",\"ordered_native_events\":[2,0,4,2],\"source_path\":\"P196/Direct196Overflow/COneAOneActualNinePair.lean\",\"source_relative_path\":\"P196/Direct196Overflow/COneAOneActualNinePair.lean\",\"source_pin\":[5801,\"8dedfc9d7e51840394f0cada7e3c9ca3e081efc0fb1a4aec9caf7c7a0ed8350e\"],\"source_git_sha1\":\"58f76812bc65a3dbabee7c5afc8f94f35e03ae4a\",\"source_commands\":[\"#print axioms raw_growing_seventh_shape\",\"#print axioms actual_c1a1_nine_pair\"],\"source_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneActualNinePair.raw_growing_seventh_shape\"],[\"axioms\",\"Direct196Overflow.COneAOneActualNinePair.actual_c1a1_nine_pair\"]],\"source_imports\":[\"Lean\",\"P196.Direct196Overflow.COneAOneEighthNonzero\",\"P196.Direct196Overflow.COneOnePairedNine\"],\"imported_axiom_path\":\"audits/COneAOneActualNinePairImportedAxioms.lean\",\"imported_axiom_relative_path\":\"audits/COneAOneActualNinePairImportedAxioms.lean\",\"imported_axiom_pin\":[355,\"2f83c0f1a14b5b16a787dfd4605124f46eed06d2fa698219183b9767d50eb02e\"],\"imported_axiom_git_sha1\":\"0f1c0524544bd69f8c26f74514e84b14b4cfe67a\",\"imported_axiom_commands\":[\"#check Direct196Overflow.COneAOneActualNinePair.raw_growing_seventh_shape\",\"#check Direct196Overflow.COneAOneActualNinePair.actual_c1a1_nine_pair\",\"#print axioms Direct196Overflow.COneAOneActualNinePair.raw_growing_seventh_shape\",\"#print axioms Direct196Overflow.COneAOneActualNinePair.actual_c1a1_nine_pair\"],\"imported_axiom_queries\":[[\"check\",\"Direct196Overflow.COneAOneActualNinePair.raw_growing_seventh_shape\"],[\"check\",\"Direct196Overflow.COneAOneActualNinePair.actual_c1a1_nine_pair\"],[\"axioms\",\"Direct196Overflow.COneAOneActualNinePair.raw_growing_seventh_shape\"],[\"axioms\",\"Direct196Overflow.COneAOneActualNinePair.actual_c1a1_nine_pair\"]],\"imported_axiom_imports\":[\"P196.Direct196Overflow.COneAOneActualNinePair\"],\"audit_path\":\"audits/COneAOneActualNinePairFullAudit.lean\",\"audit_relative_path\":\"audits/COneAOneActualNinePairFullAudit.lean\",\"audit_pin\":[1683,\"302f4e64ab99d3f7568c9edef428a882e1d456adc43ba4f6ee80cfabfddd7e7e\"],\"audit_git_sha1\":\"55a96fc17ed895e985546c1b0f70cbbf2b41a04e\",\"audit_commands\":[\"#print axioms Direct196Overflow.COneAOneActualNinePair.raw_growing_seventh_shape\",\"#print axioms Direct196Overflow.COneAOneActualNinePair.actual_c1a1_nine_pair\"],\"audit_queries\":[[\"axioms\",\"Direct196Overflow.COneAOneActualNinePair.raw_growing_seventh_shape\"],[\"axioms\",\"Direct196Overflow.COneAOneActualNinePair.actual_c1a1_nine_pair\"]],\"audit_imports\":[\"P196.Direct196Overflow.COneAOneActualNinePair\"]}}]")
STAGES=["compile","default_replay","imported_axiom_audit","full_literal_audit"]
NATIVE_PATHS=json.loads("{\"adapter\":\"controls/queue_runner.py\",\"config\":\"CONFIG.local.json\",\"guard\":\"inputs/authority_rebind/FIXED_QUEUE_AUTHORITY.json\",\"input_map\":\"@OUT/INPUT_MAP.json\",\"policy\":\"controls/queue_policy.py\",\"authority\":\"controls/queue_authority.py\",\"finalizer\":\"controls/queue_finalizer.py\",\"selection\":\"inputs/QUEUE_SELECTION.json\",\"provider_plan\":\"inputs/PROVIDER_PLAN.json\"}")
KNOWN_NATIVE_CODE=json.loads("{\"adapter\":{\"bytes\":34373,\"sha256\":\"6db996e6130e05c57bf98974eef4562a7f494d87c9bc103265f60d71397849e7\",\"git_blob\":\"3afd65326c80934404fd7bde30718c9b2621e3cf\"},\"config\":{\"bytes\":172981,\"sha256\":\"6357ca8d20bd1e4a3329b90b66db958c277c789756e9072cf478b04c25e02552\",\"git_blob\":\"5999d06268dbf0124383f1ee09dbb802f1045d45\"},\"guard\":{\"bytes\":158993,\"sha256\":\"8402babe5c5fd82178e13933749f4845a931f93323bf1bb9eb1de864fe83e159\",\"git_blob\":\"cf100d23bcd73e3c74c516e427518c22e2376da6\"},\"input_map\":{\"bytes\":85442,\"sha256\":\"6af6ffb68fb59e6a9a181b17e84eb9e5aa54454d53188e11245509a3b842635a\",\"git_blob\":\"d9c842ae38376e7b0a2231fc8b3abd76b27117e3\"},\"policy\":{\"bytes\":8286,\"sha256\":\"819845f61f42e008fe3b1e7dc29ab45b84900e51287b3737ef079a38cf501193\",\"git_blob\":\"cde68f0a7f327a874d4eac0f151f6bf72ebfd606\"},\"authority\":{\"bytes\":18141,\"sha256\":\"97a05231e7c0df684a7e8aa865b50d677a4a3d1e9bc2654c448a35e2e920aa6e\",\"git_blob\":\"bc5291c949ce0d63e5c832f1310f3866b822c7cc\"},\"finalizer\":{\"bytes\":3879,\"sha256\":\"aaeb90e916e6e47c80aa99b497cd9bcd208b503b8e73ad824652dc36820ad596\",\"git_blob\":\"f28363b67afe6a9397847827b40d51f552a7edb8\"},\"selection\":{\"bytes\":46380,\"sha256\":\"338653a4ca24d786b9ef706543507a0d6ca7b42ba061a1898c3fdf32da69085f\",\"git_blob\":\"224e6b839d9a7b480f8a2c8fd32b250c32af93d7\"},\"provider_plan\":{\"bytes\":187139,\"sha256\":\"6ed3fc48876a58b57a6400b51a797a342a2e06cb0d2e655020449cdc75a55503\",\"git_blob\":\"893c4037647a0522fc53beed2e4ff557870a8a54\"}}")
NATIVE_PROFILE=json.loads("{\"workflow\":\".github/workflows/research-root972-fixed-five-queue-repair1.yml\",\"packet\":\"research/checkpoints/root972-fixed-five-queue-repair1\",\"output_prefix\":\"p196-root972-fixed-five-queue-repair1-\",\"original_counts\":[14,8,16],\"additional_transport_count\":10,\"qualification\":\"Exact repair1 evidence profile. All native source and provider identities remain those of the original fixed-five selection.\"}")
ORIGINAL_PREFLIGHTS=json.loads("[{\"directory\":\"pure_original_preflight\",\"count\":14},{\"directory\":\"pure_donor_preflight\",\"count\":8},{\"directory\":\"pure_fixed_queue_preflight\",\"count\":16},{\"directory\":\"pure_staged_transport_preflight\",\"count\":10}]")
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
    rows=[];root="fixed_five_native_queue_v1";context="local_firstentry_646137_v2/contexts/fixed_five_v1"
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
         hosted["preflight"]["counts"]==[14,8,16] and hosted["preflight"]["transport_count"]==10,
         "Original repair1 hosted plan or pure preflight counts differ")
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
    need(S["initial_provider_count"]==87 and len(S["targets"])==5 and
         P["provider_count"]==87 and P["pending_provider_count"]==0 and len(P["providers"])==87 and
         len(P["targets"])==5 and S["trace_scope"]=="CONSUMPTION_ONLY_NOT_A_PROVIDER",
         "Original87-provider queue union differs")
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
        "original_provider_count":87,"source_contracts_verified":5,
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
        need(ready["provider_count"]==87+len(prior_promotions) and
             len(ready["restored_accepted_objects"])==ready["provider_count"] and
             len(ready["context_files"])==189+len(prior_promotions),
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
             base["source_order"]==sources and base["provider_count"]==87 and
             len(base["restored_accepted_objects"])==87 and len(base["context_files"])==189 and
             len(base["runtime_records"])==1497 and base["native_actions"]==base["provider_builds"]==base["provider_replays"]==0,
             "Original shared copy-only READY differs")
        need(base["config"]==plan["native_controls"]["config"]["pin"] and
             base["adapter"]==plan["native_controls"]["adapter"]["pin"] and
             base["selection"]==plan["native_controls"]["selection"]["pin"],"Original shared READY controls differ")
        if entered:
            providers=json.loads(raw("control/provider_plan",True))["providers"]
            need({r["module"] for r in base["restored_accepted_objects"]}==set(providers),
                 "Original87 provider modules differ")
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
        need(prior==queue["promotions"] and queue["final_provider_count"]==87+len(prior),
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
