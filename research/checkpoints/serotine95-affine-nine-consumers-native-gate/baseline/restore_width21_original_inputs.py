#!/usr/bin/env python3
"""Fixed original-object reader for five already accepted Width21 dependencies; no proof execution."""
from pathlib import Path, PurePosixPath
import base64, hashlib, io, json, os, re, stat, subprocess, zipfile

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
CONTEXT=None
EVIDENCE=None
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CAP=8*1024**3
BUDGET=1200
FIXED_CASES=json.loads(r"""[{"key":"head749","expected":{"module":"P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds","run_id":51830783798,"run_attempt":1,"source_commit":"3aaa5636da3c8620c5bea0b51713af43dddb55da","original_source_packet_commit":"3f944c315081f77c50a23623c10f94ad056ed00b","target_index":1,"source":{"bytes":8672,"sha256":"9ab821c55cdd6a7f26496bc4dcb571fdeb6370852a1202a4209ed6441cc034c5","git_blob":"ae29e86758c2ff6ea96a64bf5452f84f2218b1ab"},"audit":{"bytes":1210,"sha256":"085f35e26f3ae94137d5de265ddbf6f200469e2c3c64be062412571d835d8932","git_blob":"121ab1e085f0b96b9e2f6048945b43f152170883"},"imports":["P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport"],"source_imports":["P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport"],"endpoints":["P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds.three_step_head749_predecessor_thirds"]},"object":{"bytes":1040360,"sha256":"7749e80f2f091c23fb8cf0a1d8e80eaf3b9f381898922e872af80162204f6411"},"descriptor_schema":"p196-r95-original-standalone-module-intake-v1","descriptor_status":"ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED","original_cohort_status":"STANDALONE_ACCEPTED_ALL_TARGETS","original_artifact_metadata":{"artifact_id":17866486983,"bytes":34365872,"sha256":"927d1d6bd9b9500a4e1c6dd21fe8c6a0bce61fbab7a89a3c8a7760c7867b778e","run_id":51830783798,"job_id":160238880640,"source_commit":"3aaa5636da3c8620c5bea0b51713af43dddb55da","raw_payload_status":"VERIFIED_ORIGINAL_BYTES"},"archive":{"format":"zip","commit":"bcf17ae2a8bc9d8467a4e9bf4e19bc3b4f6ad614","path":"research/checkpoints/serotine95-head312-fourth-incoming4-gate/evidence/run-51830783798-1/original-byte-carrier/original-artifact.zip","bytes":34365872,"sha256":"927d1d6bd9b9500a4e1c6dd21fe8c6a0bce61fbab7a89a3c8a7760c7867b778e","git_blob":"9f7926b12c97004ea227a2144b54c336acb807cd","local_file":"original-head749-artifact.zip"},"intake_review":{"commit":"3d79003a1841cd318ac2e20b9e742cf4e39b5125","path":"research/checkpoints/serotine95-head312-fourth-incoming4-gate/evidence/run-51830783798-1/independent_intake/INDEPENDENT_INTAKE.json","bytes":144176,"sha256":"bd05c8dbdeb10fe1ea39a0ece4e88ac7305001b0f2e19b9a5b9493228e82b910","git_blob":"010f426468c236dad8f61573f0e733360030c715","local_file":"original-head749-intake-review.json"},"report_schema":"p196-r95-head749-original-intake-review-v1","report_status":"ORIGINAL_BYTES_INDEPENDENTLY_VERIFIED"},{"key":"scalar","expected":{"module":"P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic","target_index":1,"source_commit":"50a40584ae9259ed4aa65b9e6069754dc68f4e8d","original_source_packet_commit":"5e06c8070d86f5e335612db14273414ea6a99e86","run_id":51816130362,"job_id":160192133922,"source":{"bytes":5425,"sha256":"aa062c35ee2e91b9ccb0fcfa1d361fd10aec80e1e99f8b00f45a491dcddb3239","git_blob":"1adf6d3adbbec4bbc51fe67a2080daaa9bae0c18"},"audit":{"bytes":1378,"sha256":"86e2aa494c0c3d8f476222e18f204858e819fb82210ee8456e9881ab4a3d7e84","git_blob":"bfd3ae88f0a1acdf4594790a30e590620e98052d"},"source_imports":["P196.Foundations.LychrelDigitSums"],"imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic.growing_adjacent_column_bounds","P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic.nongrowth_adjacent_fifth_filter"],"audit_axiom_commands":["P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic.growing_adjacent_column_bounds","P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic.nongrowth_adjacent_fifth_filter"],"source_origin_commit":"9c4fd23ad0d188e88d04f79f9be2c8e136efe066","audit_origin_commit":"9c4fd23ad0d188e88d04f79f9be2c8e136efe066"},"object":{"bytes":967992,"sha256":"71cf86c69260174d62f50d053a95fc01977ce5686aac8ef7a0515c6f4a040027"},"descriptor_schema":"p196-original-standalone-module-intake-bound-v1","descriptor_status":null,"original_cohort_status":"FAILED","original_artifact_metadata":{"artifact_id":17861010139,"bytes":8224782,"sha256":"f41e5506b46b8e004b543b036d97ecd819d1aa6008b0e5fad25f9baec2b0feda","run_id":51816130362,"job_id":160192133922,"source_commit":"50a40584ae9259ed4aa65b9e6069754dc68f4e8d","raw_payload_status":"VERIFIED_ORIGINAL_BYTES"},"archive":{"format":"zip","commit":"555b37dad00da998e8b66e084f8a4c2d7a7ba71d","path":"research/checkpoints/serotine95-head749-filter-arithmetic3-gate/evidence/run-51816130362-1/original-byte-carrier/original-artifact.zip","local_file":"original-head749-scalar-partial-artifact.zip","bytes":8224782,"sha256":"f41e5506b46b8e004b543b036d97ecd819d1aa6008b0e5fad25f9baec2b0feda","git_blob":"4f036bf6d4cb849bf98ca505f2affc1993854498"},"intake_review":{"commit":"ccce63ef73b5239e8dc10ba6fa372cfd924667c2","path":"research/checkpoints/serotine95-head749-filter-arithmetic3-gate/evidence/run-51816130362-1/independent_intake/INDEPENDENT_INTAKE.json","local_file":"original-head749-scalar-partial-intake-review.json","bytes":25315,"sha256":"16663cd17a33c1d35861a5286e684f4ee0e2de04ae98aecf234273d27f03a120","git_blob":"d65cd5b6f65e4dc3fa3eda76864e2bc33b7f78af"},"report_schema":"p196-independent-original-module-intake-v1","report_status":"PASS"},{"key":"lower","expected":{"module":"P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34LowerBound","run_id":51834876942,"run_attempt":1,"source_commit":"62c41e19339748893b37578392949857e74dcb28","original_source_packet_commit":"0f0a7b5727bd9a07e9742b8a7dc0d281a2f37a18","target_index":1,"source":{"bytes":23037,"sha256":"c305b2254fc095a8d028f8f15f83a16baffded6d6878e52fe27b3358eb020f9a","git_blob":"203d0e8d69d4857423fe802b7cced1490f386d58"},"audit":{"bytes":1323,"sha256":"3ea94c76a0831b4dd63b4cfdc15b7ca2bffb0b07bfd59f40953844a37874bd75","git_blob":"dea1d5678a1de03fe12b20507368bed876221d0c"},"imports":["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"],"source_imports":["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"],"endpoints":["P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34LowerBound.two_step_head34_coefficient_bounds","P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34LowerBound.two_step_head34_nine_one_sixth_le_eleven"]},"object":{"bytes":1435776,"sha256":"cd5805f5047fa15a2b4f62e105e3c4202bea5be2c67fd37ae0df17dd603a4d76"},"descriptor_schema":"p196-r95-original-standalone-module-intake-v1","descriptor_status":"ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED","original_cohort_status":"STANDALONE_ACCEPTED_ALL_TARGETS","original_artifact_metadata":{"artifact_id":17867642852,"bytes":8443049,"sha256":"45a52bd5fe100111f4eb62dfa4ec6f9f5efbe26dec7de05e2bbadf0a510d2d93","run_id":51834876942,"job_id":160251939869,"source_commit":"62c41e19339748893b37578392949857e74dcb28","raw_payload_status":"VERIFIED_ORIGINAL_BYTES"},"archive":{"format":"zip","commit":"d3d99183c5950d2c50e7f52e8cb7c0698a57ac46","path":"research/checkpoints/serotine95-head749-filter-arithmetic3-gate/evidence/run-51834876942-1/original-byte-carrier/original-artifact.zip","bytes":8443049,"sha256":"45a52bd5fe100111f4eb62dfa4ec6f9f5efbe26dec7de05e2bbadf0a510d2d93","git_blob":"06bdc3fb11ee21e7b7f0c9d4aad0e2bcca31cd7b","local_file":"original-lower3-artifact.zip"},"intake_review":{"commit":"cbc32665839c0fbb57d0759de3cbc93e368e9c11","path":"research/checkpoints/serotine95-head749-filter-arithmetic3-gate/evidence/run-51834876942-1/independent_intake/INDEPENDENT_INTAKE.json","bytes":185091,"sha256":"77b77351889152a1c80408e5128c928bb963b20c5ea03c45f543a0b770be2b07","git_blob":"fce8ebd56404a72cad4e6349925f81e6280f1ce4","local_file":"original-lower3-intake-review.json"},"report_schema":"p196-r95-lower3-original-intake-review-v1","report_status":"ORIGINAL_BYTES_INDEPENDENTLY_VERIFIED"},{"key":"boundary","expected":{"module":"P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary","run_id":51844442989,"run_attempt":1,"source_commit":"043c5f4ed16ac4cdb6ff27e296ab05565c4f4b73","original_source_packet_commit":"e063862d06b39ab034613551bd0da27f7a95c120","target_index":1,"source":{"bytes":4946,"sha256":"4e06c9a4c124b9d02cd229740cb0ada4c3b9f8f57548b5004754e4ecbe5724b1","git_blob":"709a3b192773596e9d3c37dd8e95374de5b31ffa"},"audit":{"bytes":779,"sha256":"b5423dd6290e1e73d3a676fafe33d1c02b4e5dac9697328e0f669611db7503fa","git_blob":"fd5ff83ae4778a46b6dae8a0e0b25a70b6e673e8"},"imports":["P196.Foundations.LychrelDigitSums"],"source_imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary.growing_nine_zero_low_upper_one_forces_next_upper_zero"]},"object":{"bytes":364648,"sha256":"402d712d3aad4bda63c12d561de637c77b34454b4a38b80392608b2d4b3d9853"},"descriptor_schema":"p196-r95-original-standalone-module-intake-v1","descriptor_status":"ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED","original_cohort_status":"STANDALONE_ACCEPTED_ALL_TARGETS","original_artifact_metadata":{"artifact_id":17871995210,"bytes":54681896,"sha256":"3dbf76a7b9157f057285e9c486e01f1d5e3929faff9472699343da69306394fa","run_id":51844442989,"job_id":160282493031,"run_attempt":1,"source_commit":"043c5f4ed16ac4cdb6ff27e296ab05565c4f4b73","raw_payload_status":"VERIFIED_ORIGINAL_BYTES"},"archive":{"storage_schema":"p196-boundary-chunk-only-storage-v1","format":"zip","bytes":54681896,"sha256":"3dbf76a7b9157f057285e9c486e01f1d5e3929faff9472699343da69306394fa","commit":"1fc6e8a822b0fe1be0b8de2263d8443eb2dec75c","path":null,"git_blob":null,"whole_blob_status":"ABSENT","computed_git_blob":"61b6ec072dbda321bd5b34ee79ee88fba5bc4e76","chunks_manifest":{"commit":"1fc6e8a822b0fe1be0b8de2263d8443eb2dec75c","path":"research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51844442989-1/original-byte-carrier/archive_parts/CHUNKS.json","bytes":10470,"sha256":"3e35a6ebe0aa50084537c0da285ec1886809270a43f4c2f69dbc995c42b08478","git_blob":"0dbc871ffd44e839b19d607aeb5b0ea3f9ae030d","local_file":"original_boundary_chunks/CHUNKS.json"},"local_file":"original-boundary-forward17-finite1-artifact.zip","original_artifact_acquisitions":{"prior":1,"current":1,"total":2},"local_file_role":"RECONSTRUCTED_EVIDENCE_NAME_ONLY","file_manifest":{"commit":"1fc6e8a822b0fe1be0b8de2263d8443eb2dec75c","path":"research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51844442989-1/original-byte-carrier/FILE_MANIFEST.json","bytes":93255,"sha256":"697e3aa85fb05027d23dd99ed0dcec20fa90cbcb3b9f65abcc1cdf04b0e4b296","git_blob":"70b30294539a8c3fec44e4e928fe2eea579ae758","local_file":"original-boundary-file-manifest.json"},"transport_receipt":{"commit":"1fc6e8a822b0fe1be0b8de2263d8443eb2dec75c","path":"research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51844442989-1/original-byte-carrier/TRANSPORT_RECEIPT.json","bytes":4687,"sha256":"ceda7454a06c9c90da6f550c142a805cff05777c9dc015b1f56ee40495f89eed","git_blob":"b7500c07f122964792a48c7a25244070706fea31","local_file":"original-boundary-transport-receipt.json"}},"intake_review":{"commit":"1b85129342ab8002f3c58181bf98e44024174d5b","path":"research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51844442989-1/independent_intake/INDEPENDENT_INTAKE.json","bytes":51678,"sha256":"ede9cd7abe09e6a0e56f15160dc0ef686c620c31d458c359c171afc25226c545","git_blob":"999dd4f4bebff52dfd9517ed10571a9dc4d2a767","local_file":"original-boundary-forward17-finite1-intake-review.json"},"report_schema":"p196-boundary3-original-byte-intake-review-v1","report_status":"ORIGINAL_BYTES_AND_NINE_NATIVE_RECEIPTS_VERIFIED"},{"key":"cuts","expected":{"module":"P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts","run_id":51857840855,"run_attempt":1,"source_commit":"ceaae934209136d085852bcdb626d093d3f97d5a","original_source_packet_commit":"c196d5490dce687e6aec215b09433d13973da474","target_index":1,"source":{"bytes":24297,"sha256":"851abf745407c2e56f1a9cceba7bb4d241eccefc273d8bae7e35b62c9d6627a4","git_blob":"521f3cda5c704487558e0e59153cee5b75bd9166"},"audit":{"bytes":1636,"sha256":"0600b3a3119521b248303fa64044f6c7845ae14373eb8b666422791529eaa43f","git_blob":"bbe05771e7b048ea4d603a81337703227abd02da"},"imports":["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary"],"source_imports":["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary"],"endpoints":["P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts.two_step_head34_nine_one_nine_eighteen_eighth_le_nine","P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts.two_step_head34_nine_one_nine_eighteen_upper_seventh_zero"]},"object":{"bytes":1640208,"sha256":"baa931c10fa75bb971ee7af150b36cc6177c202d7025eeac37d76fdf225e4c71"},"descriptor_schema":"p196-r95-original-standalone-module-intake-v1","descriptor_status":"ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED","original_cohort_status":"FAILED","original_artifact_metadata":{"artifact_id":17876905939,"bytes":54774022,"sha256":"46ad41f8cec4df4c6240c5627ebb11a7c54eecde393f5238325087662c83ec08","run_id":51857840855,"job_id":160325600517,"source_commit":"ceaae934209136d085852bcdb626d093d3f97d5a","raw_payload_status":"VERIFIED_ORIGINAL_BYTES"},"report_schema":"p196-bound385c-original-byte-intake-review-v1","report_status":"ORIGINAL_BYTES_AND_THREE_NATIVE_RECEIPTS_VERIFIED"}]""")
ADDITIONAL_MODULES=[item["expected"]["module"] for item in FIXED_CASES]
BOUNDARY=ADDITIONAL_MODULES[3]
CUTS=ADDITIONAL_MODULES[4]
BOUNDARY_CHUNK_STORAGE_SCHEMA="p196-boundary-chunk-only-storage-v1"
BOUNDARY_CHUNK_ORIGINAL=json.loads(r"""{"run_id":51844442989,"run_attempt":1,"job_id":160282493031,"head_sha":"043c5f4ed16ac4cdb6ff27e296ab05565c4f4b73","conclusion":"success","artifact_id":17871995210,"artifact_bytes":54681896,"artifact_sha256":"3dbf76a7b9157f057285e9c486e01f1d5e3929faff9472699343da69306394fa","metadata_checkpoint":"6bfc033f58508ddbeb6271802a73f79f1d451e2b"}""")
BOUNDARY_CHUNK_RECOVERY=json.loads(r"""{"schema":"p196-boundary-original-artifact-recovery-provenance-v1","prior_transport":{"run_id":51846648827,"job_id":160289627001,"activation_head":"9d121df94cd02e0aa612547df6b5cca6a836813d","conclusion":"failure","error":"API_HTTP_422","stage":"preserve-original-archive","original_zip_verified":true,"original_artifact_download_attempts":1,"created_git_blob_count":0,"carrier_commit":null,"receipt":{"commit":"c2620f86bd6f683e1f53fbaab97c2730cdcf3aef","path":"research/checkpoints/serotine95-classifier-transport-failure-inspection/boundary-case/evidence/run-51849625545-1/members/RECEIPT.json","bytes":1343,"sha256":"89ef501ad4a142f44ca3a98a1a9d25e3c67d0c685ed730649d357d6c7820bfcf","git_blob":"5fbe3f14fa59300bfd09c53a13e4bcf928c0ee13"},"partial_blobs":{"commit":"c2620f86bd6f683e1f53fbaab97c2730cdcf3aef","path":"research/checkpoints/serotine95-classifier-transport-failure-inspection/boundary-case/evidence/run-51849625545-1/members/PARTIAL_BLOBS.json","bytes":507,"sha256":"4336014871ae696d7e1e09ecbf068cb17412f3df8877ae47be18d1ff74846924","git_blob":"0cffdf26fcced7501a6ae13faac4a7b61df5688a"}},"inspection":{"commit":"c2620f86bd6f683e1f53fbaab97c2730cdcf3aef","path":"research/checkpoints/serotine95-classifier-transport-failure-inspection/boundary-case/evidence/run-51849625545-1/ORIGINAL_INSPECTION.json","bytes":252553,"sha256":"e203e9c6ed487131dadf953e32a2cc27020f2405febcba67f606af4cfd2d0692","git_blob":"f1f917c852e7d6ec5dfa0e8ab2672c065c962ae7"},"authorized_acquisitions":{"prior":1,"current":1,"total":2},"reason":"The same original ZIP was acquired and digest-verified once, but its first whole-file Git blob POST failed with API_HTTP_422. No original blob or chunk was recorded. This authorizes one bounded reacquisition and chunk-only preservation."}""")
BOUNDARY_CHUNK_CARRIER="research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51844442989-1/original-byte-carrier"
BOUNDARY_CHUNK_RAW_CACHE={}
CUTS_CHUNK_STORAGE_SCHEMA="p196-bound385c-chunk-only-storage-v1"
CUTS_CHUNK_ORIGINAL=json.loads(r"""{"run_id":51857840855,"run_attempt":1,"job_id":160325600517,"head_sha":"ceaae934209136d085852bcdb626d093d3f97d5a","conclusion":"failure","artifact_id":17876905939,"artifact_bytes":54774022,"artifact_sha256":"46ad41f8cec4df4c6240c5627ebb11a7c54eecde393f5238325087662c83ec08","metadata_checkpoint":"f3f065aa9a913bd7a76ad2c43a4441e46ba1f23d"}""")
CUTS_CHUNK_PROVENANCE=json.loads(r"""{"schema":"p196-fixed-bound385c-first-chunk-acquisition-provenance-v1","fixed_artifact_id":17876905939,"prior_acquisitions_of_this_artifact":0,"authorized_current_acquisitions":1,"authorized_total_acquisitions":1,"method_reference":{"controller_commit":"5117ae33fb17c08a5c3da2aaebc6108ffb577dc7","controller_path":"research/checkpoints/serotine95-fourth-producers4-gate/transport-physical2-partial/archive_original.py","controller_sha256":"fbbbcdc2fcf692ce83d6694e82f16d160cd4449f94a574f4e8ec39d891dd85ef","independent_case_review":"d9475010381b0f02a9778106726e03aa32ab058f","root_control_review":"c5e10188eabc88366d6d4e15a72b3cc53d87a956","executed_original_run":51855337457,"executed_original_job":160317547077,"completed_carrier":"5117ae33fb17c08a5c3da2aaebc6108ffb577dc7","observation_commit":"1d7fe7a9f339323d15be2ce8b28a08e0b367aede","observation_path":"research/checkpoints/serotine95-fourth-producers4-gate/transport-physical2-partial/chunk-only/evidence/run-51855337457-1/ORIGINAL_RECOVERY.json","observation_sha256":"bb5d827fe23bfdfdc217bf247ec70c4e053a668cf16245ded63b0528c5f869d0"},"reason":"First acquisition of the fixed Bound385c partial-cohort artifact. Preserve all original ZIP bytes as consecutive chunks, with no whole-ZIP Git blob. The four generated transport-control copies are losslessly bundled to keep the complete carrier at or below the existing 300-file comparison limit; original artifact members remain separate and unchanged."}""")
CUTS_CHUNK_CARRIER="research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51857840855-1/original-byte-carrier"
CUTS_CHUNK_CONTROL_PATHS=json.loads(r"""["research/checkpoints/serotine95-fourth-producers4-gate/transport-bound385c-partial/REQUEST.json","research/checkpoints/serotine95-fourth-producers4-gate/transport-bound385c-partial/archive_original.py","research/checkpoints/serotine95-fourth-producers4-gate/transport-bound385c-partial/expected_head_hook.py","research/checkpoints/serotine95-fourth-producers4-gate/transport-bound385c-partial/research-serotine95-head74-partial-archive.yml.txt"]""")
CUTS_CHUNK_PRODUCER_SHA256="8a8fc44a9eafd8efdf30d9468ce9500bacc5db1238486e0b4a56f1b9dae2f33b"
CUTS_CHUNK_RAW_CACHE={}
ORIGINAL_STANDALONE_CACHE={}


def sha(data):
    return hashlib.sha256(data).hexdigest()

def digest(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda:stream.read(1024*1024),b""): h.update(block)
    return h.hexdigest()

def git(*args):
    return subprocess.check_output(["git","-C",str(ROOT),*args])

def is_hex(value,length):
    return isinstance(value,str) and re.fullmatch("[0-9a-f]{"+str(length)+"}",value) is not None

def relative(value):
    assert isinstance(value,str) and value
    path=PurePosixPath(value)
    assert not path.is_absolute() and ".." not in path.parts and "\\" not in value
    return Path(*path.parts)

def put(path,data):
    path=Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        assert path.read_bytes()==data, "refusing to replace prior evidence: "+str(path)
    else:
        path.write_bytes(data)

def record(name,value):
    put(EVIDENCE/relative(name),(json.dumps(value,indent=2,sort_keys=True)+"\n").encode())

def check(path,pin,size=None):
    path=Path(path)
    assert path.is_file() and not path.is_symlink()
    if size is not None: assert path.stat().st_size==size,str(path)
    assert digest(path)==pin,str(path)

def module_path(module,suffix):
    assert re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*",module)
    return Path(*module.split(".")).with_suffix(suffix)

def contains_node(value,wanted):
    if value==wanted: return True
    if isinstance(value,dict): return any(contains_node(v,wanted) for v in value.values())
    if isinstance(value,list): return any(contains_node(v,wanted) for v in value)
    return False

def observed_axioms(raw):
    result={}
    for name,values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw):
        assert name not in result, "duplicate endpoint axiom output"
        result[name]=sorted(v.strip() for v in values.split(",") if v.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms",raw):
        assert name not in result, "duplicate endpoint axiom output"
        result[name]=[]
    assert all(set(v)<=ALLOWED for v in result.values()), "unapproved axiom"
    return result

def fetch_commit(commit):
    assert is_hex(commit,40)
    exists=subprocess.run(["git","-C",str(ROOT),"cat-file","-e",commit+"^{commit}"],
        stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
    if not exists:
        subprocess.run(["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit],check=True)

def bound_origin(binding):
    assert isinstance(binding,dict)
    assert is_hex(binding["commit"],40) and is_hex(binding["git_blob"],40)
    assert is_hex(binding["sha256"],64) and type(binding["bytes"]) is int
    path=HERE/relative(binding["local_file"])
    check(path,binding["sha256"],binding["bytes"])
    fetch_commit(binding["commit"])
    origin=binding["commit"]+":"+str(relative(binding["path"]))
    assert git("rev-parse",origin).decode().strip()==binding["git_blob"]
    data=git("show",origin)
    assert data==path.read_bytes()
    return data

def checked_member(bodies,pin):
    assert isinstance(pin,dict)
    name=str(relative(pin["member"]))
    assert name==pin["member"] and name in bodies
    assert type(pin["bytes"]) is int and is_hex(pin["sha256"],64)
    data=bodies[name]
    assert len(data)==pin["bytes"] and sha(data)==pin["sha256"],name
    return data

def boundary_chunk_zip(spec):
    expected=spec["expected"];binding=spec["archive"]
    assert expected["module"]==BOUNDARY
    assert expected["run_id"]==51844442989 and expected["run_attempt"]==1
    assert expected["source_commit"]==BOUNDARY_CHUNK_ORIGINAL["head_sha"]
    assert binding["storage_schema"]==BOUNDARY_CHUNK_STORAGE_SCHEMA
    assert binding["format"]=="zip"
    assert type(binding["bytes"]) is int and binding["bytes"]==54681896
    assert binding["sha256"]==BOUNDARY_CHUNK_ORIGINAL["artifact_sha256"]
    assert is_hex(binding["commit"],40) and is_hex(binding["computed_git_blob"],40)
    assert binding["path"] is None and binding["git_blob"] is None
    assert binding["whole_blob_status"]=="ABSENT"
    assert binding["local_file"]=="original-boundary-forward17-finite1-artifact.zip"
    assert binding["local_file_role"]=="RECONSTRUCTED_EVIDENCE_NAME_ONLY"
    acquisitions={"prior":1,"current":1,"total":2}
    assert binding["original_artifact_acquisitions"]==acquisitions
    metadata=spec["original_artifact_metadata"]
    for key,value in (("artifact_id",17871995210),("bytes",54681896),("run_id",51844442989),
                      ("job_id",160282493031),("source_commit",BOUNDARY_CHUNK_ORIGINAL["head_sha"]),
                      ("sha256",BOUNDARY_CHUNK_ORIGINAL["artifact_sha256"])):
        assert metadata[key]==value
    roles=(("chunks_manifest","archive_parts/CHUNKS.json","original_boundary_chunks/CHUNKS.json"),
           ("file_manifest","FILE_MANIFEST.json","original-boundary-file-manifest.json"),
           ("transport_receipt","TRANSPORT_RECEIPT.json","original-boundary-transport-receipt.json"))
    for role,path,local_file in roles:
        item=binding[role]
        assert isinstance(item,dict) and item["commit"]==binding["commit"]
        assert item["path"]==BOUNDARY_CHUNK_CARRIER+"/"+path and item["local_file"]==local_file
        assert type(item["bytes"]) is int and 0<item["bytes"]<=16*1024**2
        assert is_hex(item["sha256"],64) and is_hex(item["git_blob"],40)
    cache_key=sha(json.dumps(binding,sort_keys=True,separators=(",",":")).encode())
    if cache_key in BOUNDARY_CHUNK_RAW_CACHE:
        return BOUNDARY_CHUNK_RAW_CACHE[cache_key]
    map_binding=binding["chunks_manifest"]
    chunk_map=json.loads(bound_origin(map_binding))
    inventory=json.loads(bound_origin(binding["file_manifest"]))
    receipt=json.loads(bound_origin(binding["transport_receipt"]))
    assert chunk_map["schema"]=="p196-exact-consecutive-zip-chunks-v2"
    assert inventory["schema"]=="p196-carrier-file-inventory-v2"
    assert receipt["schema"]=="p196-original-byte-carrier-receipt-v2"
    for item in (chunk_map,inventory,receipt):
        assert item["storage_schema"]==BOUNDARY_CHUNK_STORAGE_SCHEMA
        assert item["original"]==BOUNDARY_CHUNK_ORIGINAL
        assert item["original_zip_git_blob"] is None and item["original_zip_path"] is None
        assert item["original_zip_git_blob_status"]=="ABSENT"
        assert item["computed_original_zip_git_blob"]==binding["computed_git_blob"]
        assert item["computed_original_zip_git_blob_status"]=="COMPUTED_ONLY"
        assert item["original_artifact_acquisitions"]==acquisitions
        assert item["recovery_provenance"]==BOUNDARY_CHUNK_RECOVERY
    assert type(chunk_map["bytes"]) is int and chunk_map["bytes"]==binding["bytes"]
    assert chunk_map["sha256"]==binding["sha256"]
    assert type(chunk_map["chunk_bytes"]) is int and chunk_map["chunk_bytes"]==2097152
    assert type(chunk_map["chunk_count"]) is int and chunk_map["chunk_count"]==27
    assert isinstance(chunk_map["chunks"],list) and len(chunk_map["chunks"])==27
    map_pin={"path":"archive_parts/CHUNKS.json","bytes":map_binding["bytes"],
        "sha256":map_binding["sha256"],"git_blob":map_binding["git_blob"]}
    for item in (inventory,receipt):
        assert item["original_archive_bytes"]==binding["bytes"]
        assert item["original_archive_sha256"]==binding["sha256"]
        assert item["original_zip_chunk_count"]==27 and item["original_zip_chunk_map"]==map_pin
        assert item["mathematical_acceptance"] is None
    assert inventory["excludes"]==["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"]
    files=inventory["files"]
    assert isinstance(files,dict) and 0<len(files)<=296 and "original-artifact.zip" not in files
    assert files["archive_parts/CHUNKS.json"]=={"bytes":map_binding["bytes"],
        "sha256":map_binding["sha256"],"git_blob":map_binding["git_blob"],"role":"transport-chunk-map"}
    assert receipt["status"]=="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"
    assert receipt["ref_update_status"]=="NOT_ATTEMPTED"
    assert receipt["carrier_commit_identity"]=="EMITTED_SEPARATELY_AFTER_COMMIT_AND_PUBLIC_READBACK"
    assert receipt["proof_native_commands"]==0 and receipt["artifact_download_attempts"]==1
    assert receipt["original_zip_verified"] is True and receipt["all_original_bytes_preserved"] is True
    assert receipt["all_original_member_crc_and_manifest_pins_verified"] is True
    parts=[];offset=0
    sha256=hashlib.sha256()
    git_sha1=hashlib.sha1(b"blob "+str(binding["bytes"]).encode()+b"\0")
    for index,item in enumerate(chunk_map["chunks"]):
        size=2097152 if index<26 else 155944
        path="archive_parts/part-"+str(index).zfill(4)+".bin"
        assert type(item["index"]) is int and item["index"]==index
        assert type(item["offset"]) is int and item["offset"]==offset
        assert type(item["bytes"]) is int and item["bytes"]==size
        assert item["path"]==path and is_hex(item["sha256"],64) and is_hex(item["git_blob"],40)
        assert files[path]=={"bytes":size,"sha256":item["sha256"],"git_blob":item["git_blob"],
            "role":"unchanged-consecutive-original-zip-bytes"}
        part=bound_origin({"commit":binding["commit"],"path":BOUNDARY_CHUNK_CARRIER+"/"+path,
            "local_file":"original_boundary_chunks/"+PurePosixPath(path).name,
            "bytes":size,"sha256":item["sha256"],"git_blob":item["git_blob"]})
        assert len(part)==size
        parts.append(part);sha256.update(part);git_sha1.update(part);offset+=size
    assert offset==binding["bytes"]
    assert sha256.hexdigest()==binding["sha256"]
    assert git_sha1.hexdigest()==binding["computed_git_blob"]
    raw=b"".join(parts)
    assert len(raw)==binding["bytes"]
    BOUNDARY_CHUNK_RAW_CACHE[cache_key]=raw
    return raw

def cuts_chunk_zip(spec):
    expected=spec["expected"];binding=spec["archive"]
    assert expected["module"]==CUTS
    assert expected["run_id"]==51857840855 and expected["run_attempt"]==1
    assert expected["source_commit"]==CUTS_CHUNK_ORIGINAL["head_sha"]
    assert binding["storage_schema"]==CUTS_CHUNK_STORAGE_SCHEMA
    assert binding["format"]=="zip"
    assert type(binding["bytes"]) is int and binding["bytes"]==54774022
    assert binding["sha256"]==CUTS_CHUNK_ORIGINAL["artifact_sha256"]
    assert is_hex(binding["commit"],40) and is_hex(binding["computed_git_blob"],40)
    assert binding["path"] is None and binding["git_blob"] is None
    assert binding["whole_blob_status"]=="ABSENT"
    assert binding["local_file"]=="original-bound385c-artifact.zip"
    assert binding["local_file_role"]=="RECONSTRUCTED_EVIDENCE_NAME_ONLY"
    acquisitions={"prior":0,"current":1,"total":1}
    assert binding["original_artifact_acquisitions"]==acquisitions
    metadata=spec["original_artifact_metadata"]
    for key,value in (("artifact_id",17876905939),("bytes",54774022),("run_id",51857840855),
                      ("job_id",160325600517),("source_commit",CUTS_CHUNK_ORIGINAL["head_sha"]),
                      ("sha256",CUTS_CHUNK_ORIGINAL["artifact_sha256"])):
        assert metadata[key]==value
    roles=(("chunks_manifest","archive_parts/CHUNKS.json","original_bound385c_chunks/CHUNKS.json"),
           ("file_manifest","FILE_MANIFEST.json","original-bound385c-file-manifest.json"),
           ("transport_receipt","TRANSPORT_RECEIPT.json","original-bound385c-transport-receipt.json"),
           ("transport_controls","transport/CONTROL_BUNDLE.json","original-bound385c-transport-controls.json"))
    for role,path,local_file in roles:
        item=binding[role]
        assert isinstance(item,dict) and item["commit"]==binding["commit"]
        assert item["path"]==CUTS_CHUNK_CARRIER+"/"+path and item["local_file"]==local_file
        assert type(item["bytes"]) is int and 0<item["bytes"]<=16*1024**2
        assert is_hex(item["sha256"],64) and is_hex(item["git_blob"],40)
    cache_key=sha(json.dumps(binding,sort_keys=True,separators=(",",":")).encode())
    if cache_key in CUTS_CHUNK_RAW_CACHE:
        return CUTS_CHUNK_RAW_CACHE[cache_key]
    map_binding=binding["chunks_manifest"]
    chunk_map=json.loads(bound_origin(map_binding))
    inventory=json.loads(bound_origin(binding["file_manifest"]))
    receipt=json.loads(bound_origin(binding["transport_receipt"]))
    assert chunk_map["schema"]=="p196-exact-consecutive-zip-chunks-v2"
    assert inventory["schema"]=="p196-carrier-file-inventory-v2"
    assert receipt["schema"]=="p196-original-byte-carrier-receipt-v2"
    for item in (chunk_map,inventory,receipt):
        assert item["storage_schema"]==CUTS_CHUNK_STORAGE_SCHEMA
        assert item["original"]==CUTS_CHUNK_ORIGINAL
        assert item["original_zip_git_blob"] is None and item["original_zip_path"] is None
        assert item["original_zip_git_blob_status"]=="ABSENT"
        assert item["computed_original_zip_git_blob"]==binding["computed_git_blob"]
        assert item["computed_original_zip_git_blob_status"]=="COMPUTED_ONLY"
        assert item["original_artifact_acquisitions"]==acquisitions
        assert item["storage_provenance"]==CUTS_CHUNK_PROVENANCE
    assert type(chunk_map["bytes"]) is int and chunk_map["bytes"]==binding["bytes"]
    assert chunk_map["sha256"]==binding["sha256"]
    assert type(chunk_map["chunk_bytes"]) is int and chunk_map["chunk_bytes"]==2097152
    assert type(chunk_map["chunk_count"]) is int and chunk_map["chunk_count"]==27
    assert isinstance(chunk_map["chunks"],list) and len(chunk_map["chunks"])==27
    map_pin={"path":"archive_parts/CHUNKS.json","bytes":map_binding["bytes"],
        "sha256":map_binding["sha256"],"git_blob":map_binding["git_blob"]}
    for item in (inventory,receipt):
        assert item["original_archive_bytes"]==binding["bytes"]
        assert item["original_archive_sha256"]==binding["sha256"]
        assert item["original_zip_chunk_count"]==27 and item["original_zip_chunk_map"]==map_pin
        assert item["mathematical_acceptance"] is None
    assert inventory["excludes"]==["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"]
    files=inventory["files"]
    assert isinstance(files,dict) and 0<len(files)<=300 and "original-artifact.zip" not in files
    assert files["archive_parts/CHUNKS.json"]=={"bytes":map_binding["bytes"],
        "sha256":map_binding["sha256"],"git_blob":map_binding["git_blob"],"role":"transport-chunk-map"}
    assert receipt["status"]=="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"
    assert receipt["ref_update_status"]=="NOT_ATTEMPTED"
    assert receipt["carrier_commit_identity"]=="EMITTED_SEPARATELY_AFTER_COMMIT_AND_PUBLIC_READBACK"
    assert receipt["proof_native_commands"]==0 and receipt["artifact_download_attempts"]==1
    assert receipt["original_zip_verified"] is True and receipt["all_original_bytes_preserved"] is True
    assert receipt["all_original_member_crc_and_manifest_pins_verified"] is True
    control_binding=binding["transport_controls"]
    assert files["transport/CONTROL_BUNDLE.json"]=={
        "bytes":control_binding["bytes"],"sha256":control_binding["sha256"],
        "git_blob":control_binding["git_blob"],"role":"exact-archival-activation-control-bundle"}
    control_bundle=json.loads(bound_origin(control_binding))
    assert control_bundle["schema"]=="p196-bound385c-exact-transport-controls-v1"
    controls=control_bundle["files"]
    assert isinstance(controls,dict) and set(controls)==set(CUTS_CHUNK_CONTROL_PATHS)
    control_bytes={}
    for path,item in controls.items():
        assert item["encoding"]=="base64"
        assert type(item["bytes"]) is int and 0<item["bytes"]<=2*1024**2
        assert is_hex(item["sha256"],64) and is_hex(item["git_blob"],40)
        data=base64.b64decode(item["content"],validate=True)
        assert len(data)==item["bytes"] and sha(data)==item["sha256"]
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==item["git_blob"]
        control_bytes[path]=data
    request=json.loads(control_bytes[CUTS_CHUNK_CONTROL_PATHS[0]])
    assert request["schema"]=="p196-r95-fixed-original-bound385c-chunk-request-v1"
    assert request["status"]=="FROZEN" and request["root_control_review"]=="PASS"
    assert request["original"]==CUTS_CHUNK_ORIGINAL
    assert request["storage_schema"]==CUTS_CHUNK_STORAGE_SCHEMA
    assert request["storage_provenance"]==CUTS_CHUNK_PROVENANCE
    assert request["original_artifact_acquisitions"]==acquisitions
    assert request["proof_native_commands"]==0 and request["artifact_download_attempts"]==1
    assert request["carrier_prefix"]==CUTS_CHUNK_CARRIER
    assert request["publish_mode"]=="expected-head-nonforce-single-ref"
    assert is_hex(request["expected_activation_parent_sha"],40)
    assert sha(control_bytes[CUTS_CHUNK_CONTROL_PATHS[1]])==CUTS_CHUNK_PRODUCER_SHA256
    assert request["controller_sha256"]==CUTS_CHUNK_PRODUCER_SHA256
    parts=[];offset=0
    sha256=hashlib.sha256()
    git_sha1=hashlib.sha1(b"blob "+str(binding["bytes"]).encode()+b"\0")
    for index,item in enumerate(chunk_map["chunks"]):
        size=2097152 if index<26 else 248070
        path="archive_parts/part-"+str(index).zfill(4)+".bin"
        assert type(item["index"]) is int and item["index"]==index
        assert type(item["offset"]) is int and item["offset"]==offset
        assert type(item["bytes"]) is int and item["bytes"]==size
        assert item["path"]==path and is_hex(item["sha256"],64) and is_hex(item["git_blob"],40)
        assert files[path]=={"bytes":size,"sha256":item["sha256"],"git_blob":item["git_blob"],
            "role":"unchanged-consecutive-original-zip-bytes"}
        part=bound_origin({"commit":binding["commit"],"path":CUTS_CHUNK_CARRIER+"/"+path,
            "local_file":"original_bound385c_chunks/"+PurePosixPath(path).name,
            "bytes":size,"sha256":item["sha256"],"git_blob":item["git_blob"]})
        assert len(part)==size
        parts.append(part);sha256.update(part);git_sha1.update(part);offset+=size
    assert offset==binding["bytes"]
    assert sha256.hexdigest()==binding["sha256"]
    assert git_sha1.hexdigest()==binding["computed_git_blob"]
    raw=b"".join(parts)
    assert len(raw)==binding["bytes"]
    CUTS_CHUNK_RAW_CACHE[cache_key]=raw
    return raw

def original_standalone_zip(spec):
    binding=spec["archive"]
    storage=binding.get("storage_schema")
    if storage==BOUNDARY_CHUNK_STORAGE_SCHEMA:
        assert spec["expected"]["module"]==BOUNDARY
        cache_key=(storage,sha(json.dumps(binding,sort_keys=True,separators=(",",":")).encode()),BOUNDARY)
    elif storage==CUTS_CHUNK_STORAGE_SCHEMA:
        assert spec["expected"]["module"]==CUTS
        cache_key=(storage,sha(json.dumps(binding,sort_keys=True,separators=(",",":")).encode()),CUTS)
    else:
        assert storage is None and spec["expected"]["module"] in ADDITIONAL_MODULES[:3]
        cache_key=(binding["commit"],binding["path"],binding["sha256"])
    if cache_key in ORIGINAL_STANDALONE_CACHE:
        return ORIGINAL_STANDALONE_CACHE[cache_key]
    if storage==BOUNDARY_CHUNK_STORAGE_SCHEMA:
        raw=boundary_chunk_zip(spec)
    elif storage==CUTS_CHUNK_STORAGE_SCHEMA:
        raw=cuts_chunk_zip(spec)
    else:
        raw=bound_origin(binding)
    assert len(raw)==binding["bytes"] and sha(raw)==binding["sha256"]
    bodies={};total=0
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos=archive.infolist()
        assert 0<len(infos)<=512
        names=set()
        for info in infos:
            name=info.filename
            assert name and len(name.encode("utf-8"))<=512
            assert "\\" not in name and "\x00" not in name
            plain=name[:-1] if info.is_dir() else name
            assert str(relative(plain))==plain and ".git" not in PurePosixPath(plain).parts
            assert name not in names;names.add(name)
            assert not info.flag_bits&1
            assert info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED)
            mode=stat.S_IFMT(info.external_attr>>16)
            assert mode in (0,stat.S_IFREG,stat.S_IFDIR)
            if info.is_dir():
                assert info.file_size==0
                continue
            assert mode!=stat.S_IFDIR and 0<=info.file_size<=64*1024**2
            total+=info.file_size
            assert total<=256*1024**2
            data=archive.read(info)
            assert len(data)==info.file_size
            bodies[name]=data
    assert spec["manifest"]["member"]=="artifact-bindings.json"
    manifest=json.loads(checked_member(bodies,spec["manifest"]))
    assert manifest["head"]==spec["expected"]["source_commit"] and manifest["mode"]=="standalone"
    pins=manifest["files"]
    assert set(bodies)==set(pins)|{"artifact-bindings.json"}
    for name,pin in pins.items():
        assert str(relative(name))==name
        assert len(bodies[name])==pin["bytes"] and sha(bodies[name])==pin["sha256"],name
    ORIGINAL_STANDALONE_CACHE[cache_key]=(raw,bodies)
    return raw,bodies

def restore_additional_module(spec,closure,old):
    expected=spec["expected"];module=expected["module"]
    assert module in ADDITIONAL_MODULES and module not in old
    assert all(m in old for m in expected["imports"]), "original dependency restoration order"
    raw,bodies=original_standalone_zip(spec)
    index=expected["target_index"];prefix=str(index).zfill(2)
    source_name="actual-target-files/"+str(module_path(module,".lean"))
    object_name="actual-target-files/"+str(module_path(module,".olean"))
    assert spec["source_member"]["member"]==source_name
    assert spec["object"]["member"]==object_name
    assert spec["audit_member"]["member"]=="actual-imported-audits/ImportedAudit"+str(index)+".lean.txt"
    assert spec["accepted_module"]["member"]=="accepted-modules/"+module+".json"
    assert spec["dependency_context"]["member"]=="dependency-context.json"
    assert spec["run_identity"]["member"]=="actual-run-identity.json"
    assert spec["native_result"]["member"]=="native-attempt-result.json"
    source=checked_member(bodies,spec["source_member"])
    audit=checked_member(bodies,spec["audit_member"])
    obj=checked_member(bodies,spec["object"])
    for role,data in (("source",source),("audit",audit)):
        assert len(data)==expected[role]["bytes"] and sha(data)==expected[role]["sha256"]
        actual_blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        assert actual_blob==expected[role]["git_blob"]
    assert [line.strip()[7:] for line in source.decode().splitlines()
            if line.strip().startswith("import ")]==expected["source_imports"]
    assert len(re.findall(r"(?m)^example\b",audit.decode()))==len(expected["endpoints"])
    assert re.findall(r"(?m)^#print axioms (.+)$",audit.decode())==expected["endpoints"]
    object_pin={"bytes":len(obj),"sha256":sha(obj)}
    accepted=json.loads(checked_member(bodies,spec["accepted_module"]))
    dep=json.loads(checked_member(bodies,spec["dependency_context"]))
    identity=json.loads(checked_member(bodies,spec["run_identity"]))
    outcome=json.loads(checked_member(bodies,spec["native_result"]))
    head=expected["source_commit"]
    assert identity["source_commit"]==head
    assert identity["github_run_id"]==str(expected["run_id"]) and identity["github_run_attempt"]=="1"
    assert identity["mode"]=="standalone"
    assert identity["canonical_verifier_invoked"] is False and identity["canonical_ledger_written"] is False
    assert accepted["status"]=="STANDALONE_ACCEPTED_MODULE" and accepted["module"]==module
    assert accepted["source_commit"]==head
    assert accepted["original_source_packet_commit"]==expected["original_source_packet_commit"]
    assert accepted["source_sha256"]==expected["source"]["sha256"]
    assert accepted["source_bytes"]==expected["source"]["bytes"]
    assert accepted["object"]==object_pin and accepted["endpoints"]==expected["endpoints"]
    assert accepted["explicit_imported_types"]==len(expected["endpoints"])
    assert accepted["trace"] is None and accepted["canonical_replay_key"] is None
    assert accepted["old_module_builds"]==accepted["old_module_replays"]==0
    assert accepted["canonical_verifier_invoked"] is False and accepted["ledger_written"] is False
    assert dep["status"]=="RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and dep["head"]==head
    assert dep["old_module_count"]==len(dep["dependencies"])
    assert dep["old_builds"]==dep["old_replays"]==dep["new_tool_builds"]==0
    assert dep["checker_source_commit"]==closure["runtime"]["checker_commit"]
    for name,item in old.items():
        if name in dep["dependencies"]:
            for role in ("source","object"):
                assert dep["dependencies"][name][role]=={
                    "bytes":item[role+"_bytes"],"sha256":item[role+"_sha256"]}
    for role,item in closure["toolchain"].items():
        assert dep["toolchain"][role]["sha256"]==item["sha256"]
    assert accepted["checker"]==dep["toolchain"]["checker"]
    assert accepted["dependency_context_sha256"]==sha(checked_member(bodies,spec["dependency_context"]))
    assert {v["module"]:v["sha256"] for v in dep["standard_imports"]}=={
        v["module"]:v["sha256"] for v in closure["standard_imports"]}
    direct={m:{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]}
        for m in expected["imports"]}
    receipts=[];logs={}
    for i,kind in enumerate(("compile","replay","audit")):
        name=prefix+"-"+kind
        pin=spec["stage_receipts"][i];logpin=spec["stage_logs"][i];started_pin=spec["stage_started"][i]
        assert pin["member"]=="stages/"+name+".json"
        assert logpin["member"]=="logs/"+name+".log"
        assert started_pin["member"]=="stages/"+name+".started.json"
        raw_stage=checked_member(bodies,pin)
        stage=json.loads(raw_stage);started=json.loads(checked_member(bodies,started_pin))
        log=checked_member(bodies,logpin)
        assert stage["status"]=="PASS" and stage["returncode"]==0
        assert stage["module"]==module and stage["kind"]==kind
        assert stage["timed_out"] is False and stage["interrupted"] is False
        assert stage["failure"] is None and stage["warning_seen"] is False
        assert stage["address_space_limit_bytes"]==CAP and len(stage["cpu_affinity"])==1
        assert 0<=stage["elapsed_seconds"]<=BUDGET and 0<=stage["aggregate_wall_seconds"]<=BUDGET
        assert stage["dependency_context_sha256"]==accepted["dependency_context_sha256"]
        assert stage["direct_dependency_bindings"]==direct
        assert stage["source_hashes_before"]==stage["source_hashes_after"]
        assert stage["source_hashes_before"][module]==expected["source"]["sha256"]
        assert stage["object_hashes_after"][module]==object_pin
        for other,pin_before in stage["object_hashes_before"].items():
            if other!=module:
                assert stage["object_hashes_after"][other]==pin_before
        if kind=="compile":
            assert stage["object_hashes_before"][module] is None
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"-o",
                str(module_path(module,".olean")),str(module_path(module,".lean"))]
        elif kind=="replay":
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["checker"]["path"],"-v",module]
        else:
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"ImportedAudit"+str(index)+".lean"]
        assert stage["command"]==expected_command
        for key in ("command","cwd","environment","module","kind","source_hashes_before",
                    "object_hashes_before","direct_dependency_bindings"):
            assert started[key]==stage[key]
        assert started["source_sha256"]==expected["source"]["sha256"]
        assert 0<started["timeout_seconds"]<=BUDGET
        assert stage["environment"]["LEAN_PATH"]==stage["cwd"]
        for key in ("LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"):
            assert stage["environment"][key]=="1"
        assert stage["log_sha256"]==sha(log)
        assert not re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry",log.decode("utf-8"))
        receipts.append({"name":name,"sha256":sha(raw_stage),"status":"PASS"})
        logs[kind]=log.decode("utf-8")
    assert accepted["stage_receipts"]==receipts
    compile_axioms=observed_axioms(logs["compile"])
    audit_axioms=observed_axioms(logs["audit"])
    assert set(compile_axioms)==set(expected["endpoints"])
    assert compile_axioms==audit_axioms==accepted["observed_axioms"]
    assert outcome["status"] in ("FAILED","STANDALONE_ACCEPTED_ALL_TARGETS")
    assert outcome["status"]==spec["original_cohort_status"]
    assert module in outcome["completed_modules"]
    assert outcome["produced_objects"][module]==object_pin
    assert outcome["native_stage_count"]==len(outcome["receipts"])>=3*index
    assert outcome["receipts"][3*(index-1):3*index]==receipts
    cohort_present="accepted-targets.json" in bodies
    if cohort_present:
        assert isinstance(spec["cohort_receipt"],dict)
        assert spec["cohort_receipt"]["member"]=="accepted-targets.json"
        cohort=json.loads(checked_member(bodies,spec["cohort_receipt"]))
        assert cohort["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS"
        assert cohort["source_commit"]==head
        if "original_source_packet_commits" in cohort:
            assert "original_source_packet_commit" not in cohort
            source_origins=cohort["original_source_packet_commits"]
            assert isinstance(source_origins,dict)
            assert set(source_origins)==set(cohort["modules"])
            assert all(is_hex(origin,40) for origin in source_origins.values())
            assert source_origins[module]==expected["original_source_packet_commit"]
            for original_module,original_receipt in cohort["modules"].items():
                assert original_receipt["original_source_packet_commit"]==source_origins[original_module]
        else:
            assert cohort["original_source_packet_commit"]==expected["original_source_packet_commit"]
            for original_receipt in cohort["modules"].values():
                assert original_receipt["original_source_packet_commit"]==cohort["original_source_packet_commit"]
        assert cohort["modules"][module]==accepted
        assert cohort["endpoint_count"]==cohort["explicit_imported_types"]
        assert cohort["endpoint_count"]==sum(len(v["endpoints"]) for v in cohort["modules"].values())
        assert cohort["old_module_builds"]==cohort["old_module_replays"]==0
        assert cohort["canonical_verifier_invoked"] is False and cohort["canonical_replay_ledger_used"] is False
    else:
        assert spec["cohort_receipt"] is None
    if outcome["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS":
        assert cohort_present
    review_raw=bound_origin(spec["intake_review"])
    assert isinstance(json.loads(review_raw),dict)
    for suffix,data in ((".lean",source),(".olean",obj)):
        dest=CONTEXT/module_path(module,suffix)
        put(dest,data);dest.chmod(0o444)
    record_name="original-additional/"+module
    if module==BOUNDARY and spec["archive"].get("storage_schema")==BOUNDARY_CHUNK_STORAGE_SCHEMA:
        record("original-inputs/"+Path(spec["archive"]["local_file"]).name+".provenance.json",{
            "schema":"p196-fixed-boundary-original-archive-reference-v1",
            "status":"VALIDATED_ORIGINAL_ARCHIVE_REFERENCED_WITHOUT_REDUNDANT_ZIP_COPY",
            "module":module,"original":BOUNDARY_CHUNK_ORIGINAL,
            "archive_descriptor":spec["archive"],
            "original_module_intake_descriptor":spec,
            "recovery_provenance":BOUNDARY_CHUNK_RECOVERY,
            "validated_archive_bytes":len(raw),"validated_archive_sha256":sha(raw),
            "computed_original_zip_git_blob":spec["archive"]["computed_git_blob"],
            "computed_original_zip_git_blob_status":"COMPUTED_ONLY",
            "original_zip_git_blob":None,"original_zip_git_blob_status":"ABSENT",
            "original_archive_body_embedded_in_this_evidence":False,
            "original_archive_custody":"IMMUTABLE_AUTHENTICATED_CONSECUTIVE_CHUNKS",
            "original_member_receipt_and_object_checks_unchanged":True})
    else:
        binding=spec["archive"]
        chunk_only=binding.get("storage_schema")==CUTS_CHUNK_STORAGE_SCHEMA
        record("original-inputs/"+Path(binding["local_file"]).name+".provenance.json",{
            "schema":"p196-fixed-width21-original-archive-reference-v1",
            "status":"VALIDATED_ORIGINAL_ARCHIVE_REFERENCED_WITHOUT_REDUNDANT_ZIP_COPY",
            "module":module,"original_module_intake_descriptor":spec,
            "archive_descriptor":binding,"validated_archive_bytes":len(raw),
            "validated_archive_sha256":sha(raw),
            "computed_original_zip_git_blob":binding["computed_git_blob"] if chunk_only else binding["git_blob"],
            "computed_original_zip_git_blob_status":"COMPUTED_ONLY" if chunk_only else "STORED",
            "original_zip_git_blob":None if chunk_only else binding["git_blob"],
            "original_zip_git_blob_status":"ABSENT" if chunk_only else "STORED",
            "storage_provenance":CUTS_CHUNK_PROVENANCE if chunk_only else None,
            "original_archive_body_embedded_in_this_evidence":False,
            "original_archive_custody":"IMMUTABLE_AUTHENTICATED_CONSECUTIVE_CHUNKS" if chunk_only else "IMMUTABLE_ORIGINAL_WHOLE_ZIP_BLOB",
            "original_member_receipt_and_object_checks_unchanged":True})
    put(EVIDENCE/record_name/"intake-review.json",review_raw)
    selected=[spec[n] for n in ("manifest","accepted_module","source_member","audit_member",
        "dependency_context","run_identity","native_result")]
    selected+=spec["stage_receipts"]+spec["stage_logs"]+spec["stage_started"]
    if spec["cohort_receipt"] is not None: selected.append(spec["cohort_receipt"])
    for pin in selected:
        put(EVIDENCE/record_name/relative(pin["member"]),checked_member(bodies,pin))
    record("original-additional-restoration/"+module+".json",{
        "status":"RESTORED_ORIGINAL_STANDALONE_ACCEPTED_MODULE",
        "module":module,"original_run_id":expected["run_id"],"original_head":head,
        "original_cohort_status":outcome["status"],"archive_sha256":sha(raw),
        "manifest_sha256":spec["manifest"]["sha256"],
        "accepted_module_sha256":spec["accepted_module"]["sha256"],
        "source":{"bytes":len(source),"sha256":sha(source)},"object":object_pin,
        "original_stage_receipts":receipts,"observed_axioms":audit_axioms,
        "selected_endpoints":expected["endpoints"],"canonical_replay_key":None,"trace":None,
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "unused_historical_modules_not_restored":True,"ledger_written":False})
    return {"module":module,"source_bytes":len(source),"source_sha256":sha(source),
        "object_bytes":len(obj),"object_sha256":sha(obj)}

def validated_specs(scope):
    assert scope["additional_original_inputs_ready"] is True, "BLOCKED: original Cuts custody is pending"
    inputs=json.loads((HERE/"WIDTH21_ORIGINAL_INPUTS.json").read_text())
    assert inputs["schema"]=="p196-width21-five-original-inputs-v1"
    assert inputs["modules"]==ADDITIONAL_MODULES
    bindings=inputs["descriptor_bindings"]
    assert set(bindings)==set(ADDITIONAL_MODULES[:4])
    slot=json.loads((HERE/"CUTS_INTAKE.json").read_text())
    assert slot["schema"]=="p196-width21-cuts-original-intake-slot-v1"
    assert slot["status"]=="BOUND_ORIGINAL_STANDALONE_MODULE_INTAKE"
    assert slot["module"]==CUTS and slot["expected"]==FIXED_CASES[4]["expected"]
    assert slot["object_expected"]==FIXED_CASES[4]["object"]
    assert isinstance(slot["descriptor_binding"],dict)
    result=[]
    for case in FIXED_CASES:
        module=case["expected"]["module"]
        binding=slot["descriptor_binding"] if module==CUTS else bindings[module]
        spec=json.loads(bound_origin(binding))
        assert spec["schema"]==case["descriptor_schema"]
        assert spec["expected"]==case["expected"]
        assert spec["original_cohort_status"]==case["original_cohort_status"]
        assert {k:spec["object"][k] for k in ("bytes","sha256")}==case["object"]
        assert spec["canonical_replay_key"] is None
        if case["key"]=="scalar":
            assert "status" not in spec and "original_artifact_metadata" not in spec
            assert spec["standalone_trace"] is None and spec["cohort_receipt"] is None
            assert {k:spec["expected_object"][k] for k in ("bytes","sha256")}==case["object"]
        else:
            assert spec["status"]==case["descriptor_status"]
            assert spec["old_builds"]==spec["old_replays"]==0 and spec["trace"] is None
            metadata=spec["original_artifact_metadata"]
            for key,value in case["original_artifact_metadata"].items():
                assert metadata[key]==value
        if case["key"]!="cuts":
            assert spec["archive"]==case["archive"] and spec["intake_review"]==case["intake_review"]
        else:
            archive=spec["archive"]
            assert archive["storage_schema"]==CUTS_CHUNK_STORAGE_SCHEMA
            assert archive["bytes"]==54774022 and archive["sha256"]==CUTS_CHUNK_ORIGINAL["artifact_sha256"]
            assert archive["path"] is None and archive["git_blob"] is None
            assert archive["whole_blob_status"]=="ABSENT"
            assert archive["local_file"]=="original-bound385c-artifact.zip"
            assert archive["local_file_role"]=="RECONSTRUCTED_EVIDENCE_NAME_ONLY"
            assert archive["original_artifact_acquisitions"]=={"prior":0,"current":1,"total":1}
            assert is_hex(archive["commit"],40) and is_hex(archive["computed_git_blob"],40)
            assert slot["carrier_commit"]==archive["commit"]
            assert slot["archive"]==archive and slot["intake_review"]==spec["intake_review"]
            assert spec["intake_review"]["local_file"]=="original-bound385c-intake-review.json"
            assert spec["cohort_receipt"] is None
        if case["original_cohort_status"]=="STANDALONE_ACCEPTED_ALL_TARGETS":
            assert isinstance(spec["cohort_receipt"],dict)
        for name in ("stage_receipts","stage_logs","stage_started"):
            assert len(spec[name])==3
        review=json.loads(bound_origin(spec["intake_review"]))
        assert review["schema"]==case["report_schema"] and review["status"]==case["report_status"]
        assert review["checks_failed"]==0 and review["blockers"]==[]
        for value in (module,case["expected"]["run_id"],case["expected"]["source_commit"],
                      case["expected"]["source"]["sha256"],case["object"]["sha256"]):
            assert contains_node(review,value)
        if case["key"]=="scalar":
            assert review["original_cohort_status"]=="FAILED" and review["whole_cohort_acceptance"] is None
            artifact=review["artifact"]
            for key,value in (("id",17861010139),("bytes",8224782),
                              ("sha256",case["archive"]["sha256"]),
                              ("git_blob",case["archive"]["git_blob"]),
                              ("carrier_commit",case["archive"]["commit"]),
                              ("carrier_path",case["archive"]["path"])):
                assert artifact[key]==value
        result.append(spec)
    assert [item["expected"]["module"] for item in result]==ADDITIONAL_MODULES
    return result

def restore(here,context,evidence,closure,old,scope):
    global HERE,CONTEXT,EVIDENCE
    assert Path(here).resolve()==Path(__file__).resolve().parent
    HERE=Path(here);CONTEXT=Path(context);EVIDENCE=Path(evidence)
    assert len(old)==10 and not set(ADDITIONAL_MODULES)&set(old)
    specs=validated_specs(scope)
    restored={}
    for spec in specs:
        module=spec["expected"]["module"]
        item=restore_additional_module(spec,closure,old)
        assert module not in old and item["module"]==module
        old[module]=item;restored[module]=item
    assert len(old)==15 and set(restored)==set(ADDITIONAL_MODULES)
    record("original-five-width21-dependencies.json",{
        "status":"REUSED_FIVE_ORIGINAL_ACCEPTED_MODULES","modules":ADDITIONAL_MODULES,
        "descriptor_bindings_sha256":digest(HERE/"WIDTH21_ORIGINAL_INPUTS.json"),
        "cuts_intake_sha256":digest(HERE/"CUTS_INTAKE.json"),
        "original_cohort_status":{spec["expected"]["module"]:spec["original_cohort_status"] for spec in specs},
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "raw_original_archives_reembedded":0,"ledger_written":False})
    return restored
