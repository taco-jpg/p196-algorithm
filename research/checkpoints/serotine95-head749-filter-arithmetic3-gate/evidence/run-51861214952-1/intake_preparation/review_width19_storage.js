"use strict";
function reviewWidth19WholeZipStorage(I,U){
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],C=(id,p)=>checks.push({id:"whole_zip_storage:"+id,status:p===true?"PASS":"FAIL"});
 const hex=(x,n)=>typeof x==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(x);
 const object=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 const safe=p=>typeof p==="string"&&p.length>0&&U.utf8encode(p).length<=512&&!p.startsWith("/")&&!/^[A-Za-z]:/.test(p)&&!/[\\\x00-\x1f\x7f]/.test(p)&&!p.split("/").some(s=>s===""||s==="."||s===".."||s.toLowerCase()===".git");
 const D=makeStreamingDigests(),git=b=>{const s=D.gitCreate(b.length);D.update(s,b);return D.finish(s);};
 const CP="research/checkpoints/serotine95-head749-filter-arithmetic3-gate/evidence/run-51861214952-1/original-byte-carrier";
 const SHA="13b0636dd7afab7494bcfe2a5ee90017cf44dae021c0d85ac71e3ddf39ab0c91";
 const record=(f,id,commit,path)=>{
  if(!object(f)||typeof f.content!=="string")throw Error("Missing complete storage metadata "+id);
  const b=U.utf8encode(f.content);if(b.length>16777216)throw Error("Storage metadata exceeds original API bound "+id);
  C(id+"_full_bytes",f.bytes===b.length&&f.sha256===U.sha256(b)&&f.git_blob===git(b)&&f.api_git_blob===f.git_blob);
  C(id+"_immutable_locator",f.commit===commit&&f.path===path);
  const v=JSON.parse(f.content);C(id+"_json_object",object(v));return v;
 };
 C("actual_carrier_locator",object(I.carrier)&&hex(I.carrier.commit,40)&&I.carrier.prefix===CP);
 const expectedBytes=U.utf8encode(I.expectedBindingFile.content);
 C("fixed_expected_document",expectedBytes.length===30687&&U.sha256(expectedBytes)==="538b12e5d00a4a95529b4a04fd28c0e1e8c439124759496b7baa50424bb9a07e"&&eq(JSON.parse(I.expectedBindingFile.content),I.expected));
 const E=I.expected;
 const O=record(I.originalAcceptanceFile,"original_acceptance","547d8d0a2788e67ec523115ac27c17c2e88b1efc","research/checkpoints/serotine95-head749-filter-arithmetic3-gate/evidence/run-51861214952-1/ORIGINAL_ACCEPTANCE.json");
 C("fixed_original_acceptance_pin",I.originalAcceptanceFile.bytes===66765&&I.originalAcceptanceFile.sha256==="d2c8b125e581d7a6b3795be15befe7fdf63794395563fda4c08545d8620a2675"&&I.originalAcceptanceFile.git_blob==="fc2f42278622a8119306241354b14ee09c0ca806"&&eq(O,I.originalAcceptance));
 const root=record(I.rootReviewReference,"original_root_control",E.root_control_review.commit,E.root_control_review.path);
 C("original_root_control_pin",["bytes","sha256","git_blob"].every(k=>I.rootReviewReference[k]===E.root_control_review[k])&&eq(root,I.rootReviewReference.data));
 const K=record(I.chunkMapFile,"chunk_map",I.carrier.commit,CP+"/archive_parts/CHUNKS.json");
 const F=record(I.fileManifestFile,"file_manifest",I.carrier.commit,CP+"/FILE_MANIFEST.json");
 const R=record(I.transportReceiptFile,"transport_receipt",I.carrier.commit,CP+"/TRANSPORT_RECEIPT.json");
 const M=record(I.originalMemberMapFile,"original_member_map",I.carrier.commit,CP+"/ORIGINAL_MEMBERS.json");
 const artifact=record(I.originalArtifactFile,"original_artifact_metadata",I.carrier.commit,CP+"/transport/original-artifact.json");
 const job=record(I.originalJobFile,"original_job_metadata",I.carrier.commit,CP+"/transport/original-job.json");
 const run=record(I.originalRunFile,"original_run_metadata",I.carrier.commit,CP+"/transport/original-run.json");
 const request=record(I.archivalRequestFile,"archival_request",I.carrier.commit,CP+"/transport/REQUEST.json");
 C("parsed_inputs_are_original_file_bytes",eq(K,I.chunks)&&eq(F,I.fileManifest)&&eq(R,I.transportReceipt)&&eq(M,I.map)&&eq(artifact,I.apiArtifact)&&eq(job,I.apiJob)&&eq(run,I.apiRun));
 C("fixed_original_dictionary",eq(K.original,E.original)&&eq(F.original,E.original)&&eq(R.original,E.original)&&eq(M.original,E.original)&&eq(request.original,E.original));
 C("whole_zip_identity",I.zip.bytes===7974468&&I.zip.sha256===SHA&&hex(I.zip.git_blob,40)&&I.carrierZipGit===I.zip.git_blob&&K.original_zip_git_blob===I.zip.git_blob&&R.original_zip_git_blob===I.zip.git_blob);
 C("whole_zip_schema",K.schema==="p196-exact-consecutive-zip-chunks-v1"&&F.schema==="p196-carrier-file-inventory-v1"&&R.schema==="p196-original-byte-carrier-receipt-v1");
 C("not_chunk_only_semantics",!Object.prototype.hasOwnProperty.call(K,"storage_schema")&&!Object.prototype.hasOwnProperty.call(F,"storage_schema")&&!Object.prototype.hasOwnProperty.call(R,"storage_schema"));
 C("fixed_chunk_header",K.bytes===7974468&&K.sha256===SHA&&Array.isArray(K.chunks)&&K.chunks.length===4);
 const chunkKeys=["index","offset","path","bytes","sha256","git_blob"].sort(),chunkPaths=[];
 for(let i=0;i<4;i++){
  const p=K.chunks[i],path="archive_parts/part-"+String(i).padStart(4,"0")+".bin";chunkPaths.push(path);
  C("exact_chunk:"+i,object(p)&&eq(Object.keys(p).sort(),chunkKeys)&&p.index===i&&p.offset===i*2097152&&p.path===path&&p.bytes===(i===3?1683012:2097152)&&hex(p.sha256,64)&&hex(p.git_blob,40));
 }
 C("inventory_is_bounded_actual_files",object(F.files)&&Object.keys(F.files).length>4&&Object.keys(F.files).length+2<=280&&Object.keys(F.files).every(safe)&&Object.values(F.files).every(p=>object(p)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&p.bytes<=67108864&&hex(p.sha256,64)&&hex(p.git_blob,40)));
 const whole=F.files["original-artifact.zip"];
 C("actual_whole_zip_inventory_entry",object(whole)&&whole.bytes===7974468&&whole.sha256===SHA&&whole.git_blob===I.zip.git_blob&&whole.role==="unchanged-original-artifact-zip");
 C("inventory_exact_exclusions",eq(F.excludes,["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"])&&!Object.prototype.hasOwnProperty.call(F.files,"FILE_MANIFEST.json")&&!Object.prototype.hasOwnProperty.call(F.files,"TRANSPORT_RECEIPT.json"));
 C("only_exact_chunk_paths",eq(Object.keys(F.files).filter(p=>p.startsWith("archive_parts/")).sort(),[...chunkPaths,"archive_parts/CHUNKS.json"].sort()));
 for(const p of K.chunks){const f=F.files[p.path];C("stored_chunk_pin:"+p.index,object(f)&&["bytes","sha256","git_blob"].every(k=>f[k]===p[k])&&f.role==="unchanged-consecutive-original-zip-bytes");}
 const metadataPins=[
 ["archive_parts/CHUNKS.json",I.chunkMapFile,"transport-chunk-map"],
 ["ORIGINAL_MEMBERS.json",I.originalMemberMapFile,"complete-original-member-map"],
 ["transport/original-artifact.json",I.originalArtifactFile,"unchanged-github-api-response"],
 ["transport/original-job.json",I.originalJobFile,"unchanged-github-api-response"],
 ["transport/original-run.json",I.originalRunFile,"unchanged-github-api-response"],
 ["transport/REQUEST.json",I.archivalRequestFile,"exact-archival-activation-control"]
 ];
 for(const [path,pin,role]of metadataPins){const f=F.files[path];C("stored_metadata:"+path,object(f)&&["bytes","sha256","git_blob"].every(k=>f[k]===pin[k])&&f.role===role);}
 C("member_map_identity",M.schema==="p196-complete-original-zip-member-map-v1"&&M.mathematical_acceptance===null&&M.member_count===Object.keys(M.members).length&&M.member_count>0&&M.member_count<=240&&M.manifest_pin_count===M.member_count-1&&M.uncompressed_bytes===I.zip.uncompressed_bytes&&M.uncompressed_bytes<=268435456);
 C("exact_member_inventory_set",eq(Object.keys(F.files).filter(p=>p.startsWith("members/")).sort(),Object.keys(M.members).map(p=>"members/"+p).sort()));
 for(const [path,m]of Object.entries(M.members)){const f=F.files["members/"+path];C("stored_original_member:"+path,safe(path)&&m.carrier_path==="members/"+path&&object(f)&&["bytes","sha256","git_blob"].every(k=>f[k]===m[k])&&f.role==="unchanged-original-zip-member");}
 C("receipt_archive_identity",R.original_archive_bytes===7974468&&R.original_archive_sha256===SHA&&R.original_zip_chunk_count===4&&R.original_zip_verified===true&&R.storage_authorization_forwarded===false);
 C("receipt_member_verification",R.original_member_count===M.member_count&&R.original_manifest_pin_count===M.manifest_pin_count&&R.all_original_member_crc_and_manifest_pins_verified===true&&R.original_manifest_sha256===M.original_manifest_sha256);
 C("receipt_storage_success_without_ref_claim",R.status==="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"&&R.carrier_prefix===CP&&R.all_original_bytes_preserved===true&&R.ref_update_status==="NOT_ATTEMPTED"&&R.carrier_commit_identity==="EMITTED_SEPARATELY_AFTER_COMMIT_AND_PUBLIC_READBACK"&&hex(R.archival_activation_head,40));
 C("one_guarded_first_request",R.artifact_download_attempts===1&&request.artifact_download_attempts===1&&E.original.run_id===51861214952);
 C("root_frozen_transport_contract",request.schema==="p196-r95-fixed-original-archive-request-v1"&&request.status==="FROZEN"&&request.root_control_review==="PASS"&&request.branch==="research/serotine95-head74-partial-custody-20261224"&&request.publish_mode==="expected-head-nonforce-single-ref"&&hex(request.expected_activation_parent_sha,40)&&request.proof_native_commands===0&&request.carrier_prefix===CP&&request.workflow===".github/workflows/research-serotine95-head74-partial-archive.yml");
 C("exact_reviewed_transport_pins",request.controller_sha256==="4843f6a8a359d15e653bf4f8d42782a002f4973c740fe62c9e6ec3b9917b4e97"&&request.hook_sha256==="6fe6e5c9ea0a678cf3c9b3a2895cedde370bfb1793a8ef7eeeaa4b750ab5efc0"&&request.workflow_sha256==="4b8ecdb83b804b7d77232cc53e8d6f6fedf036091e4f4c457256dec1bf36fc61");
 for(const [path,key]of [["transport/archive_original.py","controller_sha256"],["transport/expected_head_hook.py","hook_sha256"],["transport/research-serotine95-head74-partial-archive.yml.txt","workflow_sha256"]])C("retained_activation_control:"+path,object(F.files[path])&&F.files[path].sha256===request[key]&&F.files[path].role==="exact-archival-activation-control");
 C("original_run_identity",run.id===E.run&&run.run_attempt===1&&run.head_sha===E.head&&run.head_branch==="research/serotine95-width19-sixteen-terminal-20261224"&&run.status==="completed"&&run.conclusion==="success"&&run.event==="push");
 C("no_new_mathematical_or_native_credit",F.mathematical_acceptance===null&&R.mathematical_acceptance===null&&R.proof_native_commands===0);
 const failed=checks.filter(x=>x.status!=="PASS");
 return {schema:"p196-width19-original-whole-zip-storage-validation-v1",status:failed.length?"FAILED":"ORIGINAL_WHOLE_ZIP_AND_CHUNK_METADATA_VERIFIED",checks,checks_failed:failed.length,checks_passed:checks.length-failed.length,blockers:failed.map(x=>x.id),archive:{format:"zip",commit:I.carrier.commit,path:CP+"/original-artifact.zip",git_blob:I.zip.git_blob,bytes:7974468,sha256:SHA,local_file:"original-width19-artifact.zip"},original_artifact_requests:0,new_native_calls:0,old_validator_reexecutions:0};
}
