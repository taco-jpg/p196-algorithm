"use strict";
function reviewSixWidthUpperChunkStorage(I,U){
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],C=(id,p)=>checks.push({id:"chunk_storage:"+id,status:p===true?"PASS":"FAIL"});
 const hex=(x,n)=>typeof x==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(x);
 const object=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 const safe=p=>typeof p==="string"&&p.length>0&&U.utf8encode(p).length<=512&&!p.startsWith("/")&&!/^[A-Za-z]:/.test(p)&&!/[\\\x00-\x1f\x7f]/.test(p)&&!p.split("/").some(s=>s===""||s==="."||s===".."||s.toLowerCase()===".git");
 const D=makeStreamingDigests(),git=b=>{const s=D.gitCreate(b.length);D.update(s,b);return D.finish(s);};
 const CP="research/checkpoints/serotine95-affine-nine-consumers-native-gate/evidence/run-51988287411-1/original-byte-carrier";
 const SP="research/checkpoints/serotine95-affine-nine-consumers-native-gate/transport-six-width-upper-original/STORAGE_CONTRACT.json";
 const SHA="549551210c77f1e4ed280ddbc426806f1b892b6cc63d159cf9d6683b322d1910";
 const record=(f,id,commit,path)=>{
  if(!object(f)||typeof f.content!=="string")throw Error("Missing complete storage metadata "+id);
  const b=U.utf8encode(f.content);if(b.length>16777216)throw Error("Storage metadata exceeds original API bound "+id);
  C(id+"_full_bytes",f.bytes===b.length&&f.sha256===U.sha256(b)&&f.git_blob===git(b)&&f.api_git_blob===f.git_blob);
  C(id+"_immutable_locator",f.commit===commit&&f.path===path);
  const v=JSON.parse(f.content);C(id+"_json_object",object(v));return v;
 };
 C("actual_carrier_locator",object(I.carrier)&&hex(I.carrier.commit,40)&&I.carrier.prefix===CP);
 const S=record(I.storageContractFile,"producer_contract","0aab075511a3063f1fa881e2de0ae178ff12b0ff",SP);
 C("fixed_contract_pin",I.storageContractFile.bytes===10586&&I.storageContractFile.sha256==="9410dc5d439424adec28370e9d8563893e29c0774c34865577137826125f0f48"&&I.storageContractFile.git_blob==="415f4710e7babc3a4dab1cb86e7f203d67ca1a48");
 C("fixed_contract_schema_and_caps",S.schema==="p196-six-width-upper-chunk-only-storage-contract-v1"&&S.caps.archive_bytes===67108864&&S.caps.member_bytes===67108864&&S.caps.total_expanded_bytes===268435456&&S.caps.zip_members===256&&S.caps.carrier_files===272&&S.caps.api_response_bytes===16777216&&S.caps.chunk_bytes===2097152&&S.caps.copier_wall_seconds===1200);
 const K=record(I.chunkMapFile,"chunk_map",I.carrier.commit,CP+"/archive_parts/CHUNKS.json");
 const F=record(I.fileManifestFile,"file_manifest",I.carrier.commit,CP+"/FILE_MANIFEST.json");
 const R=record(I.transportReceiptFile,"transport_receipt",I.carrier.commit,CP+"/TRANSPORT_RECEIPT.json");
 const M=record(I.originalMemberMapFile,"original_member_map",I.carrier.commit,CP+"/ORIGINAL_MEMBERS.json");
 C("parsed_inputs_are_original_file_bytes",eq(K,I.chunks)&&eq(F,I.fileManifest)&&eq(R,I.transportReceipt)&&eq(M,I.map));
 C("computed_archive_identity_not_whole_blob",I.carrierZipGit===null&&I.zip.bytes===10791069&&I.zip.sha256===SHA&&hex(I.zip.git_blob,40));
 const acquisitions={prior:0,current:1,total:1};
 for(const [name,v,schema] of [["chunks",K,"p196-exact-consecutive-zip-chunks-v2"],["inventory",F,"p196-carrier-file-inventory-v2"],["receipt",R,"p196-original-byte-carrier-receipt-v2"]]){
  C(name+"_schema",v.schema===schema&&v.storage_schema==="p196-six-width-upper-chunk-only-storage-v1");
  C(name+"_whole_blob_absent",v.original_zip_git_blob===null&&v.original_zip_path===null&&v.original_zip_git_blob_status==="ABSENT");
  C(name+"_computed_identity",v.computed_original_zip_git_blob===I.zip.git_blob&&v.computed_original_zip_git_blob_status==="COMPUTED_ONLY");
  C(name+"_fixed_original",eq(v.original,S.original));
  C(name+"_exact_acquisition_provenance",eq(v.original_artifact_acquisitions,acquisitions)&&eq(v.storage_provenance,S.storage_provenance));
 }
 C("fixed_chunk_header",K.bytes===10791069&&K.sha256===SHA&&K.chunk_bytes===2097152&&K.chunk_count===6&&Array.isArray(K.chunks)&&K.chunks.length===6);
 const chunkKeys=["index","offset","path","bytes","sha256","git_blob"].sort();
 const chunkPaths=[];
 for(let i=0;i<6;i++){
  const p=K.chunks[i],path="archive_parts/part-"+String(i).padStart(4,"0")+".bin";chunkPaths.push(path);
  C("exact_chunk:"+i,object(p)&&eq(Object.keys(p).sort(),chunkKeys)&&p.index===i&&p.offset===i*2097152&&p.path===path&&p.bytes===(i===5?305309:2097152)&&hex(p.sha256,64)&&hex(p.git_blob,40));
 }
 const mapPin={path:"archive_parts/CHUNKS.json",bytes:I.chunkMapFile.bytes,sha256:I.chunkMapFile.sha256,git_blob:I.chunkMapFile.git_blob};
 C("chunk_map_pin_is_file_identity",mapPin.bytes>0&&mapPin.bytes<2097152&&mapPin.bytes!==10791069&&mapPin.sha256!==SHA&&mapPin.git_blob!==I.zip.git_blob&&eq(F.original_zip_chunk_map,mapPin)&&eq(R.original_zip_chunk_map,mapPin));
 C("inventory_archive_identity",F.original_archive_bytes===10791069&&F.original_archive_sha256===SHA&&F.original_zip_chunk_count===6);
 C("receipt_archive_identity",R.original_archive_bytes===10791069&&R.original_archive_sha256===SHA&&R.original_zip_chunk_count===6&&R.original_zip_verified===true);
 C("inventory_is_bounded_actual_files",object(F.files)&&Object.keys(F.files).length>4&&Object.keys(F.files).length+2<=272&&Object.keys(F.files).every(safe)&&Object.values(F.files).every(p=>object(p)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&p.bytes<=67108864&&hex(p.sha256,64)&&hex(p.git_blob,40)&&p.git_blob!==I.zip.git_blob));
 C("no_whole_zip_inventory_entry",!Object.prototype.hasOwnProperty.call(F.files,"original-artifact.zip")&&!Object.prototype.hasOwnProperty.call(F.files,"original.zip")&&!Object.keys(F.files).some(p=>p.split("/").pop()==="original-artifact.zip"));
 C("inventory_exact_exclusions",eq(F.excludes,["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"])&&!Object.prototype.hasOwnProperty.call(F.files,"FILE_MANIFEST.json")&&!Object.prototype.hasOwnProperty.call(F.files,"TRANSPORT_RECEIPT.json"));
 C("only_exact_chunk_paths",eq(Object.keys(F.files).filter(p=>p.startsWith("archive_parts/")).sort(),[...chunkPaths,"archive_parts/CHUNKS.json"].sort()));
 for(const p of K.chunks){const f=F.files[p.path];C("stored_chunk_pin:"+p.index,object(f)&&["bytes","sha256","git_blob"].every(k=>f[k]===p[k])&&f.role==="unchanged-consecutive-original-zip-bytes");}
 C("stored_chunk_map_pin",object(F.files[mapPin.path])&&["bytes","sha256","git_blob"].every(k=>F.files[mapPin.path][k]===mapPin[k])&&F.files[mapPin.path].role==="transport-chunk-map");
 C("member_map_identity",M.schema==="p196-complete-original-zip-member-map-v1"&&eq(M.original,S.original)&&M.mathematical_acceptance===null&&M.member_count===Object.keys(M.members).length&&M.member_count===256&&M.member_count<=256&&M.manifest_pin_count===M.member_count-1&&M.uncompressed_bytes===I.zip.uncompressed_bytes&&M.uncompressed_bytes<=268435456);
 C("stored_member_map_pin",object(F.files["ORIGINAL_MEMBERS.json"])&&["bytes","sha256","git_blob"].every(k=>F.files["ORIGINAL_MEMBERS.json"][k]===I.originalMemberMapFile[k])&&F.files["ORIGINAL_MEMBERS.json"].role==="complete-original-member-map");
 C("exact_member_inventory_set",eq(Object.keys(F.files).filter(p=>p.startsWith("members/")).sort(),Object.keys(M.members).map(p=>"members/"+p).sort()));
 for(const [path,m] of Object.entries(M.members)){const f=F.files["members/"+path];C("stored_original_member:"+path,safe(path)&&m.carrier_path==="members/"+path&&object(f)&&["bytes","sha256","git_blob"].every(k=>f[k]===m[k])&&f.role==="unchanged-original-zip-member");}
 C("receipt_member_verification",R.original_member_count===M.member_count&&R.original_manifest_pin_count===M.manifest_pin_count&&R.all_original_member_crc_and_manifest_pins_verified===true&&R.original_manifest_sha256===M.original_manifest_sha256);
 C("receipt_storage_success_without_ref_claim",R.status==="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"&&R.carrier_prefix===CP&&R.all_original_bytes_preserved===true&&R.ref_update_status==="NOT_ATTEMPTED"&&R.carrier_commit_identity==="EMITTED_SEPARATELY_AFTER_COMMIT_AND_PUBLIC_READBACK"&&R.archival_activation_head===I.expected.archive_activation&&R.archival_run_id===I.expected.archive_run);
 C("receipt_one_current_request_one_total",R.artifact_download_attempts===1&&eq(R.original_artifact_acquisitions,acquisitions));
 const controlReview=reviewSixWidthUpperTransportControls(I,U,S,F,R);checks.push(...controlReview.checks);
 C("no_new_mathematical_or_native_credit",F.mathematical_acceptance===null&&R.mathematical_acceptance===null&&R.proof_native_commands===0);
 const failed=checks.filter(x=>x.status!=="PASS");
 return {schema:"p196-six-width-upper-chunk-storage-validation-v1",status:failed.length?"FAILED":"CHUNK_ONLY_STORAGE_METADATA_VERIFIED",checks,checks_failed:failed.length,checks_passed:checks.length-failed.length,blockers:failed.map(x=>x.id),archive:{storage_schema:"p196-six-width-upper-chunk-only-storage-v1",format:"zip",commit:I.carrier.commit,path:null,git_blob:null,whole_blob_status:"ABSENT",bytes:10791069,sha256:SHA,computed_git_blob:I.zip.git_blob,chunks_manifest:{commit:I.carrier.commit,path:I.chunkMapFile.path,bytes:mapPin.bytes,sha256:mapPin.sha256,git_blob:mapPin.git_blob,relative_path:mapPin.path},original_artifact_acquisitions:acquisitions},original_artifact_requests:0,new_native_calls:0,old_validator_reexecutions:0};
}

function reviewSixWidthUpperTransportControls(I,U,S,F,R){
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],C=(id,p)=>checks.push({id:"transport_controls:"+id,status:p===true?"PASS":"FAIL"});
 const object=x=>x!==null&&typeof x==="object"&&!Array.isArray(x),hex=(x,n)=>typeof x==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(x);
 const E=I.expected,CP=I.carrier.prefix,DS=makeStreamingDigests(),git=b=>{const h=DS.gitCreate(b.length);DS.update(h,b);return DS.finish(h);};
 const pin=(f,id,path,role)=>{
  if(!object(f)||typeof f.content!=="string")throw Error("Missing complete transport-control metadata "+id);
  const b=U.utf8encode(f.content),m=F.files[path];
  if(b.length>16777216)throw Error("Transport-control metadata exceeds original API bound "+id);
  C(id+"_complete_file_identity",f.bytes===b.length&&f.sha256===U.sha256(b)&&f.git_blob===git(b)&&f.api_git_blob===f.git_blob);
  C(id+"_actual_carrier_locator",f.commit===I.carrier.commit&&f.path===CP+"/"+path);
  C(id+"_actual_inventory_binding",object(m)&&["bytes","sha256","git_blob"].every(k=>m[k]===f[k])&&m.role===role);
  const parsed=JSON.parse(f.content);C(id+"_json_object",object(parsed));return parsed;
 };
 const B=pin(I.controlBundleFile,"bundle","transport/CONTROL_BUNDLE.json","exact-archival-activation-control-bundle");
 const paths=S.control_provenance.exact_repository_paths,requestPath=paths[0],decoded={};
 C("bundle_schema_exact_four_paths",B.schema==="p196-six-width-upper-exact-transport-controls-v1"&&object(B.files)&&paths.length===4&&eq(Object.keys(B.files).sort(),paths.slice().sort()));
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 for(const path of paths){
  const x=B.files[path];if(!object(x)||typeof x.content!=="string")throw Error("Missing control-bundle entry "+path);
  const canonical=/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(x.content)&&
   (!x.content.endsWith("==")||(alphabet.indexOf(x.content[x.content.length-3])&15)===0)&&
   (!x.content.endsWith("=")||x.content.endsWith("==")||(alphabet.indexOf(x.content[x.content.length-2])&3)===0);
  C("base64_shape:"+path,eq(Object.keys(x).sort(),["bytes","content","encoding","git_blob","sha256"].sort())&&x.encoding==="base64"&&canonical&&Number.isSafeInteger(x.bytes)&&x.bytes>0&&x.bytes<=16777216&&x.content.length===4*Math.ceil(x.bytes/3));
  if(!canonical||x.content.length>22369624)throw Error("Noncanonical or oversized transport-control content");
  const raw=U.b64decode(x.content);
  C("decoded_control_identity:"+path,raw.length===x.bytes&&U.sha256(raw)===x.sha256&&git(raw)===x.git_blob);
  decoded[path]=U.utf8decode(raw);
  if(path!==requestPath)C("reviewed_control_source:"+path,object(E.transport_controls[path])&&["bytes","sha256","git_blob"].every(k=>E.transport_controls[path][k]===x[k]));
 }
 const request=JSON.parse(decoded[requestPath]),template=E.transport_request_template,normalized=JSON.parse(JSON.stringify(request));
 C("exact_freeze_field_set",eq(E.transport_request_freeze_fields,["status","root_control_review","root_control_review_evidence","expected_activation_parent_sha"]));
 for(const k of E.transport_request_freeze_fields)normalized[k]=template[k];
 C("request_only_authorized_freeze_changes",eq(normalized,template));
 C("request_is_frozen_and_reviewed",request.status==="FROZEN"&&request.root_control_review==="PASS"&&hex(request.expected_activation_parent_sha,40));
 const root=request.root_control_review_evidence;
 C("actual_flat_root_archive_review_exact",object(root)&&eq(root,E.transport_request_activated.root_control_review_evidence)&&["commit","path","bytes","sha256","git_blob"].every(k=>root[k]===E.transport_root_control_review_file[k])&&root.commit==="8b23e3b6c04a62c13b1bcfdc53004ea03a63d985"&&root.status==="PASS"&&root.checks_passed===327&&root.checks_failed===0&&root.final_commit==="4f86067e9ed3740931e7930a1ec043d3a5b0a8ee");
 C("complete_fixed_activation_request",eq(request,E.transport_request_activated)&&["bytes","sha256","git_blob"].every(k=>B.files[requestPath][k]===E.transport_request_activated_file[k]));
 C("fixed_original_and_acquisition_partition",eq(request.original,S.original)&&eq(request.storage_provenance,S.storage_provenance)&&eq(request.original_artifact_acquisitions,{prior:0,current:1,total:1})&&request.storage_schema==="p196-six-width-upper-chunk-only-storage-v1"&&request.artifact_download_attempts===1&&request.proof_native_commands===0);
 C("request_control_hashes",request.controller_sha256===B.files[paths[1]].sha256&&request.hook_sha256===B.files[paths[2]].sha256&&request.workflow_sha256===B.files[paths[3]].sha256);
 const names=["activation-commit.json","original-run.json","original-job.json","original-artifact.json"],A={};
 C("exact_four_api_metadata_inputs",object(I.transportApiFiles)&&eq(Object.keys(I.transportApiFiles).sort(),names.slice().sort()));
 for(const name of names)A[name]=pin(I.transportApiFiles[name],"api_"+name,"transport/"+name,"unchanged-github-api-response");
 const activation=A[names[0]],run=A[names[1]],job=A[names[2]],artifact=A[names[3]];
 C("original_activation_single_parent",activation.sha===R.archival_activation_head&&Array.isArray(activation.parents)&&activation.parents.length===1&&activation.parents[0].sha===request.expected_activation_parent_sha&&hex(activation.tree?.sha,40));
 C("original_run_identity",run.id===E.run&&run.run_attempt===1&&run.head_sha===E.head&&run.head_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&run.status==="completed"&&run.conclusion==="success"&&run.event==="push");
 C("original_job_identity",job.id===E.job&&job.run_id===E.run&&job.head_sha===E.head&&job.status==="completed"&&job.conclusion==="success");
 C("original_artifact_identity",artifact.id===E.artifact&&artifact.size_in_bytes===E.archiveBytes&&artifact.digest==="sha256:"+E.archiveSHA&&artifact.expired===false&&artifact.workflow_run?.id===E.run&&artifact.workflow_run?.head_sha===E.head);
 C("api_objects_equal_core_inputs",eq(job,I.apiJob)&&eq(artifact,I.apiArtifact));
 const nonmembers=["ORIGINAL_MEMBERS.json","CRITICAL_MEMBERS.json","archive_parts/CHUNKS.json","transport/CONTROL_BUNDLE.json",...names.map(n=>"transport/"+n),...Array.from({length:6},(_,i)=>"archive_parts/part-"+String(i).padStart(4,"0")+".bin")];
 C("bounded_exact_inventory_layout",eq(Object.keys(F.files).filter(p=>!p.startsWith("members/")).sort(),nonmembers.sort())&&Object.keys(F.files).length===I.map.member_count+14&&Object.keys(F.files).length+2<=272);
 return {schema:"p196-six-width-upper-transport-control-validation-v1",checks,checks_failed:checks.filter(c=>c.status!=="PASS").length};
}
