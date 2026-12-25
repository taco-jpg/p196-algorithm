"use strict";
function reviewBoundary3ChunkStorage(I,U){
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],C=(id,p)=>checks.push({id:"chunk_storage:"+id,status:p===true?"PASS":"FAIL"});
 const hex=(x,n)=>typeof x==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(x);
 const object=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 const safe=p=>typeof p==="string"&&p.length>0&&U.utf8encode(p).length<=512&&!p.startsWith("/")&&!/^[A-Za-z]:/.test(p)&&!/[\\\x00-\x1f\x7f]/.test(p)&&!p.split("/").some(s=>s===""||s==="."||s===".."||s.toLowerCase()===".git");
 const D=makeStreamingDigests(),git=b=>{const s=D.gitCreate(b.length);D.update(s,b);return D.finish(s);};
 const CP="research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51844442989-1/original-byte-carrier";
 const SP="research/checkpoints/serotine95-fourth-producers4-gate/transport-boundary-forward17-finite1-success/chunk-recovery/STORAGE_CONTRACT.json";
 const SHA="3dbf76a7b9157f057285e9c486e01f1d5e3929faff9472699343da69306394fa";
 const record=(f,id,commit,path)=>{
  if(!object(f)||typeof f.content!=="string")throw Error("Missing complete storage metadata "+id);
  const b=U.utf8encode(f.content);if(b.length>16777216)throw Error("Storage metadata exceeds original API bound "+id);
  C(id+"_full_bytes",f.bytes===b.length&&f.sha256===U.sha256(b)&&f.git_blob===git(b)&&f.api_git_blob===f.git_blob);
  C(id+"_immutable_locator",f.commit===commit&&f.path===path);
  const v=JSON.parse(f.content);C(id+"_json_object",object(v));return v;
 };
 C("actual_carrier_locator",object(I.carrier)&&hex(I.carrier.commit,40)&&I.carrier.prefix===CP);
 const S=record(I.storageContractFile,"producer_contract","d65dfbb5003e91133216f4b90c57959a895b1ecd",SP);
 C("fixed_contract_pin",I.storageContractFile.bytes===7132&&I.storageContractFile.sha256==="036dbbce8814084aaa4b7c07f76567916c3f5dc98e94249095c641a25944479d"&&I.storageContractFile.git_blob==="ba0bcfe1d96be51ce62ed3e07b3e0c773a4824ed");
 C("fixed_contract_schema_and_caps",S.schema==="p196-boundary-chunk-only-storage-contract-v1"&&S.caps.archive_bytes===67108864&&S.caps.member_bytes===67108864&&S.caps.total_expanded_bytes===268435456&&S.caps.zip_members===255&&S.caps.carrier_files===296&&S.caps.api_response_bytes===16777216&&S.caps.chunk_bytes===2097152&&S.caps.copier_wall_seconds===1200);
 const K=record(I.chunkMapFile,"chunk_map",I.carrier.commit,CP+"/archive_parts/CHUNKS.json");
 const F=record(I.fileManifestFile,"file_manifest",I.carrier.commit,CP+"/FILE_MANIFEST.json");
 const R=record(I.transportReceiptFile,"transport_receipt",I.carrier.commit,CP+"/TRANSPORT_RECEIPT.json");
 const M=record(I.originalMemberMapFile,"original_member_map",I.carrier.commit,CP+"/ORIGINAL_MEMBERS.json");
 C("parsed_inputs_are_original_file_bytes",eq(K,I.chunks)&&eq(F,I.fileManifest)&&eq(R,I.transportReceipt)&&eq(M,I.map));
 C("computed_archive_identity_not_whole_blob",I.carrierZipGit===null&&I.zip.bytes===54681896&&I.zip.sha256===SHA&&hex(I.zip.git_blob,40));
 const acquisitions={prior:1,current:1,total:2};
 for(const [name,v,schema] of [["chunks",K,"p196-exact-consecutive-zip-chunks-v2"],["inventory",F,"p196-carrier-file-inventory-v2"],["receipt",R,"p196-original-byte-carrier-receipt-v2"]]){
  C(name+"_schema",v.schema===schema&&v.storage_schema==="p196-boundary-chunk-only-storage-v1");
  C(name+"_whole_blob_absent",v.original_zip_git_blob===null&&v.original_zip_path===null&&v.original_zip_git_blob_status==="ABSENT");
  C(name+"_computed_identity",v.computed_original_zip_git_blob===I.zip.git_blob&&v.computed_original_zip_git_blob_status==="COMPUTED_ONLY");
  C(name+"_fixed_original",eq(v.original,S.original));
  C(name+"_exact_acquisition_provenance",eq(v.original_artifact_acquisitions,acquisitions)&&eq(v.recovery_provenance,S.recovery_provenance));
 }
 C("fixed_chunk_header",K.bytes===54681896&&K.sha256===SHA&&K.chunk_bytes===2097152&&K.chunk_count===27&&Array.isArray(K.chunks)&&K.chunks.length===27);
 const chunkKeys=["index","offset","path","bytes","sha256","git_blob"].sort();
 const chunkPaths=[];
 for(let i=0;i<27;i++){
  const p=K.chunks[i],path="archive_parts/part-"+String(i).padStart(4,"0")+".bin";chunkPaths.push(path);
  C("exact_chunk:"+i,object(p)&&eq(Object.keys(p).sort(),chunkKeys)&&p.index===i&&p.offset===i*2097152&&p.path===path&&p.bytes===(i===26?155944:2097152)&&hex(p.sha256,64)&&hex(p.git_blob,40));
 }
 const mapPin={path:"archive_parts/CHUNKS.json",bytes:I.chunkMapFile.bytes,sha256:I.chunkMapFile.sha256,git_blob:I.chunkMapFile.git_blob};
 C("chunk_map_pin_is_file_identity",mapPin.bytes>0&&mapPin.bytes<2097152&&mapPin.bytes!==54681896&&mapPin.sha256!==SHA&&mapPin.git_blob!==I.zip.git_blob&&eq(F.original_zip_chunk_map,mapPin)&&eq(R.original_zip_chunk_map,mapPin));
 C("inventory_archive_identity",F.original_archive_bytes===54681896&&F.original_archive_sha256===SHA&&F.original_zip_chunk_count===27);
 C("receipt_archive_identity",R.original_archive_bytes===54681896&&R.original_archive_sha256===SHA&&R.original_zip_chunk_count===27&&R.original_zip_verified===true);
 C("inventory_is_bounded_actual_files",object(F.files)&&Object.keys(F.files).length>27&&Object.keys(F.files).length+2<=296&&Object.keys(F.files).every(safe)&&Object.values(F.files).every(p=>object(p)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&p.bytes<=67108864&&hex(p.sha256,64)&&hex(p.git_blob,40)&&p.git_blob!==I.zip.git_blob));
 C("no_whole_zip_inventory_entry",!Object.prototype.hasOwnProperty.call(F.files,"original-artifact.zip")&&!Object.prototype.hasOwnProperty.call(F.files,"original.zip")&&!Object.keys(F.files).some(p=>p.split("/").pop()==="original-artifact.zip"));
 C("inventory_exact_exclusions",eq(F.excludes,["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"])&&!Object.prototype.hasOwnProperty.call(F.files,"FILE_MANIFEST.json")&&!Object.prototype.hasOwnProperty.call(F.files,"TRANSPORT_RECEIPT.json"));
 C("only_exact_chunk_paths",eq(Object.keys(F.files).filter(p=>p.startsWith("archive_parts/")).sort(),[...chunkPaths,"archive_parts/CHUNKS.json"].sort()));
 for(const p of K.chunks){const f=F.files[p.path];C("stored_chunk_pin:"+p.index,object(f)&&["bytes","sha256","git_blob"].every(k=>f[k]===p[k])&&f.role==="unchanged-consecutive-original-zip-bytes");}
 C("stored_chunk_map_pin",object(F.files[mapPin.path])&&["bytes","sha256","git_blob"].every(k=>F.files[mapPin.path][k]===mapPin[k])&&F.files[mapPin.path].role==="transport-chunk-map");
 C("member_map_identity",M.schema==="p196-complete-original-zip-member-map-v1"&&eq(M.original,S.original)&&M.mathematical_acceptance===null&&M.member_count===Object.keys(M.members).length&&M.member_count>0&&M.member_count<=255&&M.manifest_pin_count===M.member_count-1&&M.uncompressed_bytes===I.zip.uncompressed_bytes&&M.uncompressed_bytes<=268435456);
 C("stored_member_map_pin",object(F.files["ORIGINAL_MEMBERS.json"])&&["bytes","sha256","git_blob"].every(k=>F.files["ORIGINAL_MEMBERS.json"][k]===I.originalMemberMapFile[k])&&F.files["ORIGINAL_MEMBERS.json"].role==="complete-original-member-map");
 C("exact_member_inventory_set",eq(Object.keys(F.files).filter(p=>p.startsWith("members/")).sort(),Object.keys(M.members).map(p=>"members/"+p).sort()));
 for(const [path,m] of Object.entries(M.members)){const f=F.files["members/"+path];C("stored_original_member:"+path,safe(path)&&m.carrier_path==="members/"+path&&object(f)&&["bytes","sha256","git_blob"].every(k=>f[k]===m[k])&&f.role==="unchanged-original-zip-member");}
 C("receipt_member_verification",R.original_member_count===M.member_count&&R.original_manifest_pin_count===M.manifest_pin_count&&R.all_original_member_crc_and_manifest_pins_verified===true&&R.original_manifest_sha256===M.original_manifest_sha256);
 C("receipt_storage_success_without_ref_claim",R.status==="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"&&R.carrier_prefix===CP&&R.all_original_bytes_preserved===true&&R.ref_update_status==="NOT_ATTEMPTED"&&R.carrier_commit_identity==="EMITTED_SEPARATELY_AFTER_COMMIT_AND_PUBLIC_READBACK"&&hex(R.archival_activation_head,40));
 C("receipt_one_current_request_two_total",R.artifact_download_attempts===1&&eq(R.original_artifact_acquisitions,acquisitions));
 C("no_new_mathematical_or_native_credit",F.mathematical_acceptance===null&&R.mathematical_acceptance===null&&R.proof_native_commands===0);
 const failed=checks.filter(x=>x.status!=="PASS");
 return {schema:"p196-boundary3-chunk-storage-validation-v1",status:failed.length?"FAILED":"CHUNK_ONLY_STORAGE_METADATA_VERIFIED",checks,checks_failed:failed.length,checks_passed:checks.length-failed.length,blockers:failed.map(x=>x.id),archive:{storage_schema:"p196-boundary-chunk-only-storage-v1",format:"zip",commit:I.carrier.commit,path:null,git_blob:null,whole_blob_status:"ABSENT",bytes:54681896,sha256:SHA,computed_git_blob:I.zip.git_blob,chunks_manifest:{commit:I.carrier.commit,path:I.chunkMapFile.path,bytes:mapPin.bytes,sha256:mapPin.sha256,git_blob:mapPin.git_blob,relative_path:mapPin.path},original_artifact_acquisitions:acquisitions},original_artifact_requests:0,new_native_calls:0,old_validator_reexecutions:0};
}
