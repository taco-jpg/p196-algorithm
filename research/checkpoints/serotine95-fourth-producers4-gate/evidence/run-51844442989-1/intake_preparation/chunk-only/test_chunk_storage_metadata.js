"use strict";
function runChunkStorageMetadataFixtures(U,reviewStorage,storageContractFile){
 const clone=x=>JSON.parse(JSON.stringify(x)),results=[];
 const D=makeStreamingDigests(),git=b=>{const s=D.gitCreate(b.length);D.update(s,b);return D.finish(s);};
 const sha=s=>U.sha256(U.utf8encode(s)),pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:git(b)};};
 const S=JSON.parse(storageContractFile.content),carrier={commit:"1".repeat(40),prefix:"research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51844442989-1/original-byte-carrier"};
 const file=(path,value)=>{const content=JSON.stringify(value,null,2)+"\n",p=pin(content);return {commit:carrier.commit,path:carrier.prefix+"/"+path,content,...p,api_git_blob:p.git_blob};};
 const common={storage_schema:"p196-boundary-chunk-only-storage-v1",original:clone(S.original),original_zip_git_blob:null,original_zip_path:null,original_zip_git_blob_status:"ABSENT",computed_original_zip_git_blob:"f".repeat(40),computed_original_zip_git_blob_status:"COMPUTED_ONLY",original_artifact_acquisitions:{prior:1,current:1,total:2},recovery_provenance:clone(S.recovery_provenance)};
 const chunks=Array.from({length:27},(_,i)=>({index:i,offset:i*2097152,path:"archive_parts/part-"+String(i).padStart(4,"0")+".bin",bytes:i===26?155944:2097152,sha256:sha("SYNTHETIC CHUNK "+i),git_blob:pin("SYNTHETIC CHUNK "+i).git_blob}));
 const members=Object.fromEntries(["artifact-bindings.json","synthetic.txt"].map(path=>{const p=pin("SYNTHETIC MEMBER "+path);return [path,{...p,carrier_path:"members/"+path,crc32:"12345678",compressed_bytes:p.bytes,compression:0}];}));
 const uncompressed=Object.values(members).reduce((n,p)=>n+p.bytes,0);
 const I={carrier:clone(carrier),carrierZipGit:null,zip:{bytes:54681896,sha256:S.original.artifact_sha256,git_blob:common.computed_original_zip_git_blob,uncompressed_bytes:uncompressed},storageContractFile:clone(storageContractFile),
  chunks:{schema:"p196-exact-consecutive-zip-chunks-v2",...clone(common),bytes:54681896,sha256:S.original.artifact_sha256,chunk_bytes:2097152,chunk_count:27,chunks},
  map:{schema:"p196-complete-original-zip-member-map-v1",original:clone(S.original),member_count:2,manifest_pin_count:1,uncompressed_bytes:uncompressed,original_manifest_sha256:members["artifact-bindings.json"].sha256,members,mathematical_acceptance:null},
  fileManifest:{schema:"p196-carrier-file-inventory-v2",...clone(common),original_archive_bytes:54681896,original_archive_sha256:S.original.artifact_sha256,original_zip_chunk_count:27,excludes:["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"],mathematical_acceptance:null,files:{}},
  transportReceipt:{schema:"p196-original-byte-carrier-receipt-v2",...clone(common),original_archive_bytes:54681896,original_archive_sha256:S.original.artifact_sha256,original_zip_chunk_count:27,original_zip_verified:true,original_member_count:2,original_manifest_pin_count:1,all_original_member_crc_and_manifest_pins_verified:true,original_manifest_sha256:members["artifact-bindings.json"].sha256,status:"ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER",carrier_prefix:carrier.prefix,all_original_bytes_preserved:true,ref_update_status:"NOT_ATTEMPTED",carrier_commit_identity:"EMITTED_SEPARATELY_AFTER_COMMIT_AND_PUBLIC_READBACK",archival_activation_head:"2".repeat(40),artifact_download_attempts:1,mathematical_acceptance:null,proof_native_commands:0}
 };
 for(const p of chunks)I.fileManifest.files[p.path]={bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob,role:"unchanged-consecutive-original-zip-bytes"};
 for(const [path,p]of Object.entries(members))I.fileManifest.files["members/"+path]={bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob,role:"unchanged-original-zip-member"};
 function refresh(x,linkMaps=true){
  x.chunkMapFile=file("archive_parts/CHUNKS.json",x.chunks);x.originalMemberMapFile=file("ORIGINAL_MEMBERS.json",x.map);
  const p={path:"archive_parts/CHUNKS.json",bytes:x.chunkMapFile.bytes,sha256:x.chunkMapFile.sha256,git_blob:x.chunkMapFile.git_blob};
  if(linkMaps){x.fileManifest.original_zip_chunk_map=clone(p);x.transportReceipt.original_zip_chunk_map=clone(p);x.fileManifest.files[p.path]={bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob,role:"transport-chunk-map"};x.fileManifest.files["ORIGINAL_MEMBERS.json"]={bytes:x.originalMemberMapFile.bytes,sha256:x.originalMemberMapFile.sha256,git_blob:x.originalMemberMapFile.git_blob,role:"complete-original-member-map"};}
  x.fileManifestFile=file("FILE_MANIFEST.json",x.fileManifest);x.transportReceiptFile=file("TRANSPORT_RECEIPT.json",x.transportReceipt);return x;
 }
 function reject(id,mutate,expected,mode="refresh"){
  const x=clone(I);mutate(x);if(mode==="refresh")refresh(x);else if(mode==="unlinked")refresh(x,false);
  let r,error=null;try{r=reviewStorage(x,U);}catch(e){error=String(e);}
  results.push({id,expected:"REJECT",passed:!!r&&r.blockers.includes("chunk_storage:"+expected),expected_blocker:"chunk_storage:"+expected,actual_blockers:r?.blockers??[],error});
 }
 refresh(I);
 const valid=reviewStorage(I,U);
 results.push({id:"synthetic_valid_contract_metadata",expected:"ACCEPT_METADATA_ONLY",passed:valid.checks_failed===0,checks:valid.checks.length,blockers:valid.blockers});

 const cases=[
  ["whole_blob_argument_claim",x=>{x.carrierZipGit=x.zip.git_blob;},"computed_archive_identity_not_whole_blob"],
  ["whole_blob_chunks_claim",x=>{x.chunks.original_zip_git_blob=x.zip.git_blob;},"chunks_whole_blob_absent"],
  ["whole_path_chunks_claim",x=>{x.chunks.original_zip_path="original-artifact.zip";},"chunks_whole_blob_absent"],
  ["missing_absence_status",x=>{delete x.chunks.original_zip_git_blob_status;},"chunks_whole_blob_absent"],
  ["stored_status_instead_of_computed",x=>{x.chunks.computed_original_zip_git_blob_status="STORED";},"chunks_computed_identity"],
  ["wrong_computed_archive_git",x=>{x.chunks.computed_original_zip_git_blob="0".repeat(40);},"chunks_computed_identity"],
  ["legacy_chunk_schema",x=>{x.chunks.schema="p196-exact-consecutive-zip-chunks-v1";},"chunks_schema"],
  ["wrong_storage_schema",x=>{x.chunks.storage_schema="generic-zip";},"chunks_schema"],
  ["prior_acquisition_hidden",x=>{x.chunks.original_artifact_acquisitions={prior:0,current:1,total:1};},"chunks_exact_acquisition_provenance"],
  ["second_recovery_request",x=>{x.transportReceipt.artifact_download_attempts=2;x.transportReceipt.original_artifact_acquisitions={prior:1,current:2,total:3};},"receipt_one_current_request_two_total"],
  ["unknown_acquisition_total",x=>{x.fileManifest.original_artifact_acquisitions.total=null;},"inventory_exact_acquisition_provenance"],
  ["wrong_prior_failure_record",x=>{x.chunks.recovery_provenance.prior_transport.stage="other";},"chunks_exact_acquisition_provenance"],
  ["pretend_prior_blob",x=>{x.chunks.recovery_provenance.prior_transport.created_git_blob_count=1;},"chunks_exact_acquisition_provenance"],
  ["wrong_original_run",x=>{x.chunks.original.run_id++;},"chunks_fixed_original"],
  ["wrong_archive_size",x=>{x.zip.bytes--;},"computed_archive_identity_not_whole_blob"],
  ["wrong_archive_sha",x=>{x.zip.sha256="0".repeat(64);},"computed_archive_identity_not_whole_blob"],
  ["nonhex_computed_git",x=>{x.zip.git_blob="z".repeat(40);},"computed_archive_identity_not_whole_blob"],
  ["chunk_count_26",x=>{x.chunks.chunk_count=26;},"fixed_chunk_header"],
  ["chunk_size_unbounded",x=>{x.chunks.chunk_bytes=4194304;},"fixed_chunk_header"],
  ["first_chunk_offset_gap",x=>{x.chunks.chunks[0].offset=1;},"exact_chunk:0"],
  ["chunk_index_swap",x=>{x.chunks.chunks[7].index=8;},"exact_chunk:7"],
  ["chunk_path_traversal",x=>{x.chunks.chunks[7].path="../part.bin";},"exact_chunk:7"],
  ["wrong_final_chunk_size",x=>{x.chunks.chunks[26].bytes++;},"exact_chunk:26"],
  ["extra_chunk_field",x=>{x.chunks.chunks[0].extra=true;},"exact_chunk:0"],
  ["nonhex_chunk_digest",x=>{x.chunks.chunks[0].sha256="g".repeat(64);},"exact_chunk:0"],
  ["inventory_whole_zip",x=>{x.fileManifest.files["original-artifact.zip"]={bytes:54681896,sha256:x.zip.sha256,git_blob:x.zip.git_blob,role:"forbidden-whole"};},"no_whole_zip_inventory_entry"],
  ["disguised_whole_git_entry",x=>{x.fileManifest.files["other.bin"]={bytes:54681896,sha256:x.zip.sha256,git_blob:x.zip.git_blob,role:"forbidden-whole"};},"inventory_is_bounded_actual_files"],
  ["unsafe_carrier_path",x=>{x.fileManifest.files["../outside"]={...x.fileManifest.files[chunks[0].path]};},"inventory_is_bounded_actual_files"],
  ["extra_archive_part",x=>{x.fileManifest.files["archive_parts/part-0027.bin"]={...x.fileManifest.files[chunks[0].path]};},"only_exact_chunk_paths"],
  ["missing_chunk_inventory_pin",x=>{delete x.fileManifest.files[chunks[6].path];},"stored_chunk_pin:6"],
  ["wrong_chunk_inventory_pin",x=>{x.fileManifest.files[chunks[6].path].sha256="0".repeat(64);},"stored_chunk_pin:6"],
  ["wrong_chunk_inventory_role",x=>{x.fileManifest.files[chunks[6].path].role="reconstructed";},"stored_chunk_pin:6"],
  ["manifest_self_pin",x=>{x.fileManifest.files["FILE_MANIFEST.json"]={...x.fileManifest.files[chunks[0].path]};},"inventory_exact_exclusions"],
  ["wrong_manifest_exclusions",x=>{x.fileManifest.excludes=[];},"inventory_exact_exclusions"],
  ["extra_original_member",x=>{x.fileManifest.files["members/invented"]={...x.fileManifest.files["members/synthetic.txt"]};},"exact_member_inventory_set"],
  ["wrong_original_member_pin",x=>{x.fileManifest.files["members/synthetic.txt"].sha256="0".repeat(64);},"stored_original_member:synthetic.txt"],
  ["wrong_member_carrier_path",x=>{x.map.members["synthetic.txt"].carrier_path="members/other";},"stored_original_member:synthetic.txt"],
  ["wrong_member_count",x=>{x.map.member_count=3;},"member_map_identity"],
  ["wrong_expanded_size",x=>{x.map.uncompressed_bytes++;},"member_map_identity"],
  ["legacy_receipt_schema",x=>{x.transportReceipt.schema="p196-original-byte-carrier-receipt-v1";},"receipt_schema"],
  ["receipt_not_complete",x=>{x.transportReceipt.all_original_bytes_preserved=false;},"receipt_storage_success_without_ref_claim"],
  ["receipt_ref_success_fabricated",x=>{x.transportReceipt.ref_update_status="SUCCESS";},"receipt_storage_success_without_ref_claim"],
  ["receipt_carrier_claim_fabricated",x=>{x.transportReceipt.carrier_commit_identity=x.carrier.commit;},"receipt_storage_success_without_ref_claim"],
  ["receipt_unverified_zip",x=>{x.transportReceipt.original_zip_verified=false;},"receipt_archive_identity"],
  ["receipt_native_credit",x=>{x.transportReceipt.proof_native_commands=1;},"no_new_mathematical_or_native_credit"],
  ["receipt_mathematical_credit",x=>{x.transportReceipt.mathematical_acceptance="PASS";},"no_new_mathematical_or_native_credit"],
  ["inventory_mathematical_credit",x=>{x.fileManifest.mathematical_acceptance="PASS";},"no_new_mathematical_or_native_credit"],
  ["receipt_member_digest_mismatch",x=>{x.transportReceipt.original_manifest_sha256="0".repeat(64);},"receipt_member_verification"]
 ];
 for(const args of cases)reject(...args);
 for(const [id,mutate,expected]of [
  ["map_pin_uses_archive_bytes",x=>{x.fileManifest.original_zip_chunk_map.bytes=54681896;},"chunk_map_pin_is_file_identity"],
  ["map_pin_uses_archive_sha",x=>{x.transportReceipt.original_zip_chunk_map.sha256=x.zip.sha256;},"chunk_map_pin_is_file_identity"],
  ["map_pin_uses_archive_git",x=>{x.fileManifest.original_zip_chunk_map.git_blob=x.zip.git_blob;},"chunk_map_pin_is_file_identity"],
  ["map_pin_wrong_path",x=>{x.fileManifest.original_zip_chunk_map.path="original-artifact.zip";},"chunk_map_pin_is_file_identity"],
  ["map_inventory_pin_wrong",x=>{x.fileManifest.files["archive_parts/CHUNKS.json"].bytes++;},"stored_chunk_map_pin"],
  ["member_map_inventory_pin_wrong",x=>{x.fileManifest.files["ORIGINAL_MEMBERS.json"].bytes++;},"stored_member_map_pin"]
 ])reject(id,mutate,expected,"unlinked");
 for(const [id,mutate,expected]of [
  ["raw_map_bytes_changed",x=>{x.chunkMapFile.content+=" ";},"chunk_map_full_bytes"],
  ["api_git_mismatch",x=>{x.chunkMapFile.api_git_blob="0".repeat(40);},"chunk_map_full_bytes"],
  ["map_wrong_immutable_commit",x=>{x.chunkMapFile.commit="0".repeat(40);},"chunk_map_immutable_locator"],
  ["map_wrong_immutable_path",x=>{x.chunkMapFile.path=carrier.prefix+"/original-artifact.zip";},"chunk_map_immutable_locator"],
  ["parsed_map_not_original_text",x=>{x.chunks.bytes--;},"parsed_inputs_are_original_file_bytes"],
  ["wrong_contract_commit",x=>{x.storageContractFile.commit="0".repeat(40);},"producer_contract_immutable_locator"],
  ["wrong_carrier_prefix",x=>{x.carrier.prefix+="-wrong";},"actual_carrier_locator"]
 ])reject(id,mutate,expected,"raw");
 const bad=results.filter(x=>!x.passed);
 return {schema:"p196-boundary3-chunk-storage-synthetic-fixtures-v1",status:bad.length?"FAILED":"PASS",scope:"Synthetic storage metadata only; no original archive, source, receipt or native validator input.",checks:results.length,passed:results.length-bad.length,failed:bad.length,results,storage_helper_invocations:results.length,original_core_validator_invocations:0,original_artifact_requests:0,original_job_log_requests:0,new_native_calls:0,old_validator_reexecutions:0};
}
