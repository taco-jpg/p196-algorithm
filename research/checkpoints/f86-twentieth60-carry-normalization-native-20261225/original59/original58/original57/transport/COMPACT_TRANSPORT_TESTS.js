function runCompactTransportTests(F,C,H){
 const rows=[];const test=(name,ok,details={})=>{if(!ok)throw Error(name);rows.push({name,passed:true,...details});};
 const hex=s=>new Uint8Array(s.match(/../g).map(x=>parseInt(x,16)));
 const fail=(name,fn)=>{let error=null;try{fn();}catch(e){error=String(e);}test(name,error!==null,{rejection:error});};
 const fp=a=>C.compactBytesFingerprint(a,H),clone=o=>JSON.parse(JSON.stringify(o)),same=(a,b)=>H.canon(a)===H.canon(b);
 const fixedEmpty=hex("1f8b0800000000000003"+"0300"+"0000000000000000"),fixedA=hex("1f8b0800000000000003"+"730400"+"8b9ed9d301000000");
 for(const [name,gz,n,s]of[["fixed_empty",fixedEmpty,0,""],["fixed_A",fixedA,1,"A"]]){const d=C.gunzipCompactBounded(gz,n);test(name,C.compactUTF8(d.bytes)===s,{binding:fp(d.bytes),blocks:d.blocks});}
 const enc=JSON.parse(F["ORIGINAL51_FIXTURE_ENCODING.json"]),packed=C.compactBase64Decode(F["ORIGINAL51_MANIFEST.gzip.base64"].trimEnd(),4*1024*1024);
 test("real_compressed_fixture_binding",same(fp(packed),{bytes:enc.compressed.bytes,sha256:enc.compressed.sha256,git_blob_sha1:enc.compressed.git_blob_sha1}));
 const decoded=C.gunzipCompactBounded(packed,enc.decoded.bytes),decodedFP=fp(decoded.bytes),manifest=JSON.parse(C.compactUTF8(decoded.bytes));
 test("real_dynamic_fixture_complete_hash",same(decodedFP,{bytes:enc.decoded.bytes,sha256:enc.decoded.sha256,git_blob_sha1:enc.decoded.git_blob_sha1}),{binding:decodedFP,blocks:decoded.blocks,backreferences:decoded.backreferences,max_distance:decoded.max_distance,max_length:decoded.max_length});
 test("real_fixture3514_members",manifest.members.length===3514);
 const all=new Map(manifest.members.map(r=>[r.path,r])),selected=JSON.parse(F["ORIGINAL51_SELECTED_CUSTODY.json"]).selected;
 for(const r of selected)test("selected_original_identity:"+r.path,same(all.get(r.path),r));
 const little=n=>[n&255,(n>>>8)&255,(n>>>16)&255,(n>>>24)&255];
 function storedGzip(bytes){
  const parts=[31,139,8,0,0,0,0,0,0,3];let pos=0;
  do{const n=Math.min(65535,bytes.length-pos),last=pos+n===bytes.length,inv=n^65535;parts.push(last?1:0,n&255,n>>>8,inv&255,inv>>>8);for(let j=0;j<n;j++)parts.push(bytes[pos+j]);pos+=n;}while(pos<bytes.length);
  parts.push(...little(C.compactCRC32(bytes)),...little(bytes.length));return new Uint8Array(parts);
 }
 const binary=Uint8Array.from({length:65792},(_,i)=>i&255),stored=storedGzip(binary),sd=C.gunzipCompactBounded(stored,binary.length);
 test("stored_multiblock_all_binary_octets",sd.bytes.length===binary.length&&sd.bytes.every((v,i)=>v===binary[i]),{blocks:sd.blocks,binding:fp(sd.bytes)});
 const round=C.compactBase64Encode(binary);test("binary_base64_roundtrip",C.compactBase64Decode(round,binary.length).every((v,i)=>v===binary[i]));
 test("UTF8_full_scalar_roundtrip",C.compactUTF8(new Uint8Array(H.utf8("Lean ∀ n : Nat, n = n; 𝔽; 🙂")))==="Lean ∀ n : Nat, n = n; 𝔽; 🙂");
 fail("reject_extra_trailing_gzip_byte",()=>C.gunzipCompactBounded(new Uint8Array([...fixedEmpty,0]),0));
 fail("reject_wrong_ISIZE_expectation",()=>C.gunzipCompactBounded(fixedA,2));
 const badCRC=fixedA.slice();badCRC[badCRC.length-8]^=1;fail("reject_corrupt_gzip_CRC",()=>C.gunzipCompactBounded(badCRC,1));
 const badFlags=fixedA.slice();badFlags[3]=32;fail("reject_reserved_gzip_flag",()=>C.gunzipCompactBounded(badFlags,1));
 const badStored=stored.slice();badStored[13]^=1;fail("reject_stored_length_complement",()=>C.gunzipCompactBounded(badStored,binary.length));
 fail("reject_truncated_gzip",()=>C.gunzipCompactBounded(fixedA.slice(0,-1),1));
 fail("reject_gzip_raw_bound",()=>C.gunzipCompactBounded(packed,enc.decoded.bytes,100));
 fail("reject_gzip_compressed_bound",()=>C.gunzipCompactBounded(packed,enc.decoded.bytes,16*1024*1024,100));
 fail("reject_noncanonical_base64_padding",()=>C.compactBase64Decode("Zh==",1));
 fail("reject_invalid_UTF8_scalar",()=>C.compactUTF8(hex("eda080")));
 const paths=Array.from({length:9},(_,i)=>"fixture/member_"+i+".dat");
 const rawBodies=[decoded.bytes,new Uint8Array([65]),binary,...Array.from({length:6},()=>new Uint8Array())];
 const carriers=[packed,fixedA,stored,...Array.from({length:6},()=>fixedEmpty)];
 const expected={paths,bindings:Object.fromEntries(paths.map((p,i)=>[p,fp(rawBodies[i])]))};
 function wire(carrierInput=carriers){
  const records=[],descriptions=[];let rawTotal=0,compressedTotal=0;
  for(let n=0;n<paths.length;n++){
   const raw=rawBodies[n],gz=carrierInput[n],descriptor={path:paths[n],bytes:raw.length,sha256:H.sha256bytes(raw),encoding:"gzip+base64",compressed_bytes:gz.length,compressed_sha256:H.sha256bytes(gz),chunks:Math.ceil(gz.length/24576),crc32:C.compactCRC32(raw).toString(16).padStart(8,"0"),original_zip_mode:420,original_zip_mode_raw:33188,original_permission_mode:420};
   rawTotal+=raw.length;compressedTotal+=gz.length;descriptions.push(descriptor);records.push({kind:"file",...descriptor});
   for(let i=0;i<descriptor.chunks;i++){const part=gz.slice(i*24576,(i+1)*24576);records.push({kind:"chunk",path:paths[n],index:i,offset:i*24576,bytes:part.length,sha256:H.sha256bytes(part),base64:C.compactBase64Encode(part)});}
  }
  records.push({kind:"complete",scope:"POST_PRESERVATION_BYTE_PROJECTION",projection_schema:"p196-evidence-gzip-base64-v1",raw_bytes:rawTotal,compressed_bytes:compressedTotal,files:descriptions,expected_paths:paths.slice().sort(),missing_files:[],transport_complete:true,all_expected_members_present:true,original_inner_archive:{bytes:30,sha256:H.fingerprint("SYNTHETIC_TRANSPORT_TEST_ONLY").sha256},recorded_job_status:"success",native_acceptance_claimed:false,projected_partial_objects_are_not_accepted:true,native_proof_processes:0,extractor_network_requests:0,hosted_same_artifact_downloads:0,original_provider_acquisition_requests:0});
  return records;
 }
 const encode=records=>"fixture echo: print('P196_EVIDENCE_JSON '+json.dumps(...))\n"+records.map(r=>"fixture P196_EVIDENCE_JSON "+JSON.stringify(r)).join("\n")+"\n";
 const complete=wire(),actual=C.decodeCompactProjection(encode(complete),H,expected);
 test("complete_nine_member_mixed_codec_protocol",actual.receipt.file_count===9&&actual.receipt.missing_files.length===0&&actual.receipt.native_acceptance===false,{raw_bytes:actual.receipt.raw_bytes,compressed_bytes:actual.receipt.compressed_bytes,chunks:actual.receipt.chunk_count});
 for(let i=0;i<paths.length;i++){const r=actual.files.find(x=>x.path===paths[i]);test("protocol_binary_exact:"+paths[i],C.compactBase64Decode(r.base64,r.bytes).every((v,j)=>v===rawBodies[i][j])&&r.bytes===rawBodies[i].length);}
 const mutate=(name,fn)=>{const r=clone(complete);fn(r);fail(name,()=>C.decodeCompactProjection(encode(r),H,expected));};
 mutate("reject_missing_chunk",r=>r.splice(r.findIndex(x=>x.kind==="chunk"),1));
 mutate("reject_duplicate_chunk",r=>r.push(clone(r.find(x=>x.kind==="chunk"))));
 mutate("reject_chunk_offset",r=>r.find(x=>x.kind==="chunk").offset=1);
 mutate("reject_chunk_hash",r=>r.find(x=>x.kind==="chunk").sha256="0".repeat(64));
 mutate("reject_raw_hash",r=>r.find(x=>x.kind==="file").sha256="0".repeat(64));
 mutate("reject_compressed_hash",r=>r.find(x=>x.kind==="file").compressed_sha256="0".repeat(64));
 mutate("reject_symlink_mode",r=>r.find(x=>x.kind==="file").original_zip_mode_raw=41471);
 mutate("reject_permission_mismatch",r=>r.find(x=>x.kind==="file").original_permission_mode=493);
 mutate("reject_total_mismatch",r=>r.at(-1).compressed_bytes++);
 mutate("reject_projection_action_counter",r=>r.at(-1).native_proof_processes=1);
 mutate("reject_native_acceptance_claim",r=>r.at(-1).native_acceptance_claimed=true);
 mutate("reject_extra_record",r=>r.push({kind:"unexpected"}));
 mutate("reject_duplicate_completion",r=>r.push(clone(r.at(-1))));
 mutate("reject_projection_error_record",r=>r.push({kind:"projection_error"}));
 mutate("reject_incomplete_transport",r=>r.at(-1).transport_complete=false);
 mutate("reject_expected_path_mismatch",r=>r.at(-1).expected_paths[0]="outside/file");
 const alteredCarriers=carriers.map(x=>x.slice());alteredCarriers[1][alteredCarriers[1].length-8]^=1;
 fail("reject_bad_gzip_after_consistent_carrier_hashes",()=>C.decodeCompactProjection(encode(wire(alteredCarriers)),H,expected));
 const partial=clone(complete),missingPath=paths.at(-1);
 for(let i=partial.length-1;i>=0;i--)if(partial[i].path===missingPath)partial.splice(i,1);
 const pe=partial.at(-1);pe.files=pe.files.filter(x=>x.path!==missingPath);pe.missing_files=[{path:missingPath,reason:"absent_from_preserved_original"}];pe.all_expected_members_present=false;pe.compressed_bytes-=fixedEmpty.length;
 fail("reject_successful_job_missing_member",()=>C.decodeCompactProjection(encode(partial),H,expected));
 pe.recorded_job_status="failure";
 const pr=C.decodeCompactProjection(encode(partial),H,expected);
 test("explicit_failed_member_absence_preserved",pr.receipt.file_count===8&&pr.receipt.missing_files.length===1&&pr.receipt.native_acceptance===false);
 mutate("reject_raw_size_over_bound",r=>r.find(x=>x.kind==="file").bytes=16*1024*1024+1);
 mutate("reject_compressed_size_over_bound",r=>r.find(x=>x.kind==="file").compressed_bytes=4*1024*1024+1);
 const wrong=clone(expected);wrong.bindings[paths[0]].sha256="0".repeat(64);
 fail("reject_fixed_expected_source_digest",()=>C.decodeCompactProjection(encode(complete),H,wrong));
 const originalObject=C.compactBase64Decode(F["ORIGINAL51_NEW_OBJECT.base64"].trimEnd(),8*1024*1024);
 const originalObjectBinding=JSON.parse(F["ORIGINAL51_NEW_OBJECT_BINDING.json"]);
 test("actual_original51_binary_object_full_hash",same(fp(originalObject),{bytes:5224416,sha256:"83dfa07fe488360e8650b2aa3befd849e3a2c64a3d4a60266b6b185967b519ce",git_blob_sha1:"ee49122acb856d15f223bca56051151ad4dbd97e"}),{binding:fp(originalObject)});
 test("actual_original51_binary_object_exact_base64",C.compactBase64Encode(originalObject)===F["ORIGINAL51_NEW_OBJECT.base64"].trimEnd()&&originalObjectBinding.bytes===originalObject.length);
 const spec=JSON.parse(F["TRANSPORT_DELTA.json"]),before=F["WORKFLOW_BEFORE.yml"],after=F["WORKFLOW_AFTER.yml"];
 test("workflow_before_after_bindings",same(H.fingerprint(before),spec.workflow_before)&&same(H.fingerprint(after),spec.workflow_after));
 test("single_exact_projection_group",spec.groups.length===1&&before.split(spec.groups[0].before).length===2&&before.replace(spec.groups[0].before,spec.groups[0].after)===after);
 test("complete_workflow_inverse",after.split(spec.groups[0].after).length===2&&after.replace(spec.groups[0].after,spec.groups[0].before)===before);
 const marker="# Read-only byte projection",bp=before.indexOf(marker),ap=after.indexOf(marker),bt=before.indexOf("          except Exception as exc:",bp),at=after.indexOf("          except Exception as exc:",ap);
 test("sealed_archive_and_native_prefix_unchanged",bp===ap&&before.slice(0,bp)===after.slice(0,ap));
 test("projection_fallback_and_upload_unchanged",before.slice(bt)===after.slice(at));
 test("explicit_codec_and_both_bounds",after.includes("gzip.compress(raw,compresslevel=9,mtime=0)")&&after.includes("gzip.decompress(packed)!=raw")&&after.includes("total>16*1024*1024")&&after.includes("compressed_total>4*1024*1024")&&after.includes("'encoding':'gzip+base64'")&&after.includes("'projection_schema':'p196-evidence-gzip-base64-v1'"));
 test("original_modes_retained",after.includes("'original_zip_mode':stat.S_IMODE(info.external_attr>>16)")&&after.includes("'original_zip_mode_raw':info.external_attr>>16")&&after.includes("'original_permission_mode':stat.S_IMODE(info.external_attr>>16)"));
 const ep=JSON.parse(F["EXPECTED_PROJECTION.json"]);
 test("production_expectation_nine_paths",ep.paths.length===9&&new Set(ep.paths).size===9&&Object.keys(ep.bindings).length===2&&ep.paths.every(p=>before.includes("'"+p+"'")));
 test("complete_source_audit_bindings",Object.values(ep.bindings).some(x=>x.bytes===68755&&x.sha256==="d0b51b8d23792633c11ec4b13db817077148dd80226820063362449193b46432")&&Object.values(ep.bindings).some(x=>x.bytes===10750&&x.sha256==="b283b183f3dbb8ebf2b92767abefdc319a088e43aea74ab8561a6915eeacb404"));
 return {schema:1,status:"PASS_COMPACT_TRANSPORT_DATA_ONLY",checks:rows.length,failed:0,records:rows,codec:H.fingerprint(F["COMPACT_PROJECTION_CODEC.js"]),test_source:H.fingerprint(F["COMPACT_TRANSPORT_TESTS.js"]),test_protocol_qualification:"Synthetic fixture member names only; no new native result or acceptance. Historical original51 manifest/object reused from completed Root custody.",execution:{Cloud_JavaScript:true,Python_exporter:false,Lean:false,controller:false,native:false,original_provider_requests:0},current_native_acceptance:false};
}
