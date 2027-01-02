function checkLiteralCorePhysicalInputs(input,H,hashBytes) {
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),checks=[],failures=[];
 function ck(label,ok){checks.push({label,pass:ok===true});if(ok!==true)failures.push(label);}
 const {providers:P,pins,core_evidence_pins:ep,original,records}=input,p=P.compiled_proof_providers[0],r=original.original_receipt,a=original.Root_adoption,c=r.compile_carrier;
 try {
 ck("exact completed pin mapping",eq(P.accepted_core_physical_pins,pins)&&eq(Object.keys(pins).sort(),["physical_readback","reconstruction","transport"]));
 ck("Core physical qualification pins",eq(p.qualification.physical_readback,pins.physical_readback)&&eq(p.qualification.transport_receipt,pins.transport)&&eq(p.qualification.root_reconstruction,pins.reconstruction));
 const d={};for(const k of Object.keys(pins)){ck("full physical text "+k,eq(H(records[k].text),pins[k]));d[k]=JSON.parse(records[k].text);}
 const t=d.transport,z=d.reconstruction,ph=d.physical_readback,meta=t.artifact_metadata;
 ck("transport schema and completion",t.schema==="P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"&&t.status==="EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION");
 ck("transport exact original object tuple",t.repository==="taco-jpg/p196-algorithm"&&eq(t.source,p.source)&&eq(t.object,p.object)&&eq(t.Root_adoption,ep.Root_adoption)&&eq(t.original_full_PASS_receipt,ep.original_receipt));
 ck("accepted run is not old zero-entry run",Number.isInteger(t.original_run)&&String(t.original_run)===a.run_id&&t.original_head===a.head);
 ck("actual independent transport run",t.current_run==="53243349998"&&t.current_attempt===1&&t.current_head==="0b2b0d0b5567f5c74d624e83d36b4e5808a66369"&&t.controller.git_blob==="7696fcac6ed72e0297536d555bb918362fb71c10"&&t.manifest.git_blob==="26ca179333e3da8c9f4bd5ad5f3c5b1a56312ead");
 for(const k of ["artifact_id","artifact_name","outer_archive","package","package_member"])ck("original compile carrier "+k,eq(t[k],c[k]));
 ck("unique exact object member",t.extracted_member==="object/"+p.module.replaceAll(".","/")+".olean");
 ck("actual artifact id/name/expiry",meta.id===t.artifact_id&&meta.name===t.artifact_name&&meta.expired===false);
 ck("actual original ZIP identity",meta.size_in_bytes===t.outer_archive.bytes&&meta.digest==="sha256:"+t.outer_archive.sha256);
 ck("actual original artifact run/head",meta.workflow_run.id===t.original_run&&meta.workflow_run.head_sha===t.original_head);
 for(const k of ["compiler_invocations","checker_invocations","provider_rebuilds","source_entries","original_job_log_endpoint_reads","repository_mutations","request_retries","archive_extractions_to_filesystem","non_object_tar_file_contents_read"])ck("zero transport "+k,Number.isInteger(t[k])&&t[k]===0);
 ck("four read-only requests exact",eq(t.requests.map(q=>q.method),["GET","GET","GET","GET"])&&eq(t.requests.map(q=>q.status),[200,200,302,200]));
 ck("signed redirect strips authorization",t.signed_redirect_authorization_forwarded===false&&eq(t.requests.map(q=>q.authorization_attached),[true,true,true,false]));
 ck("transport hard limits literal",eq(t.limits,{address_space_bytes:536870912,chunk_bytes:16384,cpu_seconds:60,http_requests:4,http_seconds:20,maximum_chunks:64,members:16,metadata_bytes:1048576,signed_redirects:1,tar_bytes:4194304,wall_seconds:180}));
 ck("transport actual finite measures",t.elapsed_seconds>=0&&t.elapsed_seconds<=180&&t.tar_bytes<=4194304&&t.tar_members.length<=16&&t.chunk_bytes===16384&&t.chunk_count===41);
 ck("Root reconstruction exact mode/run/job/head",z.schema==="P196_EXACT_RAW_OBJECT_ROOT_RECONSTRUCTION_V1"&&z.mode==="RAW_GIT"&&z.run===53243349998&&z.job===164883533066&&z.head===t.current_head);
 ck("Root reconstruction exact object and pins",eq(z.object,p.object)&&eq(z.receipt,pins.transport)&&eq(z.manifest,t.manifest)&&eq(z.original_receipt,ep.original_receipt)&&eq(z.root_adoption,ep.Root_adoption));
 ck("historical pending readback retained",z.all_byte_hashes_exact===true&&z.physical_readback_pending===true&&z.no_new_mathematical_credit===true);
 ck("exact chunk and frame count",z.chunks.length===41&&z.frames===44);
 for(let i=0;i<z.chunks.length;i++){const q=z.chunks[i];ck("ordered raw chunk "+(i+1),q.index===i+1&&q.offset===i*16384&&q.bytes===Math.min(16384,p.object.bytes-i*16384)&&/^[0-9a-f]{64}$/.test(q.sha256));}
 ck("total chunk bytes",z.chunks.reduce((n,q)=>n+q.bytes,0)===p.object.bytes);
 ck("supported physical response schema and commit",ph.schema==="P196_EXACT_RAW_OBJECT_SUPPORTED_PHYSICAL_READBACK_V1"&&ph.repository==="taco-jpg/p196-algorithm"&&ph.commit==="8143b65a1d46ce4d813a262671a8b9257053d57c");
 ck("supported physical exact path and object",ph.path==="research/checkpoints/original196-literal-core-object-once-transport01/object/"+p.module.replaceAll(".","/")+".olean"&&ph.mode==="RAW_GIT"&&eq(ph.object,p.object));
 ck("supported physical exact original and transport joins",eq(ph.transport_receipt,pins.transport)&&eq(ph.root_reconstruction,pins.reconstruction)&&eq(ph.original_PASS_receipt,ep.original_receipt)&&eq(ph.Root_adoption,ep.Root_adoption));
 ck("later completed byte equality no proof upgrade",ph.all_decoded_bytes_equal===true&&ph.proof_credit_added===false);
 const response=ph.supported_full_base64_response,payload=response.structuredContent;
 ck("supported complete payload metadata",response.isError===false&&payload.encoding==="base64"&&payload.sha===p.object.git_blob);
 ck("current exact RAW route",eq(p.transport,{kind:"RAW_GIT",payload:p.object}));
 if(failures.length===0){
 const b64=payload.content.replace(/\s/g,"");
 ck("strict base64 syntax",b64.length%4===0&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(b64));
 if(failures.length===0){const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",bytes=[];
 for(let i=0;i<b64.length;i+=4){const a=alpha.indexOf(b64[i]),b=alpha.indexOf(b64[i+1]),c=alpha.indexOf(b64[i+2]),d=alpha.indexOf(b64[i+3]);bytes.push((a<<2)|(b>>4));if(c>=0)bytes.push(((b&15)<<4)|(c>>2));if(d>=0)bytes.push(((c&3)<<6)|d);}
 ck("complete provided physical bytes match accepted object",eq(hashBytes(bytes),p.object));}
 }
 }catch(err){ck("bounded physical record evaluation: "+String(err),false);}
 return{schema:"LITERAL_CORE_PHYSICAL_DIRECT_CHECKS_V1",qualification:"Saved original full-text records only. Full supported base64 bytes checked locally; no artifact, binary endpoint, native process or source replay.",check_count:checks.length,failures,checks};
}
