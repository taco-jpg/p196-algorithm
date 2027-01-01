function collisionTransportCheck(d,H,mutate){
 const checks=[],ck=(label,p)=>{checks.push({label,pass:!!p});if(!p)throw Error(label);},norm=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(norm):Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])]))):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const p=d.providers,decoded={};ck("exact transport keys",eq(Object.keys(p.accepted_collision_transport_evidence).sort(),Object.keys(d.pins).sort()));
 for(const[k,pin]of Object.entries(d.pins)){const row=p.accepted_collision_transport_evidence[k];ck(k+" exact entry fields",eq(Object.keys(row).sort(),["full_text","identity"]));ck(k+" pinned identity",eq(row.identity,pin));ck(k+" complete UTF8",eq(H(row.full_text),pin));decoded[k]=JSON.parse(row.full_text);}
 if(mutate)mutate(decoded);
 const orig=Object.fromEntries(Object.entries(p.accepted_collision_original_evidence).map(([k,x])=>[k,JSON.parse(x.full_text)]));
 for(const[i,e]of d.expectations.entries()){
 const row=p.compiled_proof_providers[i+3],tr=decoded[e.receipt_key],ph=decoded[e.physical_key],r=orig[i===0?"base_receipt":"physical_receipt"],carrier=r.compile_carrier,pay=row.transport.payload;
 const fields={schema:i===0?"P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1":"P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1",status:i===0?"EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION":"EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION",repository:"taco-jpg/p196-algorithm",original_run:53192185183,original_head:"63bde8be6331babdc23a702813b3567f464e534c",source:row.source,object:row.object,original_full_PASS_receipt:row.original_receipt,Root_adoption:d.original_pins.root_adoption,current_run:e.current_run,current_head:e.current_head,current_attempt:1,controller:e.controller,manifest:e.manifest,limits:e.limits,artifact_id:e.artifact_id,artifact_name:e.artifact_name,outer_archive:e.outer_archive,package:e.package,package_member:e.package_member,extracted_member:e.extracted_member};
 for(const[k,v]of Object.entries(fields))ck(i+" transport "+k,eq(tr[k],v));
 ck(i+" exact carrier kind",eq(row.transport,e.transport));
 for(const k of ["compiler_invocations","checker_invocations","provider_rebuilds","source_entries","repository_mutations","original_job_log_endpoint_reads","request_retries","archive_extractions_to_filesystem","non_object_tar_file_contents_read"])ck(i+" zero "+k,Number.isInteger(tr[k])&&tr[k]===0);
 ck(i+" elapsed bounded",typeof tr.elapsed_seconds==="number"&&tr.elapsed_seconds>=0&&tr.elapsed_seconds<=180);
 ck(i+" redirect stripped",tr.signed_redirect_authorization_forwarded===false);
 for(const k of ["artifact_id","artifact_name","outer_archive","package","package_member"])ck(i+" original carrier "+k,eq(tr[k],carrier[k]));
 const req=tr.requests;ck(i+" exact4 requests",req.length===4);
 for(let j=0;j<4;j++){ck(i+" request label "+j,req[j].label===["activation_commit","artifact_metadata","artifact_zip","signed_artifact_zip"][j]);ck(i+" request method "+j,req[j].method==="GET");ck(i+" request status "+j,req[j].status===[200,200,302,200][j]);ck(i+" request credentials "+j,req[j].authorization_attached===[true,true,true,false][j]);}
 ck(i+" archive length",req[3].bytes===tr.outer_archive.bytes);
 const m=tr.artifact_metadata;for(const[k,v]of Object.entries({id:tr.artifact_id,name:tr.artifact_name,expired:false,size_in_bytes:tr.outer_archive.bytes,digest:"sha256:"+tr.outer_archive.sha256}))ck(i+" artifact "+k,eq(m[k],v));
 ck(i+" artifact original run",m.workflow_run.id===53192185183);ck(i+" artifact head",m.workflow_run.head_sha===tr.original_head);ck(i+" artifact branch",m.workflow_run.head_branch==="main");
 ck(i+" bounded tar members",tr.tar_members.length>0&&tr.tar_members.length<=16&&new Set(tr.tar_members.map(x=>x.name)).size===tr.tar_members.length);
 ck(i+" unique object tar member",eq(tr.tar_members.filter(x=>x.name===tr.extracted_member),[{bytes:row.object.bytes,name:tr.extracted_member}]));
 ck(i+" bounded tar bytes",tr.tar_bytes>0&&tr.tar_bytes<=e.limits.tar_bytes);
 const phFields={schema:"P196_EXACT_GIT_CARRIER_PHYSICAL_READBACK_V1",repository:"taco-jpg/p196-algorithm",ref:e.physical_ref,path:e.physical_path,identity:pay,encoding:"base64",all_bytes_exact:true,original_Pass_object:row.object,transport_receipt:e.receipt,accepted_original_receipt:row.original_receipt,root_adoption:d.original_pins.root_adoption};
 for(const[k,v]of Object.entries(phFields))ck(i+" physical "+k,eq(ph[k],v));
 for(const k of ["original_native_log_endpoint_reads","compiler_invocations","provider_rebuilds"])ck(i+" physical zero "+k,Number.isInteger(ph[k])&&ph[k]===0);
 ck(i+" chunks",tr.chunk_bytes===16384&&tr.chunk_count===Math.ceil(pay.bytes/16384)&&tr.chunk_count<=e.limits.maximum_chunks);
 if(i===0){
 const de=decoded.base_descriptor;for(const[k,v]of Object.entries({schema:"p196-exact-zlib-object-carrier-v1",algorithm:"zlib",object:row.object,compressed:pay,byte_verification:"ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED",original_full_PASS_receipt:row.original_receipt,Root_adoption:d.original_pins.root_adoption,original_path:tr.extracted_member,payload_path:"object/"+row.object.git_blob+".olean.zlib"}))ck("Base descriptor "+k,eq(de[k],v));
 ck("Base exact compressed payload",eq(tr.compressed_payload,pay));ck("Base descriptor pin",eq(tr.descriptor,d.pins.base_descriptor)&&eq(row.transport.descriptor,d.pins.base_descriptor));ck("Base roundtrip",tr.compressed_roundtrip_verified===true);
 ck("Base output parameters",eq(tr.output_transport,{algorithm:"zlib",kind:"BOUNDED_ZLIB_GIT",level:9,maximum_decoded_bytes:10125697,maximum_payload_bytes:4194304,wbits:15}));
 ck("Base exact overflow sentinel",row.transport.maximum_decoded_bytes===row.object.bytes+1&&row.object.bytes===10125696);ck("Base compressed bound",pay.bytes>0&&pay.bytes<=4194304);
 }else ck("Physical raw exact",eq(row.transport,{kind:"RAW_GIT",payload:row.object}));
 }
 return checks;
}
