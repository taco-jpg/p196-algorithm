function testSourceKernelDataDecoder(rows,manifests,decoderText,hashText){
 const D=Function(hashText+"\n"+decoderText+";return {run:sourceKernelZlibTransport,binaryIdentity,encode64,utf8Bytes};")(),H=s=>D.binaryIdentity(D.utf8Bytes(s));
 const clone=x=>JSON.parse(JSON.stringify(x)),results=[];
 const zero=["compiler_invocations","checker_invocations","source_entries","original_job_log_endpoint_reads","repository_mutations","provider_rebuilds","archive_extractions_to_filesystem","non_object_tar_file_contents_read","request_retries"];
 const mutants=[
 ["legacy PASS key",(d,r)=>{d.original_full_PASS_receipt=d.original_source_compile_kernel_receipt;}, "Partial-proof DATA classification"],
 ["accepted imported driver",(d,r)=>{d.imported_driver_status=r.imported_driver_status="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS";},"Partial-proof DATA classification"],
 ["acceptance credit",(d,r)=>{d.no_acceptance_credit=r.no_acceptance_credit=false;},"Partial-proof DATA classification"],
 ["legacy receipt schema",(d,r)=>{r.schema="P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1";},"Partial-proof DATA classification"],
 ["legacy accepted receipt status",(d,r)=>{r.status="EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION";},"Receipt exact binding"],
 ["compiler invocation",(d,r)=>{r.compiler_invocations=1;},"Unexpected work compiler_invocations"],
 ["signed redirect authorization",(d,r)=>{r.signed_redirect_authorization_forwarded=true;},"Request/resource bounds"],
 ["wrong original artifact",(d,r)=>{r.artifact_id++;},"Receipt exact binding"]
 ];
 for(const key of ["joint","cap26"]){
  const row=rows[key],m=clone(manifests[key]);m.status="ROOT_FROZEN_FOR_ONE_TRANSPORT";m.distinct_root_review=H("SYNTHETIC DISTINCT REVIEW, NOT AN ACTUAL APPROVAL\n");
  const frozen={data:m,identity:H(JSON.stringify(m,null,2)+"\n")},actual={run:900001,job:900002,head:"f".repeat(40)};
  const bytes=[120,156,3,0,0,0,0,1],payload=D.binaryIdentity(bytes);
  function logFor(mutate){
   const descriptor={schema:"p196-exact-zlib-source-kernel-object-carrier-v1",original_path:row.object_member,object:row.object,compressed:payload,algorithm:"zlib",payload_path:"object/"+row.object.git_blob+".olean.zlib",byte_verification:"ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED",original_source_compile_kernel_receipt:row.receipt,Root_adoption:row.adoption,imported_driver_status:"IMPORTED_AXIOM_AUDIT_REJECTED",no_acceptance_credit:true};
   const receipt={schema:"P196_SOURCE_KERNEL_OBJECT_ZLIB_DATA_RECEIPT_V1",status:"EXACT_SOURCE_KERNEL_OBJECT_COMPRESSED_DATA_ONLY",repository:"taco-jpg/p196-algorithm",current_run:String(actual.run),current_attempt:1,current_head:actual.head,manifest:frozen.identity,controller:m.controller,original_run:row.original_run,original_head:row.original_head,artifact_id:row.artifact_id,artifact_name:row.artifact_name,object:row.object,source:row.source,original_source_compile_kernel_receipt:row.receipt,Root_adoption:row.adoption,package:row.package,compressed_payload:payload,outer_archive:row.outer_archive,chunk_count:1,extracted_member:row.object_member,output_transport:row.output_transport,compressed_roundtrip_verified:true,imported_driver_status:"IMPORTED_AXIOM_AUDIT_REJECTED",no_acceptance_credit:true,signed_redirect_authorization_forwarded:false,requests:[200,200,302,200].map((status,i)=>({method:"GET",status,authorization_attached:i!==3})),elapsed_seconds:1.25};
   for(const n of zero)receipt[n]=0;
   if(mutate)mutate(descriptor,receipt);
   const dt=JSON.stringify(descriptor)+"\n",di=H(dt);receipt.descriptor=di;
   const rt=JSON.stringify(receipt)+"\n",ri=H(rt),schema="P196_EXACT_OBJECT_ZLIB_TRANSPORT_FRAME_V1";
   return [
    {schema,kind:"begin",object:row.object,compressed_payload:payload,chunk_count:1,chunk_bytes:16384,output_transport:row.output_transport},
    {schema,kind:"payload_chunk",object_git_blob:row.object.git_blob,payload_git_blob:payload.git_blob,index:1,offset:0,bytes:bytes.length,sha256:payload.sha256,data_b64:D.encode64(bytes)},
    {schema,kind:"descriptor",identity:di,data_b64:D.encode64(D.utf8Bytes(dt))},
    {schema,kind:"receipt",identity:ri,data_b64:D.encode64(D.utf8Bytes(rt))},
    {schema,kind:"complete",object:row.object,compressed_payload:payload,descriptor:di,receipt:ri,chunk_count:1}
   ].map(f=>"P196_EXACT_OBJECT_TRANSPORT "+JSON.stringify(f)).join("\n")+"\n";
  }
  const out=D.run(logFor(),row,frozen,actual);
  if(out.record.no_acceptance_credit!==true||out.record.imported_driver_status!=="IMPORTED_AXIOM_AUDIT_REJECTED"||out.record.raw_git_availability_asserted!==false||out.record.no_new_mathematical_credit!==true||out.identity.git_blob!==payload.git_blob)throw Error(key+" positive classification");
  results.push({target:key,case:"synthetic DATA classification",passed:true});
  for(const[name,mutate,error]of mutants){let observed=null;try{D.run(logFor(mutate),row,frozen,actual);}catch(e){observed=String(e.message);}if(observed!==error)throw Error(key+" "+name+" expected "+error+" observed "+observed);results.push({target:key,case:name,rejected:true,error:observed});}
 }
 return {schema:"P196_SOURCE_KERNEL_DATA_DECODER_FIXTURES_V1",positive_cases:2,semantic_rejections:16,failed:0,results,qualification:"Synthetic eight-byte payload and frozen-review fixture only. No original archive/object was acquired; no zlib execution or actual decompression claim. Fixtures attest no acceptance credit and exercise exact inherited record/chunk guards; Python/native/endpoint/ref actions zero."};
}