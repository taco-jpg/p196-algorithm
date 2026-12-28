function checkSparse52308608583ObservedMetadata(receipt,binding,request,claimReadback,outputReadback) {
 const rows=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(id,a,b)=>rows.push({id,pass:JSON.stringify(canon(a))===JSON.stringify(canon(b)),actual:a,expected:b});
 eq("observer.status",receipt.status,"PASS_TWO_METADATA_HEADERS_ONLY");eq("observer.headers",receipt.header_JSON_parses,2);
 eq("observer.payload",receipt.payload_chunks_parsed,0);eq("observer.remaining",receipt.remaining_headers_parsed,0);eq("observer.terminal",receipt.terminal_records_parsed,0);eq("observer.original",receipt.original_requests_by_reviewer,0);eq("observer.decoder",receipt.decoder_calls,0);
 eq("observer.record.count",receipt.observations.length,2);eq("claim.readback",claimReadback.status,"PASS");eq("receipt.readback",outputReadback.status,"PASS");
 const first=receipt.observations[0].header,second=receipt.observations[1].header;
 eq("header.actual.environment.keys",Object.keys(first.actual_environment).sort(),Object.keys(binding.actual_environment).sort());
 for(const[k,v]of Object.entries(binding.actual_environment))eq("header.actual.environment."+k,first.actual_environment[k],v);
 eq("header.controls.admitted.type",typeof first.controls_admitted,"boolean");
 if(first.controls_admitted===true){
  eq("header.admitted.directory",first.directory,binding.output_directory);
  eq("header.context.keys",Object.keys(first.context).sort(),Object.keys(binding.expected_context).sort());
  for(const[k,v]of Object.entries(binding.expected_context))eq("header.context."+k,first.context[k],v);
 }else{
  eq("header.rejected.context",first.context,null);
  eq("header.rejected.directory.allowed",first.directory===null||first.directory===binding.output_directory,true);
 }
 eq("header.file.count.bounded",Number.isInteger(first.files_planned)&&first.files_planned>=1&&first.files_planned<=129,true);
 eq("first.role.origin",second.origin,"GENERATED_READ_ONLY_METADATA");
 eq("first.role.bytes.bound",Number.isSafeInteger(second.bytes)&&second.bytes>=0&&second.bytes<=1048576,true);
 eq("first.role.sha256.shape",typeof second.sha256==="string"&&/^[0-9a-f]{64}$/.test(second.sha256),true);
 eq("headers.utf8.bounds",receipt.observations.every(x=>x.json_utf8_bytes<=8192),true);
 eq("header.kind.key.order.independent",typeof first.kind==="string"&&typeof second.kind==="string",true);
 return {schema:"p196.independent.sparse_certificate0001.observed_current_header_bindings.v1",total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,extra_header_parses:0,payload_parses:0,proof_semantics_inspected:false};
}
return checkSparse52308608583ObservedMetadata;