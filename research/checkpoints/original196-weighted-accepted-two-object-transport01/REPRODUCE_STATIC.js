function reproduceWeightedTransportPair(api,id){
 const texts=Object.fromEntries(api.full_texts.map(v=>[v.role,v.full_text]));
 const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 for(const row of api.full_texts)if(!same(id(row.full_text),row.identity))throw Error("Text identity "+row.role);
 const json=role=>JSON.parse(texts[role]),basis=json("basis_manifest"),weighted=texts.original_weighted_controller;
 const start=weighted.indexOf("def preserve_compile_stage("),next=weighted.indexOf("\ndef ",start+1);
 if(start<0||next<0)throw Error("Original archive function absent");
 const capture=weighted.slice(start,next).replace(/\n+$/,"\n");
 if(capture!==texts.original_package_assembly||capture!==texts.basis_package_assembly)throw Error("Original compile-package construction changed");
 const review=Function(texts.checker+";return reviewWeightedObjectTransport;")();
 const out={};
 for(const key of ["parent","child"]){
  const m=json(key+"_manifest"),receipt=json(key+"_original_receipt"),n=Math.ceil(receipt.object.bytes/m.limits.chunk_bytes);
  const x={manifest:m,script:texts[key+"_controller"],receipt,adoption:json("original_adoption"),workflow:texts[key+"_workflow"],renderer:texts[key+"_renderer"],preserve_compile_stage:capture,pattern_checker:texts.pattern_checker,expected_chunks:n,expected_last_chunk:receipt.object.bytes-(n-1)*m.limits.chunk_bytes,delta:json(key+"_delta"),basis_script:texts.basis_controller,basis_manifest:basis,basis_package_assembly:texts.basis_package_assembly,basis_renderer:texts.basis_renderer};
  const report=review(x,id),expected=api.packet_inputs[key].checks;
  if(!same(id(JSON.stringify(report,null,2)+"\n"),expected))throw Error("Static report differs "+key);
  out[key]={checks:report.check_count,constant_spans:report.constant_spans,chunk_count:report.chunk_count,report:expected};
 }
 return{status:"BOTH_EXACT_STATIC_REPORTS_REPRODUCED",packets:out,transport_executions:0,original_proof_log_endpoint_reads:0,binary_acquisitions:0};
}