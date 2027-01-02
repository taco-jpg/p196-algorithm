function checkLiteralCorePhysicalNegatives(input,H,hashBytes,check) {
 const clone=x=>JSON.parse(JSON.stringify(x)),results=[];
 const cases=[
 ["old native run substituted","accepted run is not old zero-entry run",d=>d.transport.original_run=53236064240],
 ["wrong current transport run","actual independent transport run",d=>d.transport.current_run="53240536665"],
 ["source rebuilt","zero transport compiler_invocations",d=>d.transport.compiler_invocations=1],
 ["old endpoint recalled","zero transport original_job_log_endpoint_reads",d=>d.transport.original_job_log_endpoint_reads=1],
 ["authorization on signed redirect","signed redirect strips authorization",d=>d.transport.requests[3].authorization_attached=true],
 ["request limit raised","transport hard limits literal",d=>d.transport.limits.http_requests=5],
 ["wrong original archive","original compile carrier package_member",d=>d.transport.package_member="target002-compile.tar.gz"],
 ["historical pending record rewritten","historical pending readback retained",d=>d.reconstruction.physical_readback_pending=false],
 ["missing exact chunk","exact chunk and frame count",d=>d.reconstruction.chunks.pop()],
 ["chunk offset altered","ordered raw chunk 3",d=>d.reconstruction.chunks[2].offset++],
 ["foreign physical path","supported physical exact path and object",d=>d.physical_readback.path+="x"],
 ["no completed byte verification","later completed byte equality no proof upgrade",d=>d.physical_readback.all_decoded_bytes_equal=false],
 ["UTF8 binary response","supported complete payload metadata",d=>d.physical_readback.supported_full_base64_response.structuredContent.encoding="utf-8"],
 ["invalid base64 response","strict base64 syntax",d=>d.physical_readback.supported_full_base64_response.structuredContent.content+="!"],
 ["changed decoded original byte","complete provided physical bytes match accepted object",d=>{const p=d.physical_readback.supported_full_base64_response.structuredContent;p.content=(p.content[0]==="A"?"B":"A")+p.content.slice(1);}]
 ];
 for(const[name,wanted,mutate]of cases){
 const x=clone(input),d=Object.fromEntries(Object.entries(x.records).map(([k,v])=>[k,JSON.parse(v.text)]));mutate(d);
 for(const k of ["transport","reconstruction","physical_readback"]){if(k==="reconstruction")d[k].receipt=x.pins.transport;if(k==="physical_readback"){d[k].transport_receipt=x.pins.transport;d[k].root_reconstruction=x.pins.reconstruction;}
 const text=JSON.stringify(d[k],null,2)+"\n",identity=H(text);x.records[k]={text,identity};x.pins[k]=identity;}
 x.providers.accepted_core_physical_pins=x.pins;const q=x.providers.compiled_proof_providers[0].qualification;q.transport_receipt=x.pins.transport;q.root_reconstruction=x.pins.reconstruction;q.physical_readback=x.pins.physical_readback;
 const r=check(x,H,hashBytes);results.push({name,required_rejection:wanted,rejected:r.failures.includes(wanted),failures:r.failures});
 }
 return{schema:"LITERAL_CORE_PHYSICAL_SEMANTIC_NEGATIVES_V1",fixture_count:results.length,all_rejected:results.every(x=>x.rejected),results};
}
