function buildNative39Controls(d,H){
 const orig=d.prior_controller.raw,old=d.prior_manifest.data,m=d.manifest.data,steps=[];
 let c=orig;
 const change=(label,before,after,expected)=>{const hits=[];let at=0;while((at=c.indexOf(before,at))>=0){hits.push(at);at+=before.length;}if(hits.length!==expected)throw Error(label+" occurrence "+hits.length);const bp=H.textPin(c);for(let i=hits.length-1;i>=0;i--)c=c.slice(0,hits[i])+after+c.slice(hits[i]+before.length);steps.push({label,before,after,occurrences:hits,before_identity:bp,after_identity:H.textPin(c)});};
 const oldBlock=d.prior_authority_block.raw,hist=d.historical_authority_block.raw;
 for(const [before,after]of [["native38","native39"],["NATIVE38","NATIVE39"],["Native38","Native39"]]){
  const matches=[...c.matchAll(new RegExp(before+"(?![0-9])","g"))];if(!matches.length)continue;
  const bp=H.textPin(c),hits=matches.map(x=>x.index);for(let i=hits.length-1;i>=0;i--)c=c.slice(0,hits[i])+after+c.slice(hits[i]+before.length);
  steps.push({label:"Fresh routing namespace "+before,before,after,occurrences:hits,before_identity:bp,after_identity:H.textPin(c)});
 }
 change("Historical current38 authority caller binding",oldBlock,'    prior_manifest38 = json.loads(get_blob(m["baseline"]["native38_original_manifest"]))\n'+hist,1);
 change("Current provider count in documentation","Copy198 existing qualified Lean4.19 providers","Copy203 existing qualified Lean4.19 providers",1);
 change("Exact frozen counts","EXPECTED_COUNTS="+JSON.stringify(old.counts),"EXPECTED_COUNTS="+JSON.stringify(m.counts),1);
 change("Current source exclusion count","CURRENT_CONSUMED_COUNT=1137","CURRENT_CONSUMED_COUNT=1146",1);
 change("Exact new manifest pin","MANIFEST_PIN="+JSON.stringify(d.prior_manifest.pin),"MANIFEST_PIN="+JSON.stringify(d.manifest.pin),1);
 change("Copy-only current provider identity label","COPIED_ACTUAL198_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL203_EXISTING_SCOPE_NO_REEXECUTION",1);
 const anchor='\n    available = {p["module"] for p in providers}\n';
 change("Current actual203 authority before unchanged generic source intake",anchor,"\n"+d.authority_block.raw+"\n"+d.authority_physical_block.raw+anchor,1);
 const controllerPin=H.textPin(c);
 let workflow=d.prior_workflow.raw.replace(/native38(?![0-9])/g,"native39").replace(/NATIVE38(?![0-9])/g,"NATIVE39").replace(/Native38(?![0-9])/g,"Native39").replace("Copy198 exact existing objects","Copy203 exact existing objects").replace(JSON.stringify(d.prior_controller.pin),JSON.stringify(controllerPin));
 const minimumResponseBound=4*Math.ceil(controllerPin.bytes/3)+65536;
 const responseBound=minimumResponseBound<=1048576?1048576:2097152;
 if(minimumResponseBound>2097152)throw Error("Unexpected controller bootstrap size");
 if(responseBound!==1048576)workflow=workflow.replace("response.read(1048577)","response.read(2097153)").replace("assert len(data)<=1048576","assert len(data)<=2097152");
 const publisher=d.prior_publisher.raw.replace(/native38(?![0-9])/g,"native39").replace(/NATIVE38(?![0-9])/g,"NATIVE39").replace(/Native38(?![0-9])/g,"Native39");
 return{controller:{raw:c,pin:controllerPin},workflow:{raw:workflow,pin:H.textPin(workflow)},publisher:{raw:publisher,pin:H.textPin(publisher)},inverse:{schema:"P196_FINITE196_NATIVE39_COMPLETE_CONTROL_INVERSE_V1",before:d.prior_controller.pin,after:controllerPin,regions:steps,whole_forward_reverse_required:true,namespace_suffix_rule:"No replacement when followed by a digit; literal native311-runtime unchanged",unchanged_functions:["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path"],bootstrap_response_bound:{prior:1048576,current:responseBound,reason:"Pinned controller grew from historical complete authority predicates; payload identity and AST parse/compile remain exact."}},workflow_inverse:{before:d.prior_workflow.pin,after:H.textPin(workflow),before_utf8:d.prior_workflow.raw,after_utf8:workflow},publisher_inverse:{before:d.prior_publisher.pin,after:H.textPin(publisher),before_utf8:d.prior_publisher.raw,after_utf8:publisher}};
}