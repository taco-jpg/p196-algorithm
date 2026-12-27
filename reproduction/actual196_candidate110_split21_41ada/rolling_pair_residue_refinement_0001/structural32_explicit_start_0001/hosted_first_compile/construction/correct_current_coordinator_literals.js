function correctCurrentCoordinator(s,H){
 const clone=x=>JSON.parse(JSON.stringify(x)), old=s.files["run_first_compile.py"];
 const ns="Agent104.DFASafety.NativeRefinements.RollingPairResidueMemory32_0001.";
 const oldEndpoints=["run_erasure","acceptance_iff","last_two_from_start","current_aliases_separated","original196_invariant_lifts"].map(x=>ns+x);
 const edits=[
  {id:"current-source-API-pin",from:"plan['source_api_review_sha256'] == 'e0afe4a1805b3fdc955b7cec97ccb6b6a7b560b8a7e9302fae46932f905b8892'",to:"plan['source_api_review_sha256'] == '"+s.files["compile_source/independent_source_API_review.json"].pin.sha256+"'"},
  {id:"current-seven-ordered-endpoints",from:"plan['endpoints'] == "+JSON.stringify(oldEndpoints),to:"plan['endpoints'] == "+JSON.stringify(s.config.endpoints)},
  {id:"current-import-description",from:"Installed pairs equal all13 actual accepted pairs",to:"Installed pairs equal all14 actual accepted pairs"}
 ];
 let raw=old.raw, spanEdits=[];
 for(const e of edits){const at=raw.indexOf(e.from);if(at<0||raw.indexOf(e.from,at+e.from.length)>=0)throw Error("Nonunique exact input "+e.id);spanEdits.push({...e,offset:at});raw=raw.slice(0,at)+e.to+raw.slice(at+e.from.length)}
 let inverse=raw;for(const e of spanEdits.slice().reverse()){if(inverse.slice(e.offset,e.offset+e.to.length)!==e.to)throw Error("Inverse span "+e.id);inverse=inverse.slice(0,e.offset)+e.from+inverse.slice(e.offset+e.to.length)}
 if(inverse!==old.raw)throw Error("Exact inverse differs");
 const out=clone(s);out.files["run_first_compile.py"]={raw,pin:H.pinText(raw)};
 out.required_operations_fields.coordinator_sha256=out.files["run_first_compile.py"].pin.sha256;
 for(const path of ["metadata/named_dispatch_fields.json","activation_dispatch_contract.json"]){
  const o=out.objects[path], row=o.bindings.find(x=>x.field==="coordinator_sha256");if(!row)throw Error("Missing binding "+path);
  row.identity=clone(out.files["run_first_compile.py"].pin);
  const body=JSON.stringify(o,null,2)+"\n";out.files[path]={raw:body,pin:H.pinText(body)};
 }
 out.coordinator_current_literal_correction={
  schema:"p196.structural32.unpublished_coordinator_literal_correction.v1",
  status:"SOURCE_ONLY_EXACT_THREE_LITERAL_CORRECTION",
  before:old.pin,after:out.files["run_first_compile.py"].pin,edits:spanEdits,operations:3,substitutions:3,forward_inverse_exact:true,
  explanation:"Two executable current-target guards retained donor literals after initial mechanical template derivation. Current source/API SHA and all seven ordered endpoint names now match independently accepted Structural32 source. The third edit corrects only the inherited thirteen-import explanatory message. No subject evaluation or prior passed-comparison replay occurred.",
  subject_program_evaluations:0,prior_successful_checks_replayed:0
 };
 return out;
}