function checkFamilyRepairFourRegeneration(B,H,U) {
 const checks=[],j=x=>JSON.stringify(x,null,2)+"\n";
 const ck=(name,text,key)=>{const pass=text===B[key].text;checks.push({name,pass,identity:H(text)});if(!pass)throw Error(name);};
 const source=Function(B.source_builder.text+";return buildFamilyRepairFourSources;")()(B,H);
 ck("exact source catalogue",j(source.catalog),"catalog");
 ck("exact target specs",j(source.specs),"target_specs");
 ck("exact literal full drivers",j(source.drivers),"driver_specs");
 ck("exact closed source review map",j(source.sourceReview),"source_review_map");
 ck("exact thirty-copy union",j(source.union),"union");
 const control=Function(B.controller_builder.text+";return buildFamilyRepairFourController;")()(B,U,H);
 ck("exact current controller",control.controller,"controller");
 ck("exact reversible controller delta",j(control.delta),"controller_delta");
 ck("exact current control metadata",j(control.metadata),"control_metadata");
 const env=Function(B.envelope_builder.text+";return buildFamilyRepairFourEnvelope;")()(B,H);
 for(const key of ["renderer","workflow","action","launcher","budget","manifest"])ck("exact envelope "+key,typeof env[key]==="string"?env[key]:j(env[key]),key);
 const protocol=Function(B.protocol_builder.text+";return buildFamilyRepairFourProtocol;")()(B);
 for(const key of ["protocol","templates"])ck("exact "+key,j(protocol[key]),key);
 const delta=JSON.parse(B.controller_delta.text);
 function apply(text,ops){for(const op of ops.slice().sort((a,b)=>b.offset-a.offset)){if(text.slice(op.offset,op.offset+op.before.length)!==op.before)throw Error("Exact delta span "+op.reason);text=text.slice(0,op.offset)+op.after+text.slice(op.offset+op.before.length);}return text;}
 ck("all fifteen forward spans",apply(B.basis_controller.text,delta.operations),"controller");
 ck("all fifteen inverse spans",apply(B.controller.text,delta.inverse_operations),"basis_controller");
 return {schema:"P196_FAMILY_REPAIR01_FOUR_CURRENT30_EXACT_REGENERATION_V1",comparison_count:checks.length,checks,findings:0,controller_spans:delta.operation_count,function_count:delta.functions.total,literal_functions:delta.functions.literal.length,adapted_functions:delta.functions.adapted,qualification:"Pure JavaScript reproduction of the exact immutable current source/control/envelope/protocol recipe. No Python, Lean, original endpoint, payload, authority or ref action."};
}
