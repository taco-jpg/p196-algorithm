
return function reproduceC54(packet,held){
 const byPath=new Map(packet.records.map(r=>[r.path,r]));
 function raw(path){const r=byPath.get(path);if(!r)throw Error("Missing record "+path);const b=typeof r.complete_utf8==="string"?r.complete_utf8:held[r.identity.git_blob];if(typeof b!=="string")throw Error("Missing complete required body "+path);return b;}
 const H=new Function(raw("reproduction/hash-factory.js"))(),eq=(a,b)=>a&&b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 for(const r of packet.records)if(!eq(H.pin(raw(r.path)),r.identity))throw Error("Record identity "+r.path);
 const spec=JSON.parse(raw("reproduction/inputs.json")),I={};
 for(const[k,v]of Object.entries(spec.inputs)){I[k]=raw(v.path);if(!eq(H.pin(I[k]),v.identity))throw Error("Input identity "+k);}
 const E=new Function(raw("reproduction/compact-json-editor.js"))()(H),T=new Function(raw("reproduction/raw-tree-hash.js"))();
 const out=new Function(raw("reproduction/build-c54.js"))()(H,E,T,I);
 const result=new Function(raw("reproduction/check-c54.js"))()(H,T,I,out);
 const generated={component:out.component,contexts:out.contexts,count_proof:out.countProof,plan:out.plan.after.complete_utf8,DATA:out.data.after.complete_utf8,fit:JSON.stringify(out.fit,null,2)+"\n",plan_DATA_correspondence:JSON.stringify(out.whole_correspondence,null,2)+"\n",physical_text_correspondence:JSON.stringify(out.physical_text_correspondence,null,2)+"\n"};
 const names={component:"current/component.json",contexts:"current/context-domains.json",count_proof:"current/count-proof.json",plan:"current/plan.json",DATA:"current/DATA.json",fit:"current/fit.json",plan_DATA_correspondence:"correspondence/plan-DATA.json",physical_text_correspondence:"correspondence/physical-guides.json"};
 for(const[k,b]of Object.entries(generated))if(!eq(H.pin(b),spec.expected_outputs[k])||b!==raw(names[k]))throw Error("Exact generated output "+k);
 const evidence=JSON.parse(raw("verification/complete-evidence.json"));
 if(JSON.stringify(out.checks)!==JSON.stringify(evidence.builder_checks))throw Error("Builder checks differ");
 if(JSON.stringify(result)!==JSON.stringify(evidence.current_checker_result))throw Error("Checker complete evidence differs");
 if(JSON.stringify(out.qualified_models)!==JSON.stringify(evidence.qualified_JS_models))throw Error("Qualified models differ");
 return{status:"PASS_EXACT_C54_SOURCE_REPRODUCTION",complete_records:packet.records.length,builder_checks:out.checks.length,checker_checks:result.passed,static_checks:out.checks.length+result.passed,qualified_JS_models:out.qualified_models.length,whole_metadata_pairs:2,metadata_spans_each_direction:12,whole_physical_guide_pairs:2,physical_guide_spans_each_direction:4,generated_output_pins:Object.fromEntries(Object.entries(generated).map(([k,b])=>[k,H.pin(b)])),Python_executed:false,actual_map:null,actual_runtime:null};
};