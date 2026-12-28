"use strict";
function checkParserSource(T,E,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const r of E.references){const p=H(T[r.id]);C("whole reference "+r.id,p.bytes===r.pin.bytes&&p.sha256===r.pin.sha256&&p.git_blob===r.pin.git_blob);}
 const S=JSON.parse(T.static),scope=JSON.parse(T.scope),full=JSON.parse(T.full),D=JSON.parse(T.delta),P=T.parser,B=T.baseline_parser;
 C("current actual source and tree",S.source_core===E.native_metadata.sha&&S.source_core==="680e2620881dc58408a2f455e89d929e63eb0072"&&E.native_metadata.tree.sha==="25be3f5afab6143b6d7080625c799a4d5b141b82");
 for(const row of E.runtime_input_leaves)C("actual selected input leaf "+row.name,row.pass&&row.pin.git_blob===row.leaf.sha&&row.pin.bytes===row.leaf.size);
 C("literal126 provider authority",H(T.providers).git_blob==="6b96166978f4d94df5f56612a9cf4471d9af79db"&&eq(S.provider_union_pin,H(T.providers)));
 C("full scope and inventory",eq(S.scope_template,scope)&&eq(S.fullTypes,full));
 C("current fixed cardinalities",eq(S.fixed_counts,{modules:3,endpoints:7,native_stages:9,retained_providers:126,prospective_modules:129})&&scope.targets.length===3&&scope.targets.flatMap(x=>x.endpoints).length===7&&full.modules.length===3);
 C("full exact module order",eq(scope.targets.map(x=>x.module),full.modules.map(x=>x.module)));
 for(let i=0;i<3;i++){const t=scope.targets[i],f=full.modules[i];C("complete types and endpoints "+t.module,eq(t.endpoints,f.endpoints)&&t.explicit_imported_types===t.endpoints.length&&Object.keys(f.full_public_types).length===t.endpoints.length&&Object.keys(f.raw_public_types).length===t.endpoints.length&&Object.keys(f.full_expanded_types).length===t.endpoints.length&&Object.keys(f.raw_expanded_types).length===t.endpoints.length&&eq(f.argument_order,t.argument_order)&&eq(f.explicit_argument_counts,t.explicit_argument_counts));}
 C("literal current controller",eq(S.controller_pin,H(T.controller)));
 C("five exact freeze fields",eq(S.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 C("actual workflow and all step names",T.workflow.includes("name: "+S.expected_workflow_name)&&Object.values(S.expected_step_names).every(x=>T.workflow.includes(x)));
 let forward=B;for(const f of D.frames){C("exact old frame "+f.label,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}
 C("exact current derivative",forward===P);let reverse=P;for(const f of D.frames.toReversed())reverse=reverse.split(f.after).join(f.before);C("exact reverse derivative",reverse===B);
 const generic=B.slice(0,B.indexOf("\n\n/* Fixed"));C("literal complete generic25151",H(generic).bytes===25151&&eq(H(generic),D.generic_pin)&&P.startsWith(generic));
 C("compiled complete static pin",P.includes("const NEXT_THREE_FIFTEEN_FOUR_STATIC_PIN = "+JSON.stringify(H(T.static))+";"));
 C("actual source literal",P.includes('fixed.source_core === "'+S.source_core+'"'));
 C("all-success exact3/9",P.includes("base.verified_accepted_modules.length === 3 && base.native_stage_count === 9")&&P.includes("all_selected_modules_admitted:valid && accepted.length === 3"));
 C("invalid evidence has zero accepted authority",P.includes("const verifiedNames = valid ? base.verified_accepted_modules : [];")&&P.includes("const accepted = valid ? base.accepted.filter")&&P.includes('status:valid ? base.status : "TRANSCRIPT_VALIDATION_FAILED"'));
 C("source only no original parser invocation",E.original_parser_invocations===0&&E.synthetic_parser_invocations===0&&E.old_suites_reexecuted===0);
 try{new Function("module","exports",P);C("declaration-only JavaScript syntax",true);}catch(e){C("declaration-only JavaScript syntax",false);}
 return {passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={checkParserSource};
