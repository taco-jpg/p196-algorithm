
function checkObserver31(X,H){
 const checks=[],ok=(name,value)=>checks.push({name,pass:!!value}),eq=H.equal;
 const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 const P=X.plan,M=X.manifest,A=X.authority,old=X.parentPlan,S=X.source;
 for(const [name,raw,pin]of [["observer",S,X.sourcePin],["plan",X.planRaw,X.planPin],["manifest",X.manifestRaw,X.manifestPin],["controller",X.controller,P.frozen.controller],["authority",X.authorityRaw,P.frozen.authority],["workflow",X.workflow,P.frozen.workflow]])ok(name+" whole identity",eq(H.textPin(raw),pin));
 ok("Current manifest binding",eq(P.manifest,X.manifestPin)&&eq(A.manifest,X.manifestPin));
 ok("Current selection binding",eq(P.selection,M.selection)&&eq(A.selection,M.selection));
 ok("Current task and paths",[P.task,P.checkpoint_root,P.activation_path,P.workflow_path].every((v,j)=>v===[M.task,M.checkpoint_root,M.activation_path,M.workflow_path][j]));
 ok("Current authority frozen",A.execution_authorized===true);
 let forward=X.parentSource;for(const r of X.inverse.regions){ok("Forward "+r.label,forward.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.start_utf16+r.before.length);}
 let reverse=S;for(const r of [...X.inverse.regions].reverse()){ok("Reverse "+r.label,reverse.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}
 ok("Whole source forward and reverse",forward===S&&reverse===X.parentSource);
 ok("Exactly29 sequential source regions",X.inverse.regions.length===29);
 const before=(s,a)=>s.slice(0,s.indexOf(a)),between=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
 ok("Whole integrity helpers literal",before(S,"async function observeOriginalGuard31")===before(X.parentSource,"async function observeOriginalGuard30"));
 ok("Whole byte JSON stream and audit readers literal",between(S," async function bytes("," const expectedCatalogue=")===between(X.parentSource," async function bytes("," const expectedCatalogue="));
 ok("Whole prior38 omission reader literal",between(S," const expectedCatalogue=",' const act=await json("ACTIVATE.json")')===between(X.parentSource," const expectedCatalogue=",' const act=await json("ACTIVATE.json")'));
 ok("Whole saved47 reader body literal",between(S," const restored=[],ready=new Set();",X.addedBlock)===between(X.parentSource," const restored=[],ready=new Set();"," const savedRestored=[...restored];"));
 const gate=between(X.parentSource," for(const t of P.targets){","\n if(!complete){").replace("/p196-original-guard30-","/p196-original-guard31-").replace("ORIGINAL_GUARD30_SOURCE_BUILD","ORIGINAL_GUARD31_SOURCE_BUILD");
 ok("Whole source type disposition gate literal modulo current path and origin",between(S," for(const t of P.targets){","\n if(!complete){")===gate);
 ok("Whole incomplete preservation branch literal",between(S,"\n if(!complete){",' ok("Batch exact origin/control identities"')===between(X.parentSource,"\n if(!complete){",' ok("Batch exact origin/control identities"'));
 ok("Exact saved30 block",S.includes(X.addedBlock));
 ok("Only two new copied providers",P.adopted_guard30.providers.length===2&&eq(P.adopted_guard30.providers,X.descriptor.providers));
 ok("All inherited reader plans literal",["providers","prior_descriptor","restoration_helper","prior_carrier_catalog","prior_catalogue_metadata","guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","adopted_guard25","adopted_guard26","adopted_guard27","adopted_guard28","saved_affine","saved_affine_snapshot"].every(k=>eq(P[k],old[k])));
 ok("Current scope49 14 89 66",P.counts.restored_qualified_objects===49&&P.targets.length===14&&P.counts.new_public_types===89&&P.counts.total_source_ordered_axioms===66);
 ok("Current exact counts equal manifest",eq(P.counts,M.counts));
 ok("Source bytes213148",P.targets.reduce((s,t)=>s+t.source.bytes,0)===213148);
 ok("Driver bytes78858",P.targets.reduce((s,t)=>s+t.driver.source.bytes,0)===78858);
 ok("89 complete type descriptors",P.targets.reduce((s,t)=>s+t.driver.public_type_count,0)===89);
 ok("66 clean ordered audit names",P.targets.reduce((s,t)=>s+t.ordered_audits.length,0)===66);

 for(let j=0;j<P.targets.length;j++){
  const t=P.targets[j],m=M.build_order[j],d=M.public_type_audits_by_module[m.module],v=H.textPin(canonical(m));
  ok(j+" exact source and imports",t.index===j&&t.module===m.module&&eq(t.source,m.source)&&eq(t.imports,m.imports));
  ok(j+" complete consumed target digest",eq(t.whole_target_digest,{sha256:v.sha256,bytes:v.bytes}));
  ok(j+" exact complete driver",eq(t.driver,d)&&eq(d,m.public_type_audit));
  ok(j+" exact source audit order",eq(t.ordered_audits,m.audits)&&eq(t.literal_ordered_audits,m.literal_ordered_audits));
  ok(j+" source and driver name-only audit arrays",[t.ordered_audits,t.literal_ordered_audits,t.driver.audits,t.driver.literal_ordered_audits].every(a=>Array.isArray(a)&&a.every(x=>typeof x==="string")));
  ok(j+" current source peer and API",eq(t.source_api,m.author_api)&&eq(t.closed_source_peer,m.independent_peer));
  ok(j+" exact emitted source/type/object paths",t.source_path==="source_"+j+"/SOURCE.lean.txt"&&t.source_object_path==="source_"+j+"/"+t.module.split(".").pop()+".olean"&&t.type_folder==="source_"+j+"_public_types");
 }
 ok("Latest945 context",eq(P.current_consumption_context,M.current_consumption_context)&&P.current_inputs_verified.excluded_source_count===945);
 ok("Exact actual30 authority",eq(P.guard30_consumption_snapshot,M.guard30_consumption_snapshot)&&eq(P.guard30_consumption_snapshot,X.descriptor.authorities));
 ok("Exact two-copy expected result",eq(P.adopted_guard30.expected_result,X.expectedAddedResult));
 for(let j=0;j<2;j++){
  const p=P.adopted_guard30.providers[j],r=P.adopted_guard30.expected_records[j];
  ok(j+" admitted30 exact source/object/type scope",p.index===47+j&&p.original_index===j&&p.public_type_count===[9,6][j]&&p.ordered_audits.length===[4,5][j]&&eq(p.source,r.source)&&eq(p.object,r.object)&&eq(p.driver,r.original_driver));
  ok(j+" admitted30 complete qualification locator",eq(r.original_qualification_locator,{document:p.qualification.document,path:p.qualification.path})&&eq(r.original_qualification_digest,p.qualification.whole_row_digest));
  ok(j+" admitted30 full emitted object",eq(P.adopted_guard30.retained[j],{path:p.retained_path,pin:p.object})&&!P.providers.some(x=>x.transport.retained_path===p.retained_path));
  ok(j+" ten exact original evidence files",Object.keys(p.evidence).length===10&&Object.entries(p.evidence).every(([name,pin])=>eq(P.adopted_guard30.evidence[j][name],{path:"adopted_guard30_evidence/source_"+j+"/"+name+".original",pin})));
  ok(j+" zero new provider credit and invocation",r.new_full_public_type_credit===0&&r.source_compiler_invocations===0&&r.provider_compiler_invocations===0&&r.imported_type_audit_invocations===0);
 }
 ok("New two object bytes536560",P.adopted_guard30.providers.reduce((s,p)=>s+p.object.bytes,0)===536560);
 ok("Old38 omission unchanged",P.providers.length===38&&P.omission_contract.allowed_payloads===38&&P.omission_contract.payload_bytes===20377817&&P.omission_contract.additional_saved_object_count===11&&P.omission_contract.additional_saved_object_bytes===5111344);
 ok("New original30 evidence emitted document set",eq(Object.keys(P.adopted_guard30.authorities),["adoption","custody","inventory","batch","cache","runtime"]));
 const pyStart=X.controller.indexOf('save(OUT/"INPUTS_VERIFIED.json",')+'save(OUT/"INPUTS_VERIFIED.json",'.length,pyEnd=X.controller.indexOf(')\n    return m',pyStart);
 const emitted=JSON.parse(X.controller.slice(pyStart,pyEnd).replace(/m\["([^"]+)"\]/g,(_,key)=>JSON.stringify(M[key])));
 const marker=' eq("Actual current input verification",iv,',jsStart=S.indexOf(marker)+marker.length,jsEnd=S.indexOf(');',jsStart);
 const expected=Function("m","P","return("+S.slice(jsStart,jsEnd)+");")(M,P);
 ok("Whole current input verification equals native output",eq(emitted,expected));
 ok("Current input41 fields",Object.keys(emitted).length===41);
 ok("Input schema current31",X.schema.input.schema==="P196_GUARD31_ORIGINAL_RESULT_INPUT_V1"&&eq(X.schema.expected_plan,X.planPin));
 ok("Output schema current31",X.schema.output.schema==="P196_GUARD31_RESULT_OBSERVER_REPORT_V1");
 ok("Focused eight cases pass",X.results.case_count===8&&X.results.passed===8&&X.results.failed===0);
 return{schema:"P196_GUARD31_OBSERVER_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{javascript_text_checks:1,actual_observer_calls:0,source_provider_type_or_endpoint:0}};
}
