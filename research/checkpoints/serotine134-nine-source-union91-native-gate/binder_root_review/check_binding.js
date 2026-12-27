
function reviewBinding(input,H){
 const checks=[],check=(name,passed)=>checks.push({name,passed:!!passed});
 const base=JSON.parse(input.core_contract),bound=JSON.parse(input.bound_contract);
 const expected=JSON.parse(input.core_contract);expected.reviewed_commit=input.core.sha;expected.source_identity_binding_pending=false;
 check("bound contract has exactly the actual core identity and pending-flag changes",JSON.stringify(bound)===JSON.stringify(expected));
 const ready=JSON.parse(input.core_readiness),expectedReady={...ready,source_core:input.core.sha,source_identity_binding_pending:false};
 check("readiness has exactly the same actual two-field binding",JSON.stringify(JSON.parse(input.bound_readiness))===JSON.stringify(expectedReady));
 check("binding sole parent is exact source core",input.bound.parents.length===1&&input.bound.parents[0].sha===input.core.sha);
 const mods=input.delta.filter(x=>x.before),adds=input.delta.filter(x=>!x.before);
 check("actual binding delta contains two modifications and eight additions",input.delta.length===10&&mods.length===2&&adds.length===8);
 check("only contract and readiness modified",mods.every(x=>[input.prefix+"/CONTROL_REVIEW_CONTRACT.json",input.prefix+"/READINESS.json"].includes(x.path)));
 check("only eight documentary bindings added",adds.every(x=>x.path.startsWith(input.prefix+"/binder_revision/")&&x.after?.type==="blob"&&x.after?.mode==="100644"));
 for(const [name,oldText,newText] of [["CONTROL_REVIEW_CONTRACT.json",input.core_contract,input.bound_contract],["READINESS.json",input.core_readiness,input.bound_readiness]]){
  const row=mods.find(x=>x.path===input.prefix+"/"+name),a=H(oldText),b=H(newText);
  check("actual complete pre/post text pins "+name,row?.before?.sha===a.git_blob&&row?.before?.size===a.bytes&&row?.after?.sha===b.git_blob&&row?.after?.size===b.bytes);
 }
 check("source, audit, current runtime, cache and workflow bytes preserved by exact actual delta",mods.every(x=>[input.prefix+"/CONTROL_REVIEW_CONTRACT.json",input.prefix+"/READINESS.json"].includes(x.path))&&adds.every(x=>x.path.startsWith(input.prefix+"/binder_revision/")));
 check("fresh distinct root and peer controls still required",bound.controls_required.join(",")==="root,independent"&&bound.distinct_reviewer_strings_required===true&&bound.current_approval===null);
 return {schema:"p196-nine-current-binder-root-binding-checks-v1",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks};
}
