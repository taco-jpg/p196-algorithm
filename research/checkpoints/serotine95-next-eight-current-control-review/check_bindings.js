function checkBindings(x,H){
const rows=[],add=(name,ok)=>rows.push({name,passed:!!ok});
const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}",eq=(a,b)=>canon(a)===canon(b);
const g=x.globals,c=x.contract,prefix=x.prefix;
add("current binding authentic executable parent",x.bindingActual.parents.length===1&&x.bindingActual.parents[0].sha===x.runtimeActual.sha&&c.reviewed_commit===x.runtimeActual.sha&&!c.source_identity_binding_pending);
add("only3 contract field changes",eq(Object.keys(c).filter(k=>!eq(c[k],x.originalContract[k])).sort(),["review_requirements","reviewed_commit","source_identity_binding_pending"])&&eq(Object.keys(c),Object.keys(x.originalContract)));
add("fixed8 full11 native24 old114",c.new_module_count===8&&c.new_endpoint_count===11&&c.old_module_count===114&&c.new_native_stages===24&&c.legacy_module_count===6&&c.legacy_graft_count===111);
add("target modules and endpoints exact",eq(g.EXPECTED_MODULES,x.scope.targets.map(t=>t.module))&&eq(g.EXPECTED_ENDPOINTS,x.scope.targets.flatMap(t=>t.endpoints)));
add("122 unique modules",new Set([...g.EXPECTED_OLD_MODULES,...g.EXPECTED_MODULES]).size===122&&g.EXPECTED_MODULES.length===8&&g.EXPECTED_OLD_MODULES.length===114);
for(const [n,k]of [[104,"EXPECTED_BASE104_MODULES"],[110,"EXPECTED_UNION110_MODULES"],[111,"EXPECTED_UNION111_MODULES"],[114,"EXPECTED_OLD_MODULES"]])add("exact union"+n,eq(g[k],x.unions[n].order)&&g[k].length===n);
add("104 base91+received3 prefix",eq(g.EXPECTED_BASE104_MODULES.slice(0,94),[...g.EXPECTED_BASE_MODULES,...g.EXPECTED_EXTRA_MODULES])&&g.EXPECTED_BASE_MODULES.length===91&&g.EXPECTED_EXTRA_MODULES.length===3);
for(const [a,b,newKey,n]of [["EXPECTED_BASE104_MODULES","EXPECTED_UNION110_MODULES","EXPECTED_HISTORY6_MODULES",6],["EXPECTED_UNION110_MODULES","EXPECTED_UNION111_MODULES","EXPECTED_RECEIVED174_MODULES",1],["EXPECTED_UNION111_MODULES","EXPECTED_OLD_MODULES","EXPECTED_HISTORY3_MODULES",3]])add("exact appended "+newKey,eq(g[b],[...g[a],...g[newKey]])&&g[newKey].length===n);
const available=new Set(g.EXPECTED_OLD_MODULES);for(const t of x.scope.targets){add("imports available "+t.module,t.imports.every(m=>m==="Std"||available.has(m))&&!available.has(t.module));available.add(t.module);}
add("runtime targets equal scope",eq(x.scope.targets,x.runtimeTargets.targets));
add("full inventory8/full11",x.fullTypes.new_module_count===8&&x.fullTypes.new_endpoint_count===11&&eq(x.fullTypes.modules.map(m=>m.module),g.EXPECTED_MODULES)&&eq(x.fullTypes.modules.flatMap(m=>m.endpoints),g.EXPECTED_ENDPOINTS));
for(let i=0;i<8;i++){const t=x.scope.targets[i],f=x.fullTypes.modules[i];add("complete argument maps "+t.module,eq(t.argument_order,f.argument_order)&&eq(t.explicit_argument_counts,f.explicit_argument_counts)&&eq(t.endpoints,f.endpoints));}
const e=x.bindFunction,roles=JSON.parse(e.slice(e.indexOf("    expected=")+13,e.indexOf("\n    for role,name")));
add("exact48 role set",Object.keys(roles).length===48&&eq(Object.keys(roles).sort(),Object.keys(c.roles).sort()));
for(const[r,n]of Object.entries(roles)){const p=c.roles[r],a=x.rolePaths[r];add("actual Git role "+r,p.path===prefix+"/"+n&&a.path===p.path&&a.leaf?.mode==="100644"&&a.leaf?.type==="blob"&&a.leaf?.sha===p.git_blob&&a.leaf?.size===p.bytes);}
add("45 input pins exact role complement",Object.keys(g.INPUT_PINS).length===45&&eq(Object.keys(g.INPUT_PINS).sort(),Object.values(roles).filter(n=>!["prepare_next_history_gate.py","original_provider.py","research-serotine95-next-history.yml.txt"].includes(n)).sort()));
for(const[n,p]of Object.entries(g.INPUT_PINS)){const r=c.roles[Object.keys(roles).find(k=>roles[k]===n)];add("input pin "+n,eq(p,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));}
add("exact five freeze fields",eq(c.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
add("two documentary modifications only",eq(x.bindingDelta.filter(d=>d.before).map(d=>d.path).sort(),[prefix+"/CONTROL_REVIEW_CONTRACT.json",prefix+"/READINESS.json"].sort()));
add("documentary binding preserves all executable inputs",x.bindingDelta.every(d=>!g.EXECUTABLE_INPUT_FILES.some(n=>d.path===prefix+"/"+n)));
add("four missing collection files supplied",["AUTHOR_CHECKS.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","CHECKPOINT.md"].every(n=>x.bindingDelta.some(d=>d.path===prefix+"/"+n&&!d.before&&d.after?.type==="blob")));
add("cache346/57/36 without original acquisition",x.cacheBinding.address_count===346&&x.cacheBinding.original_api_commit_count===57&&x.cacheBinding.opaque_member_count===36&&x.cacheBinding.historical_git_fetches===0&&x.cacheBinding.original_endpoint_requests===0);
for(const[n,s]of Object.entries(x.currentBodies)){const p=c.roles[Object.keys(roles).find(k=>roles[k]===n)];add("whole body "+n,eq(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
return{schema:"p196-root95-next-eight-current-bindings-review-v1",status:rows.every(r=>r.passed)?"PASS":"FAIL",checks_passed:rows.filter(r=>r.passed).length,checks_failed:rows.filter(r=>!r.passed).length,checks:rows,original_endpoint_requests:0,native_processes:0,qualification:"Ordinary Git source/metadata checks; no Python or Lean execution."};}
