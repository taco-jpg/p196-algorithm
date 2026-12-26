function deriveNativeClosure(input,H){
 const checks=[],check=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const accepted=new Map(input.core.pairs.map((p,i)=>[p.module,{...p,ordinal:i+1}]));
 check("core/catalog-count",input.core.accepted_count===input.core.pairs.length);
 check("core/module-identities-unique",accepted.size===input.core.pairs.length);
 const targets=input.targets,byNew=new Map(targets.map((t,i)=>[t.module,{...t,order:i}]));
 check("targets/module-identities-unique",byNew.size===targets.length);
 const actualImports=new Map(),actualAudits=new Map();
 for(const t of targets){
  const parsed=H.inspectLeanSource(t.source);
  actualImports.set(t.module,parsed.imports);actualAudits.set(t.module,parsed.audits);
  check("target/not-currently-accepted/"+t.module,!accepted.has(t.module));
  check("target/exact-source/"+t.module,H.sha256(t.source)===t.source_sha256&&H.utf8(t.source).length===t.source_bytes&&(!t.source_git_blob||H.gitBlobOfText(t.source)===t.source_git_blob));
  check("target/exact-imports/"+t.module,JSON.stringify(parsed.imports)===JSON.stringify(t.imports));
  check("target/exact-public-audit-list/"+t.module,JSON.stringify(parsed.audits)===JSON.stringify(t.audits));
  check("target/audits-unique/"+t.module,new Set(parsed.audits).size===parsed.audits.length);
 }
 const acceptedClosure=new Set(),newClosure=new Set(),externalImports=new Set(),missing=[],cycles=[];
 const active=[],done=new Set();
 function visit(module,from){
  if(!module.startsWith("P196.")){externalImports.add(module);return;}
  if(active.includes(module)){cycles.push([...active,module]);return;}
  if(done.has(module))return;
  const n=byNew.get(module),a=accepted.get(module);
  if(!n&&!a){missing.push({module,from});return;}
  active.push(module);
  if(n){newClosure.add(module);for(const dep of actualImports.get(module))visit(dep,module);}
  else{acceptedClosure.add(module);for(const dep of a.imports)visit(dep,module);}
  active.pop();done.add(module);
 }
 for(const t of targets)visit(t.module,null);
 check("closure/all-project-imports-resolved",missing.length===0,missing);
 check("closure/acyclic",cycles.length===0,cycles);
 check("closure/only-approved-external-imports",[...externalImports].every(m=>(input.allowed_external_prefixes||["Init","Std","Lean"]).some(p=>m===p||m.startsWith(p+"."))),[...externalImports].sort());
 for(const t of targets)for(const dep of actualImports.get(t.module)){
  const nd=byNew.get(dep);
  if(nd)check("order/new-dependency-before-target/"+t.module+"/"+dep,nd.order<byNew.get(t.module).order);
 }
 const selected=input.selected_accepted_pairs,bySelected=new Map(selected.map(r=>[r.module,r]));
 check("selection/unique-modules",bySelected.size===selected.length);
 const need=[...acceptedClosure].sort(),have=[...bySelected.keys()].sort();
 check("selection/exact-actual-closure",JSON.stringify(need)===JSON.stringify(have),{needed:need.length,selected:have.length,missing:need.filter(x=>!bySelected.has(x)),extra:have.filter(x=>!acceptedClosure.has(x))});
 for(const m of have){
  const a=accepted.get(m),s=bySelected.get(m);
  check("selection/exact-current-tuple/"+m,!!a&&a.source_sha256===s.source_sha256&&a.object_sha256===s.object_sha256&&JSON.stringify(a.imports)===JSON.stringify(s.imports));
 }
 const auditCount=[...actualAudits.values()].reduce((n,a)=>n+a.length,0);
 if(input.claimed_target_count!==undefined)check("counts/targets",targets.length===input.claimed_target_count);
 if(input.claimed_audit_count!==undefined)check("counts/audits",auditCount===input.claimed_audit_count);
 if(input.claimed_accepted_count!==undefined)check("counts/accepted-closure",acceptedClosure.size===input.claimed_accepted_count);
 return{
  schema:"ffba-independent-new-native-import-closure/v1",
  status:checks.every(x=>x.pass)?"PASS_STATIC_METADATA_ONLY":"REVIEW_FAILURE",
  passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,total:checks.length,checks,
  target_count:targets.length,audit_count:auditCount,accepted_count:acceptedClosure.size,
  accepted_modules:need,new_modules:targets.map(t=>t.module),external_imports:[...externalImports].sort(),
  max_accepted_ordinal:need.length?Math.max(...need.map(m=>accepted.get(m).ordinal)):null,
  compiler_calls:0,checker_calls:0,accepted_rebuilds:0,provider_calls:0,original_acquisitions:0,ref_actions:0
 };
}
