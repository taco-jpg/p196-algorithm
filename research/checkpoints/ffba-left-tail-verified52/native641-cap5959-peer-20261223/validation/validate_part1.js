function(F,O,Q,H,P){
const checks=[],c=(n,v)=>checks.push({name:n,pass:Boolean(v)}),eq=(n,a,b)=>c(n,JSON.stringify(a)===JSON.stringify(b)),cache=new Map(),id=t=>{if(!cache.has(t))cache.set(t,H.id(t));return cache.get(t);},pin=(n,t,p)=>{const q=id(t);eq(n+".bytes",q.bytes,p.bytes);eq(n+".sha256",q.sha256,p.sha256);eq(n+".git_blob",q.git_blob,p.git_blob??p.git_blob_computed);},J=p=>JSON.parse(F[p]),K=p=>JSON.parse(O[p]);
const plan=J("target_plan.json"),old=K("target_plan.json"),core=J("core667.json"),closure=J("accepted333_closure.json"),catalog=J("provider_catalog.json");
eq("current_exact_base",plan.base_authority.commit,"44556d6e47bb19d09c5fc9342bb044609b1ead0c");eq("current_exact_base_tree",plan.base_authority.tree,"e4aac75f51a0a76e79f105b176f6763295e75ec4");
eq("current667",core.accepted_count,667);eq("core667_rows",core.pairs.length,667);eq("core667_unique",new Set(core.pairs.map(x=>x.module)).size,667);
eq("core_matches_provider",F["core667.json"],Q["core667.json"]);eq("acceptance_matches_provider",F["adopted_authority/current_native_acceptance.json"],Q["original640_acceptance.json"]);eq("acceptance_same_terminal_copy",F["root_authority/original640_terminal_checkpoint.json"],Q["original640_acceptance.json"]);
eq("closure_matches_root_provider",F["accepted333_closure.json"],Q["root_authority/accepted333_closure.json"]);
eq("target_count",plan.targets.length,26);eq("target_unique",new Set(plan.targets.map(x=>x.module)).size,26);eq("target_order",plan.targets.map(x=>x.module),old.targets.slice(12).map(x=>x.module));
eq("bodies_total",plan.targets.reduce((n,x)=>n+x.theorem_body_count,0),284);eq("audits_total",plan.targets.reduce((n,x)=>n+x.expected_audits.length,0),171);eq("source_bytes_total",plan.targets.reduce((n,x)=>n+x.source_bytes,0),545395);
const sourcePaths=Object.keys(F).filter(x=>/^source\/.*\.lean$/.test(x));eq("source_paths_exact",sourcePaths.sort(),plan.targets.map(x=>x.source_file).sort());
const targetSet=new Set(plan.targets.map(x=>x.module)),known=new Map(core.pairs.map((r,i)=>[r.module,{row:r,ordinal:i+1}])),prior=new Set(),reachable=new Set(),order=[];
const visit=m=>{if(!m.startsWith("P196.")||reachable.has(m))return;c("closure_available."+m,known.has(m));if(!known.has(m))return;reachable.add(m);for(const a of known.get(m).row.imports)visit(a);order.push(m);};
const auditMap=[];
for(let i=0;i<plan.targets.length;i++){
const t=plan.targets[i],s=F[t.source_file],oldT=old.targets[i+12],n="target."+(i+1)+"."+t.module;
pin(n,s,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob});
eq(n+".not_accepted",known.has(t.module),false);eq(n+".imports",Array.from(s.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm),m=>m[1]),t.direct_imports);
eq(n+".body_count",Array.from(s.matchAll(/^(?:(?:private|protected) )?(?:theorem|lemma) ([A-Za-z_][A-Za-z_0-9']*)/gm)).length,t.theorem_body_count);
c(n+".no_admitted_proof",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(s.replace(/^#print axioms .*$/gm,"")));
c(n+".exact_autoImplicit",s.includes("set_option autoImplicit false"));c(n+".exact_4M",s.includes("set_option maxHeartbeats 4000000"));
if(i>0){eq(n+".whole_old_record",t,oldT);eq(n+".literal_source",s,O[oldT.source_file]);}
else {eq(n+".old_expected_names",t.expected_audits,oldT.expected_audits);eq(n+".old_imports",t.direct_imports,oldT.direct_imports);eq(n+".old_body_count",t.theorem_body_count,oldT.theorem_body_count);}
for(const imp of t.direct_imports)if(imp.startsWith("P196.")&&!prior.has(imp)){c(n+".not_future_target."+imp,!targetSet.has(imp));visit(imp);}
prior.add(t.module);
const selectors=Array.from(s.matchAll(/^#print axioms ([^\r\n]+)$/gm),m=>m[1].trim());eq(n+".audit_count",selectors.length,t.expected_audits.length);
const expectedLocal=t.expected_audits.map(a=>a.split(".").pop());eq(n+".audit_local_names",selectors.map(a=>a.split(".").pop()),expectedLocal);
for(let j=0;j<selectors.length;j++){const leaf=expectedLocal[j],d=P.decl(s,leaf);c(n+".audit_public."+leaf,!d.full.startsWith("private "));const full=t.expected_audits[j];const scope=full.slice(0,full.length-leaf.length-1).split(".");c(n+".audit_namespace."+leaf,scope.every(v=>s.includes("namespace "+v)));auditMap.push({module:t.module,selector:selectors[j],constant:full,public:true});}
const peer=F[t.source_review.path];pin(n+".full_source_peer",peer,t.source_review);c(n+".review_native_pending",t.source_review.native_acceptance===false);
}
eq("recursive_closure_count",reachable.size,333);eq("recursive_closure_set",order.slice().sort(),closure.pairs.map(x=>x.module).sort());eq("core_ordinal_closure_order",core.pairs.filter(x=>reachable.has(x.module)).map(x=>x.module),closure.pairs.map(x=>x.module));
eq("closure333_count",closure.pairs.length,333);eq("closure333_unique",new Set(closure.pairs.map(x=>x.module)).size,333);
const emitted=new Set();for(const r of closure.pairs){const x=known.get(r.module);for(const key of ["module","imports","source_sha256","object_sha256"])eq("closure_tuple."+r.module+"."+key,r[key],x?.row[key]);eq("closure_ordinal."+r.module,r.ordinal,x?.ordinal);for(const imp of r.imports)if(imp.startsWith("P196."))c("closure_topological."+r.module+"."+imp,emitted.has(imp));emitted.add(r.module);}
const oldClosure=JSON.parse(O["accepted321_closure.json"]);eq("old321_retained_set",oldClosure.pairs.every(r=>closure.pairs.some(n=>["ordinal","module","imports","source_sha256","object_sha256"].every(k=>JSON.stringify(n[k])===JSON.stringify(r[k])))),true);
const added=closure.pairs.filter(r=>!oldClosure.pairs.some(o=>o.module===r.module));eq("new12_inputs",added.map(r=>known.get(r.module).ordinal).sort((a,b)=>a-b),Array.from({length:12},(_,i)=>656+i));
eq("removed_prefix_modules",old.targets.slice(0,12).map(t=>t.module),added.sort((a,b)=>known.get(a.module).ordinal-known.get(b.module).ordinal).map(x=>x.module));
for(let i=0;i<12;i++){const t=old.targets[i],r=core.pairs[655+i];eq("accepted_prefix_module."+i,t.module,r.module);eq("accepted_prefix_source."+i,t.source_sha256,r.source_sha256);eq("accepted_prefix_imports."+i,t.direct_imports,r.imports);}
eq("literal_audit_suffix",plan.targets.map(t=>t.expected_audits),old.targets.slice(12).map(t=>t.expected_audits));eq("removed64_audits",old.targets.slice(0,12).reduce((n,t)=>n+t.expected_audits.length,0),64);
eq("core_no_new_target",plan.targets.some(t=>known.has(t.module)),false);
for(const [path,p] of Object.entries({ "core667.json":{bytes:id(F["core667.json"]).bytes,sha256:plan.authority.core_sha256,git_blob:plan.authority.core_git_blob},"accepted333_closure.json":{bytes:id(F["accepted333_closure.json"]).bytes,sha256:plan.authority.closure_sha256,git_blob:plan.authority.closure_git_blob}}))pin("plan_authority."+path,F[path],p);
eq("authority_selected333",plan.authority.accepted_pairs,333);eq("catalog_selected333",catalog.union_pairs,333);eq("plan_selected_bytes",plan.provider_catalog.selected_bytes,251339271);
eq("plan_resources_literal",plan.resources,old.resources);eq("plan_no_accepted_calls",plan.acceptance,old.acceptance);
return {checks,auditMap,closure_order:order};
}
