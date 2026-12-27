(() => {
 const H=eval(load("H_code")),P=eval(load("parser_code")),f=load("native644_files"),old=load("native644_predecessor_files"),p=load("native644_plan"),core=JSON.parse(f["core674.json"]),prior=JSON.parse(old["core673.json"]),closure=JSON.parse(f["accepted341_closure.json"]),catalog=JSON.parse(f["provider_catalog.json"]),root=JSON.parse(load("native644_scope_map").files["accepted341_closure.json"]),audits=JSON.parse(f["audits/native644_qualification_table.json"]);
 const checks=[],check=(name,v)=>{checks.push({name,pass:!!v});if(!v)throw Error(name);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("current core hash",H.id(f["core674.json"]).sha256===p.authority.core_sha256);
 check("674 exact current tuples",core.accepted_count===674&&core.pairs.length===674);
 for(let i=0;i<673;i++)check("old accepted tuple literal:"+String(i+1),same(core.pairs[i],prior.pairs[i]));
 const authority=new Map(core.pairs.map((r,i)=>[r.module,{ordinal:i+1,...r}]));
 const targets=new Map(p.targets.map(t=>[t.module,t])),sourceFacts={};let bodyCount=0,bytes=0,auditCount=0;
 check("exact37 pending targets",targets.size===37&&p.targets.length===37);
 for(const [i,t] of p.targets.entries()){
  const s=f[t.source_file],pin=H.id(s),facts=P.sourceFacts(s);sourceFacts[t.module]={pin,imports:facts.imports,bodies:facts.bodies.length,audits:facts.audits,settings:facts.settings};
  check("position:"+t.module,t.position===i+1);
  check("source full pin:"+t.module,pin.bytes===t.source_bytes&&pin.sha256===t.source_sha256&&pin.git_blob===t.source_git_blob);
  check("direct imports:"+t.module,same(facts.imports,t.direct_imports));
  check("body count:"+t.module,facts.bodies.length===t.theorem_body_count);
  check("strict source options:"+t.module,facts.settings.includes("set_option autoImplicit false")&&facts.settings.includes("set_option maxHeartbeats 4000000"));
  check("unaccepted target:"+t.module,!authority.has(t.module));
  const ar=audits.targets[i];check("complete audit target identity:"+t.module,ar.module===t.module&&same(ar.expected_audits_after,t.expected_audits)&&same(ar.audit_mapping.map(x=>x.selector),facts.audits));
  for(const a of ar.audit_mapping){
    check("public local audit:"+a.qualified_name,!a.declaration_private&&a.declaration_kind==="theorem"&&a.qualified_name===a.declaration_namespace+"."+a.declaration_name);
    check("exact audit header:"+a.qualified_name,s.slice(a.declaration_offset,a.declaration_offset+a.full_header.length)===a.full_header);
    check("audit qualified expected:"+a.qualified_name,t.expected_audits.includes(a.qualified_name));
  }
  const review=t.source_review,rt=f[review.path],rp=H.id(rt);
  check("complete current peer bytes:"+t.module,rp.sha256===review.sha256&&rp.bytes===review.bytes&&rp.git_blob===review.git_blob);
  bodyCount+=facts.bodies.length;bytes+=pin.bytes;auditCount+=facts.audits.length;
 }
 check("361 bodies/224 audits/785327 source bytes",bodyCount===361&&auditCount===224&&bytes===785327);
 const usedT=new Set(),usedA=new Set(),active=new Set();
 function visit(m){
   if(!m.startsWith("P196."))return;
   if(active.has(m))throw Error("import cycle "+m);
   if(usedT.has(m)||usedA.has(m))return;
   const r=targets.get(m)||authority.get(m);check("available dependency:"+m,!!r);
   active.add(m);for(const k of r.direct_imports||r.imports)visit(k);active.delete(m);
   (targets.has(m)?usedT:usedA).add(m);
 }
 visit(p.scope_revision.minimal_goal);
 check("all37 are minimal pending closure",usedT.size===37&&[...targets.keys()].every(m=>usedT.has(m)));
 check("exact341 accepted import closure",usedA.size===341&&closure.pairs.length===341&&closure.pairs.every(r=>usedA.has(r.module)));
 check("Root supplied341 set agrees",root.accepted.length===341&&root.accepted.every(r=>usedA.has(r.module)));
 const emitted=new Set();
 for(const r of closure.pairs){
   const a=authority.get(r.module);check("accepted ordinal:"+r.module,a.ordinal===r.ordinal);
   for(const k of ["module","imports","source_sha256","object_sha256"])check("accepted current "+k+":"+r.module,same(r[k],a[k]));
   check("accepted topological order:"+r.module,r.imports.every(d=>!d.startsWith("P196.")||emitted.has(d)));emitted.add(r.module);
 }
 const priorTargets=new Set();
 for(const t of p.targets){check("pending topological order:"+t.module,t.direct_imports.every(d=>!d.startsWith("P196.")||emitted.has(d)||priorTargets.has(d)));priorTargets.add(t.module);}
 const rows=[...catalog.providers.original643,...catalog.providers.original38],union=new Set(rows.map(r=>r.module));
 check("340+1 disjoint union341",catalog.providers.original643.length===340&&catalog.providers.original38.length===1&&rows.length===341&&union.size===341);
 check("union equals exact closure",closure.pairs.every(r=>union.has(r.module)));
 let proofBytes=0;
 for(const r of rows){
   const a=authority.get(r.module);check("provider current ordinal:"+r.module,a.ordinal===r.ordinal);
   for(const k of ["imports","source_sha256","object_sha256"])check("provider current "+k+":"+r.module,same(r[k],a[k]));
   for(const kind of ["source","object"]){check("provider nested "+kind+":"+r.module,r[kind].sha256===a[kind+"_sha256"]&&r[kind].relative===r.module.replaceAll(".","/")+(kind==="source"?".lean":".olean")&&r[kind].mode==="0444");proofBytes+=r[kind].bytes;}
 }
 check("682 exact proof files and267234216 bytes",rows.length*2===682&&proofBytes===267234216);
 check("runtime total683/827650794",rows.length*2+1===683&&proofBytes+p.runtime.zip_bytes===827650794);
 check("161 only isolated",catalog.providers.original38[0].ordinal===161&&!catalog.providers.original643.some(r=>r.ordinal===161));
 check("154 supplied primary",catalog.providers.original643.some(r=>r.ordinal===154)&&!catalog.providers.original38.some(r=>r.ordinal===154));
 check("core674 never scheduled",!p.targets.some(t=>t.module===core.pairs[673].module));
 check("resources literal",same(p.resources,JSON.parse(old["target_plan.json"]).resources));
 const result={schema:"p196-native644-complete-current-scope-derivation/v1",status:"PASS_STATIC_TEXT_METADATA_ONLY",counts:{targets:37,bodies:bodyCount,audits:auditCount,source_bytes:bytes,accepted_inputs:341,proof_files:682,proof_bytes:proofBytes,runtime_bytes:p.runtime.zip_bytes,opened_bodies:683,total_selected_bytes:827650794},source_facts:sourceFacts,checks,passed:checks.length,failed:[],proof_or_provider_execution:false,prior_pre_reset586_checks:"Earlier unsealed check array was lost; not counted in this fresh result."};
 store("native644_scope_derivation",result);return {passed:checks.length,counts:result.counts};
})
