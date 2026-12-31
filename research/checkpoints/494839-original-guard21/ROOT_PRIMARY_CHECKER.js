function rootGuard21PreFreeze(I,H){
 const checks=[],stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(stable(a))===JSON.stringify(stable(b))}),ok=(name,p)=>checks.push({name,pass:!!p});
 for(const [key,before,after] of [["controller",I.old_controller,I.controller],["workflow",I.old_workflow,I.workflow]]){
  const iv=I[key+"_inverse"];eq(key+" original complete text",iv.before_source,before);eq(key+" current complete text",iv.after_source,after);let s=before;
  for(const o of iv.operations){eq(key+" forward segment "+o.name,s.slice(o.offset,o.offset+o.before.length),o.before);s=s.slice(0,o.offset)+o.after+s.slice(o.offset+o.before.length);}
  eq(key+" whole forward",s,after);
  for(const o of [...iv.operations].reverse()){eq(key+" reverse segment "+o.name,s.slice(o.offset,o.offset+o.after.length),o.after);s=s.slice(0,o.offset)+o.before+s.slice(o.offset+o.after.length);}
  eq(key+" whole reverse",s,before);
 }
 const fn=(s,n)=>{const start=s.indexOf("\ndef "+n+"(");if(start<0)throw Error(n);const end=s.indexOf("\ndef ",start+2);return s.slice(start,end<0?s.indexOf('\nif __name__',start):end);};
 for(const x of I.old_controller.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)){const n=x[1];if(!["validate_inputs","restore_guard19_cache","finalize_prior_cloud_inventory","main","activation_guard"].includes(n)&&I.controller.includes("\ndef "+n+"("))eq("Literal inherited function "+n,fn(I.old_controller,n),fn(I.controller,n));}
 const activationEdit=I.controller_inverse.operations.find(x=>x.name==="Current activation file path only");eq("Activation guard literal except current saved-file path",fn(I.old_controller,"activation_guard").replace(activationEdit.before,activationEdit.after),fn(I.controller,"activation_guard"));
 const m=I.manifest,a=I.authority,b=I.bundle,nr=I.nonreentry,d=I.descriptor;
 for(const [key,raw] of Object.entries(I.raws))eq("Interface exact "+key,H.textPin(raw),I.interface[key]);
 eq("Authority counts",a.counts,m.counts);eq("Interface counts",I.interface.counts,m.counts);
 ok("Exact24 copied providers",d.rows.length===24&&d.counts.native===22&&d.counts.external_original===2&&d.counts.object_bytes===29846296);
 ok("Four fixed fresh targets",m.build_order.length===4&&b.rows.length===4);
 eq("Exact selection identity",m.selection,H.textPin(I.raws.selection));
 eq("All six actual20 consumed identities",nr.entered_guard20.map(x=>x.source.git_blob),I.adoption.consumed.map(x=>x.source.git_blob));
 ok("921 unique excluded identities",nr.count===921&&nr.excluded_source_ids.length===921&&new Set(nr.excluded_source_ids).size===921);
 const clean=s=>s.replace(/^#print axioms /,"");
 for(const t of m.build_order){
  const r=b.rows.find(x=>x.module===t.module),audit=m.public_type_audits_by_module[t.module],pos=m.build_order.indexOf(t);
  eq(t.module+" exact source",H.textPin(r.full_source),t.source);eq(t.module+" exact driver",H.textPin(r.full_driver),audit.source);eq(t.module+" whole driver descriptor",r.driver,audit);
  ok(t.module+" fresh identity",!nr.excluded_source_ids.includes(t.source.git_blob));
  eq(t.module+" full source imports",[...r.full_source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports);
  eq(t.module+" literal source audit sequence",[...r.full_source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.literal_ordered_audits.map(clean));
  eq(t.module+" exact imported audit sequence",[...r.full_driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),audit.audits);
  eq(t.module+" complete public count",t.public_type_count,audit.public_type_count);
  ok(t.module+" no proof escapes",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(r.full_source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  for(const dep of t.imports)ok(t.module+" preceding exact dependency "+dep,d.rows.some(x=>x.module===dep)||m.build_order.slice(0,pos).some(x=>x.module===dep)||["Std","Lean"].includes(dep));
 }
 eq("Exact restored object bytes",d.rows.reduce((s,x)=>s+x.object.bytes,0),29846296);
 eq("Exact fresh source bytes",b.rows.reduce((s,x)=>s+x.source.bytes,0),30192);
 eq("Exact fresh driver bytes",b.rows.reduce((s,x)=>s+x.driver.source.bytes,0),14762);
 eq("26 complete public types",m.build_order.reduce((s,x)=>s+x.public_type_count,0),26);
 eq("18 ordered source audits",m.build_order.reduce((s,x)=>s+x.audits.length,0),18);
 eq("Unchanged resource limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 eq("Unchanged official runtime",I.interface.runtime,I.old_runtime);
 ok("No activated preparation",a.status==="DISABLED_PREPARATION"&&a.execution_authorized===false&&I.controller.includes('PLAN_STATUS="DISABLED_PREPARATION"'));
 return{schema:"P196_GUARD21_ROOT_PRE_FREEZE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,native_execution:0};
}