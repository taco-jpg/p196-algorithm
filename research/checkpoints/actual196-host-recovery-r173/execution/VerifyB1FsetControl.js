function verifyB1Fset(p,H){
 const man=load(p+"B1FsetPreparedManifest"),plan=load(p+"B1FsetPreparedPlan"),old=load(p+"TwoTargetActiveManifest"),oldPlan=load(p+"TwoTargetPreparedPlan"),checks=[];
 const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 check("manifest pin",H(load(p+"B1FsetPreparedManifestText")).git_blob==="0a766186a6438caa52a5d4ac3025edb2d3b281e9");
 check("plan pin",H(load(p+"B1FsetPreparedPlanText")).git_blob==="1ba064652cd3397f2c67815d67805025d9ad2a9b");
 for(const f of["runtime","limits","allowed_axioms","execution_controller","branch","schema","execution_kind"])check("unchanged "+f,JSON.stringify(man[f])===JSON.stringify(old[f]));
 check("provider count",man.providers.length===125&&plan.provider_count===125);check("two selected targets",man.targets.length===2);
 const by=new Map(man.providers.map(r=>[r.module,r])),oldBy=new Map(old.providers.map(r=>[r.module,r]));check("unique modules",by.size===125);
 let matched=0,extra=0,roles=0,raw=0;const newRows=[];
 for(const row of man.providers){
  const prior=oldBy.get(row.module);
  if(prior){check("literal retained provider "+row.module,JSON.stringify(row)===JSON.stringify(prior));matched++;}else{newRows.push(row);extra++;}
  for(const role of["source","object"]){
   const v=plan.raw_files[row[role].git_blob];check("role pin "+row.module+"/"+role,!!v&&JSON.stringify(v.pin)===JSON.stringify(row[role]));
   check("role assignment "+row.module+"/"+role,v?.roles.some(q=>q.module===row.module&&q.role===role));
   if(prior)check("literal recipe "+row.module+"/"+role,JSON.stringify(v)===JSON.stringify(oldPlan.raw_files[row[role].git_blob]));
   roles++;raw+=row[role].bytes;
  }
 }
 check("120 retained and5 additional",matched===120&&extra===5);check("250 roles",roles===250&&Object.keys(plan.raw_files).length===250);
 check("raw byte total",raw===94691999&&plan.maximum_restored_raw_bytes===raw);
 check("raw members bounded",Object.values(plan.raw_files).every(v=>v.pin.bytes<=16*1024*1024));check("archive inventory literal",JSON.stringify(plan.archives)===JSON.stringify(oldPlan.archives));
 check("zero accepted execution",man.accepted_provider_builds===0&&man.accepted_provider_replays===0&&plan.accepted_provider_builds===0&&plan.accepted_provider_replays===0);
 const sources=[load(p+"B1CurrentSource"),load(p+"FsetCurrentSource")],audits=[load(p+"B1CurrentAudit"),load(p+"FsetCurrentAudit")],seen=new Set(),visiting=new Set(),graph=[];
 function walk(n){if(seen.has(n))return;check("acyclic "+n,!visiting.has(n));if(visiting.has(n))return;visiting.add(n);const r=by.get(n);check("resolved "+n,!!r);if(!r)return;for(const dep of r.imports)if(dep.startsWith("P196.")){graph.push([n,dep]);walk(dep);}visiting.delete(n);seen.add(n);}
 let endpoints=0,callers=0;
 for(let i=0;i<2;i++){
  const t=man.targets[i],s=sources[i],a=audits[i];check("selected source "+t.module,JSON.stringify(H(s))===JSON.stringify(t.source));check("selected audit "+t.module,JSON.stringify(H(a))===JSON.stringify(t.audit));check("selected not accepted "+t.module,!by.has(t.module));
  for(const x of s.matchAll(/^import (\S+)$/gm))if(x[1].startsWith("P196.")){graph.push([t.module,x[1]]);walk(x[1]);}
  const parsed=new Map(Array.from(s.matchAll(/^theorem\s+(\w+)(.*?) := by/gms)).map(x=>[x[1],x[2]]));check("complete public set "+t.module,parsed.size===t.endpoints.length);
  for(const e of t.endpoints){
   const short=e.name.split(".").at(-1);check("literal type "+e.name,parsed.get(short)===e.raw_type);check("audit type "+e.name,a.includes("example"+e.raw_type+" :="));
   check("source axiom "+e.name,s.includes("#print axioms "+short)||s.includes("#print axioms "+e.name));
   check("audit axiom "+e.name,a.includes("#print axioms "+e.name)||(a.includes("open "+t.module)&&a.includes("#print axioms "+short)));
   endpoints++;callers+=e.arguments.length;
  }
 }
 check("minimal reachable125",seen.size===125);check("191 provider plus2 selected-source edges",man.providers.reduce((n,r)=>n+r.imports.filter(x=>x.startsWith("P196.")).length,0)===191&&graph.length===193,{provider_edges:191,total_edges:graph.length});
 let updated=load(p+"B1OriginalAudit");
 for(const f of load(p+"B1AuditFormatDelta").frames){check("unique old frame "+f.endpoint,updated.split(f.before).length===2);check("whitespace only "+f.endpoint,f.before.replace(/\s/g,"")===f.after.replace(/\s/g,""));updated=updated.replace(f.before,f.after);}
 check("whole exact audit successor",updated===load(p+"B1CurrentAudit"));check("7 endpoints43callers",endpoints===7&&callers===43,{endpoints,callers});
 return {schema:"p196-root95-distinct-b1-fset-control-review-v1",status:checks.every(x=>x.pass)?"CONTROL_TRANSPORT_AND_AUDIT_FORMAT_PASS_NO_NATIVE_RESULT":"REVIEW_FINDING",prepared:"7f3284b3d7a6bf188806716c77686e0f0de158d7",manifest:H(load(p+"B1FsetPreparedManifestText")),plan:H(load(p+"B1FsetPreparedPlanText")),checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,additional_original_providers:newRows,source_peers:man.targets.map(x=>x.source_api_review),observer_correction:"The first observer required fully qualified #print names. Original B1 audit explicitly opens its exact target namespace and prints all three unqualified endpoints. The corrected observer accepts that actual existing syntax. Its second correction distinguishes191 provider edges from193 edges including the two selected sources. No candidate changed.",qualifications:["Source peers167/0 and424/0 are reused without accepted proof execution.","120 pairs and240 recipes are literal. Five original CP152/153 pairs use their published accepted identities and existing gzip-base64 carriers.","Optional historical locator4e09 supplied no usable tool body; it is not asserted as a newly inspected original artifact.","Raw decoding, runtime verification, compiler, SAME-object checker and imported audit remain the unchanged first-invocation gates."],native_actions:0,accepted_provider_builds:0,accepted_provider_replays:0};
}
