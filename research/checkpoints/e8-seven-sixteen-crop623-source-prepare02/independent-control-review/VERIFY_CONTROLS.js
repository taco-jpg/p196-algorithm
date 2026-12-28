function verifyLeading716ControlsIndependent(input,H,G){
 const I=input.reproduction,T=I.texts,J=k=>JSON.parse(T[k]),cache=new Map(),pin=t=>{if(!cache.has(t))cache.set(t,G.textPin(t));return cache.get(t);};
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),checks=[];
 const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const inv=J("inverse"),api=J("control_api"),ha=J("helper_api"),p=input.packet,h=input.handoff;
 function transitions(label,before,after,family){
  check(label+" original identity",eq(pin(before),family.before));check(label+" current identity",eq(pin(after),family.after));
  let f=before;
  for(const [i,g]of family.groups.entries()){
   check(label+" group old full pin "+i,eq(pin(f),g.before_text));
   let occurrences=[],at=0;while((at=f.indexOf(g.before,at))>=0){occurrences.push(at);at+=g.before.length;}
   check(label+" complete exact old regions "+i,occurrences.length===g.regions.length&&occurrences.every((x,k)=>g.regions[k].start===x&&g.regions[k].end===x+g.before.length));
   let shift=0;
   for(const r of g.regions){check(label+" exact shifted region "+i+":"+r.start,r.new_start===r.start+shift&&r.new_end===r.new_start+g.after.length);shift+=g.after.length-g.before.length;}
   f=f.split(g.before).join(g.after);check(label+" group new full pin "+i,eq(pin(f),g.after_text));
  }
  check(label+" whole forward bytes",f===after);
  let r=after;
  for(const [i,g]of family.groups.slice().reverse().entries()){
   check(label+" reverse exact new spans "+i,g.regions.every(x=>r.slice(x.new_start,x.new_end)===g.after));
   for(const x of g.regions.slice().reverse())r=r.slice(0,x.new_start)+g.before+r.slice(x.new_end);
   check(label+" reverse exact old full pin "+i,eq(pin(r),g.before_text));
  }
  check(label+" whole reverse bytes",r===before);
 }
 transitions("driver",T.baseline_driver,T.driver,inv.driver);
 transitions("workflow",T.baseline_workflow,T.workflow,inv.workflow);
 check("exact text group counts",inv.driver.groups.length===23&&inv.driver.groups.reduce((n,g)=>n+g.regions.length,0)===23&&inv.workflow.groups.length===8&&inv.workflow.groups.reduce((n,g)=>n+g.regions.length,0)===60);
 const jsonNames=[["outer_plan","baseline_outer","outer_plan",5],["static_inputs","baseline_static","static_inputs",5],["source_descriptor","baseline_descriptor","closed_source_descriptor",12],["proof_plan","baseline_plan","proof_plan",4],["contract","baseline_contract","contract",16]];
 for(const[label,oldKey,newKey,count]of jsonNames){
  const family=inv.json_families.find(x=>x.label===label),old=J(oldKey),fresh=J(newKey);
  check(label+" exact JSON family",!!family&&family.groups.length===count&&eq(family.old_pin,pin(T[oldKey]))&&eq(family.new_pin,pin(T[newKey])));
  if(!family)continue;
  function apply(origin,reverse){const x=JSON.parse(JSON.stringify(origin));for(const g of family.groups){const present=reverse?g.new_present:g.old_present,value=reverse?g.after:g.before;check(label+" exact root precondition "+reverse+":"+g.key,Object.hasOwn(x,g.key)===present&&(!present||eq(x[g.key],value)));const nextPresent=reverse?g.old_present:g.new_present;if(nextPresent)x[g.key]=reverse?g.before:g.after;else delete x[g.key];}const names=reverse?family.old_keys:family.new_keys;check(label+" exact root key membership "+reverse,eq(Object.keys(x).sort(),names.slice().sort()));return JSON.stringify(Object.fromEntries(names.map(k=>[k,x[k]])),null,2)+"\n";}
  check(label+" whole JSON forward",apply(old,false)===T[newKey]);check(label+" whole JSON reverse",apply(fresh,true)===T[oldKey]);
 }
 const changed=[];
 for(const f of api.functions){
  for(const [side,text]of[["baseline",T.baseline_driver],["current",T.driver]]){
   const s=f[side];check(side+" exact declaration "+f.name,text.slice(s.start_utf16,s.end_utf16)===s.body&&eq(pin(s.body),s.pin));
   check(side+" exact header "+f.name,text.slice(s.start_utf16,s.header_end_utf16)===s.header&&eq(pin(s.header),s.header_pin));
   check(side+" header containment "+f.name,s.start_utf16<=s.header_end_utf16&&s.header_end_utf16<=s.end_utf16&&s.body.startsWith(s.header)&&s.header.trimEnd().endsWith(":"));
  }
  check("signature preserved "+f.name,f.baseline.header===f.current.header&&f.header_unchanged===true);
  check("whole body classification "+f.name,f.whole_unchanged===(f.baseline.body===f.current.body));if(!f.whole_unchanged)changed.push(f.name);
 }
 check("exact four changed functions",eq(changed,["validate_static","build_actual_specification","validate_primitive_plan","prepare"]));
 check("complete42 top-level function coverage",api.functions.length===42&&eq([...T.driver.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)].map(x=>x[1]),api.functions.map(x=>x.name)));
 for(const [side,text]of[["baseline",T.baseline_driver],["current",T.driver]]){
  check(side+" exact prefix",text.startsWith(api.prefixes[side].text)&&eq(pin(api.prefixes[side].text),api.prefixes[side].pin));
  check(side+" exact footer",text.endsWith(api.footers[side].text)&&eq(pin(api.footers[side].text),api.footers[side].pin));
  check(side+" complete driver reconstruction",api.prefixes[side].text+api.functions.map(x=>x[side].body).join("")+api.footers[side].text===text);
 }
 for(const helper of ha.files){
  const text=T[helper.text_key];check("unchanged complete helper "+helper.path,eq(pin(text),helper.pin)&&helper.whole_source_unchanged===true);
  check("complete helper reconstruction "+helper.path,helper.prefix+helper.declarations.map(x=>x.complete_definition).join("")+helper.footer===text);
  check("complete helper prefix/footer pins "+helper.path,eq(pin(helper.prefix),helper.prefix_pin)&&eq(pin(helper.footer),helper.footer_pin));
  for(const d of helper.declarations){
   check("helper definition "+helper.path+":"+d.name,text.slice(d.start_utf16,d.end_utf16)===d.complete_definition&&eq(pin(d.complete_definition),d.definition_pin));
   check("helper header "+helper.path+":"+d.name,text.slice(d.start_utf16,d.header_end_utf16)===d.header&&eq(pin(d.header),d.header_pin));
   check("helper header containment "+helper.path+":"+d.name,d.start_utf16<=d.header_end_utf16&&d.header_end_utf16<=d.end_utf16&&d.complete_definition.startsWith(d.header)&&d.header.trimEnd().endsWith(":"));
  }
 }
 check("nine whole unchanged helpers and239 declarations",ha.files.length===9&&ha.files.reduce((n,x)=>n+x.declarations.length,0)===239);
 const outer=J("outer_plan"),oldOuter=J("baseline_outer"),plan=J("proof_plan"),oldPlan=J("baseline_plan"),required=J("complete101_binding"),actual=J("actual_map"),original=J("original622_authority"),descriptor=J("closed_source_descriptor"),sourceAPI=J("source_api"),adapter=J("source_packet"),review=J("source_review"),sourceCustody=J("source_custody"),deps=J("source_dependencies");
 for(const k of["helpers","artifacts","source","original_intake","accepted_input","limits"])check("unchanged outer runtime field "+k,eq(outer[k],oldOuter[k]));
 check("one new target only",eq(plan.target_order,[h.source_module])&&eq(Object.keys(plan.modules),[h.source_module])&&!Object.hasOwn(actual,h.source_module));
 check("one target two exact endpoints",eq(plan.modules[h.source_module].endpoints,h.public_endpoints)&&eq(descriptor.target_order,[h.source_module])&&descriptor.targets.length===1);
 check("complete new source binding",eq(pin(T.current_source),h.source)&&eq(sourceAPI.source,h.source)&&eq(adapter.target.source,h.source)&&eq(review.current_source,h.source));
 check("unchanged reviewed mathematical source",h.source.git_blob==="33ef4d12451c2064fc0b31e7c9c15c88109afb9d"&&T.driver.includes(h.source.sha256)&&plan.modules[h.source_module].sha256===h.source.sha256);
 check("exact current source genuine schema",review.schema==="p196.e8-leading716-source02-genuine-review.v1"&&review.status==="PASS_SOURCE_REPAIR_UNCOMPILED"&&review.independent_pass_count===1397&&review.independent_fail_count===0);
 check("exact source authority chain",eq(adapter.current_review,pin(T.source_review))&&eq(descriptor.current_source_review,pin(T.source_review))&&eq(descriptor.current_source_custody,pin(T.source_custody))&&eq(adapter.current_custody,pin(T.source_custody)));
 check("source-only state remains explicit",review.source02_native_acceptance===null&&descriptor.actual_source_freeze===null&&descriptor.native_result===null&&sourceCustody.source02_emitted_freeze===null&&sourceCustody.source02_native_acceptance===null);
 check("actual accepted623 no union",Object.keys(actual).length===623&&Object.keys(original).length===622&&required.count===101&&required.original_record_count===100&&required.accepted_crop_count===1&&required.canonical_map_created===false);
 for(const[n,v]of Object.entries(original))check("original622 complete record "+n,eq(v,actual[n]));
 for(const[n,v]of Object.entries(required.records)){check("required101 complete record "+n,eq(v,actual[n])&&eq(v,deps.records[n]));check("required101 transitive imports "+n,v.imports.every(x=>!x.startsWith("P196.")||Object.hasOwn(required.records,x)));}
 check("exact accepted input agreement",eq(required.input,outer.accepted_input)&&eq(plan.native_input,outer.accepted_input)&&eq(h.accepted_input.identity,outer.accepted_input));
 for(const k of["runtime","limits","support_files"])check("historical proof-plan field "+k,k==="support_files"?Object.entries(oldPlan[k]).every(([n,v])=>eq(v,plan[k][n])):eq(oldPlan[k],plan[k]));
 const origin=J("original_local_plan");check("all465 original evidence dictionaries exact",Object.keys(origin.evidence).length===465&&Object.entries(origin.evidence).every(([n,v])=>eq(v,plan.evidence[n])));check("all21 original support dictionaries exact",Object.keys(origin.support_files).length===21&&Object.entries(origin.support_files).every(([n,v])=>eq(v,plan.support_files[n])));
 const limits={address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260};check("unchanged exact resource limits",eq(outer.limits,limits)&&eq(p.limits,limits)&&eq(J("contract").limits,limits));
 const common=api.functions.find(x=>x.name==="common");check("original attempt and push/job guards unchanged",common.whole_unchanged&&common.current.body.includes('GITHUB_RUN_ATTEMPT") == "1"')&&common.current.body.includes('GITHUB_EVENT_NAME") == "push"')&&common.current.body.includes('GITHUB_JOB") == "two-primitive-source-prepare"'));
 check("workflow exact current branch/path/digest",T.workflow.includes("branches: ["+h.intended_branch+"]")&&T.workflow.includes(h.workflow_path)&&T.workflow.includes(pin(T.outer_plan).sha256)&&T.workflow.includes("cancel-in-progress: false")&&T.workflow.includes("sparse-checkout-cone-mode: false"));
 check("actual old executed source preparation",input.baseline.baseline_execution.commit==="f36726598b6234ed9c8feb7f0e15b139a1769319"&&input.baseline.baseline_execution.run===52214056762&&input.baseline.baseline_execution.job===161464425529&&J("baseline_admission").source_preparation.head===input.baseline.baseline_execution.commit);
 check("future emitted identities null",Object.values(h.future_actuals).every(x=>x===null));
 check("review no protected acquisition or invocation",h.scope_boundaries.original_acquisitions===0&&h.scope_boundaries.opaque_body_reads===0&&h.scope_boundaries.compiler_calls===0&&h.scope_boundaries.ref_writes===0);
 return{schema:"p196.leading716-preparation02.independent-controls.v1",status:checks.every(x=>x.pass)?"PASS_INDEPENDENT_CONTROLS":"BLOCKED",candidate:h.selected_candidate,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}
