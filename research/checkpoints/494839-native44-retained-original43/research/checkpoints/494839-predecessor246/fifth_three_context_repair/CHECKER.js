function checkFifthDirectContextRepair(input,H){
 const checks=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(id,ok,detail=null){checks.push({id,pass:!!ok,...(detail===null?{}:{detail})});}
 const api=input.api;
 const byModule=new Map(api.whole_sources.map(s=>[s.module,s]));
 for(const s of api.whole_sources){
  ck("whole:"+s.module,eq(H.pin(s.source_text),s.pin));
 }
 for(const group of ["own","called"]){
  for(const r of api[group]){
   const id=group+":"+r.module+":"+r.name,s=byModule.get(r.module),p=r.span;
   ck(id+":source_present",!!s);
   if(!s)continue;
   ck(id+":source_pin",eq(r.source,s.pin));
   ck(id+":source_path",r.source_file===s.path);
   ck(id+":full",s.source_text.slice(p.char_start,p.char_end)===r.full);
   ck(id+":byte_start",H.utf8(s.source_text.slice(0,p.char_start)).length===p.byte_start);
   ck(id+":byte_end",H.utf8(s.source_text.slice(0,p.char_end)).length===p.byte_end);
   ck(id+":join",r.type+r.separator+r.body===r.full);
   ck(id+":full_pin",eq(H.pin(r.full),r.full_pin));
   ck(id+":type_pin",eq(H.pin(r.type),r.type_pin));
   ck(id+":body_pin",eq(H.pin(r.body),r.body_pin));
  }
 }
 for(const s of input.subjects){
  const id=s.key,now=s.subject,old=s.old,inv=s.inverse.value;
  ck(id+":current_pin",eq(H.pin(now.text),now.pin));
  ck(id+":old_pin",eq(H.pin(old.text),old.pin));
  ck(id+":inverse_pin",eq(H.pin(s.inverse.text),s.inverse.pin));
  ck(id+":inverse_original",inv.old_full_source===old.text&&eq(inv.old,old.pin));
  ck(id+":inverse_current",inv.current_full_source===now.text&&eq(inv.current,now.pin));
  let f=old.text;
  for(let i=0;i<inv.edits.length;i++){
   const e=inv.edits[i];
   ck(id+":forward:"+i+":input_pin",eq(H.pin(f),e.before_source));
   ck(id+":forward:"+i+":target",f.slice(e.start,e.start+e.before.length)===e.before);
   f=f.slice(0,e.start)+e.after+f.slice(e.start+e.before.length);
   ck(id+":forward:"+i+":output_pin",eq(H.pin(f),e.after_source));
  }
  ck(id+":forward_whole",f===now.text);
  let r=now.text;
  for(let i=inv.edits.length-1;i>=0;i--){
   const e=inv.edits[i];
   ck(id+":reverse:"+i+":target",r.slice(e.start,e.start+e.after.length)===e.after);
   r=r.slice(0,e.start)+e.before+r.slice(e.start+e.after.length);
  }
  ck(id+":reverse_whole",r===old.text);
  const getLines=(t,re)=>t.split("\n").filter(l=>re.test(l));
  for(const [name,re] of [["imports",/^import /],["options",/^set_option /],["prints",/^#print axioms /],["namespaces",/^(namespace|end|open) /]]){
   ck(id+":"+name,eq(getLines(old.text,re),getLines(now.text,re)));
  }
  const current=api.own.filter(x=>x.module===now.module),prior=s.old_records;
  for(const p of prior){
   const n=current.find(x=>x.name===p.name);
   ck(id+":"+p.name+":retained",!!n);
   ck(id+":"+p.name+":old_source_span",old.text.slice(p.span.char_start,p.span.char_end)===p.full);
   if(!n)continue;
   ck(id+":"+p.name+":type_exact",p.type+p.separator===n.type+n.separator);
   if(p.visibility==="private")ck(id+":"+p.name+":private_body_exact",p.full===n.full);
  }
  const publicNow=current.filter(x=>x.visibility!=="private"),publicOld=prior.filter(x=>x.visibility!=="private");
  ck(id+":public_names_exact",eq(publicNow.map(x=>x.name),publicOld.map(x=>x.name)));
  ck(id+":arithmetic_outside_actual",!now.text.slice(now.text.indexOf("\ntheorem ")).includes("omega"));
  ck(id+":new_helpers_private",current.filter(x=>!prior.some(y=>x.name===y.name)).every(x=>x.visibility==="private"));
  ck(id+":no_unsafe_proof",!/^\s*(axiom|opaque)\s|\bsorry\b|\badmit\b|native_decide|by_contra/m.test(now.text));
 }
 const failed=input.originals.find(x=>x.group===2&&x.name==="RESULT.json");
 ck("failed_result:present",!!failed);
 if(failed){
  const x=JSON.parse(failed.text);
  ck("failed_result:pin",eq(H.pin(failed.text),failed.pin));
  ck("failed_result:source",x.source.git_blob==="9f79923017f96ed97efa4fbaa3874d7f624e14ae");
  ck("failed_result:wall_limit",x.termination==="WALL_LIMIT"&&x.returncode===-9);
  ck("failed_result:one_invocation",x.compiler_invocations===1);
  ck("failed_result:zero_audits",x.printed_axioms.length===0);
  ck("failed_result:no_object",x.object===null&&!x.adoptable_object);
  ck("failed_result:limits",eq(x.limits,input.scope.limits));
  ck("failed_result:empty_streams",x.stdout.bytes===0&&x.stderr.bytes===0);
 }
 for(const x of input.originals)ck("original:"+x.group+":"+x.name,eq(H.pin(x.text),x.pin));
 for(const x of input.accepted_metadata)ck("accepted_metadata:"+x.path,eq(H.pin(x.text),x.pin));
 ck("scope:both_uninvoked",input.scope.subjects.every(x=>x.current_status==="NOT_INVOKED"));
 ck("scope:5prints",input.scope.subjects.reduce((n,x)=>n+x.prints.length,0)===5);
 ck("scope:no_replays",input.scope.accepted_source_recompiles===0&&input.scope.query_invocations===0);
 ck("scope:three_prior_uninvoked",input.scope.subjects[0].predecessor_status==="NOT_INVOKED_PREVENTIVE_VARIANT");
 ck("scope:four_prior_failure",input.scope.subjects[1].predecessor_status==="CONSUMED_WALL_LIMIT_ZERO_AUDITS_NO_OBJECT");
 ck("api:counts",api.counts.own===api.own.length&&api.counts.called===api.called.length&&api.counts.whole_sources===api.whole_sources.length&&api.counts.prints===api.prints.length);
 const failedChecks=checks.filter(x=>!x.pass);
 return {schema:"P196_FIFTH_DIRECT_CONTEXT_REPAIR_STATIC_COMPARISON_V1",status:failedChecks.length?"FAIL":"PASS",checks:checks.length,passed:checks.length-failedChecks.length,failed:failedChecks.length,failed_checks:failedChecks,records:checks,qualification:"Source, exact inverse and API checks only. No Lean, fixture, original query or physical predicate invocation."};
}
