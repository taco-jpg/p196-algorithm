return function review(I,H){
 const rows=[],ck=(name,value)=>rows.push({name,pass:!!value}),norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const m=I.manifest.data,c=I.complete,agg=I.aggregate.data;
 ck("manifest exact",eq(H.pin(I.manifest.body),I.manifest.pin)&&eq(I.manifest.pin,c.manifest));
 ck("original and publication identity",m.original_run===53045501257&&m.original_job===164255015286&&m.publication_run===53050776724&&m.publication_head==="9a961d5e16233d9fca68a504feee35dde08eddbb");
 ck("reviewed publisher",eq(m.script,I.publishedScript)&&eq(m.plan,I.publishedPlan));
 ck("original archive",m.original_archive.bytes===16149417&&m.original_archive.sha256==="f98bf69bc9962520f3ae38466aa100b6755a96213276a45a0fc3e5c763ccfc74");
 ck("63members53unique54posts",m.selected.length===63&&c.selected_original_members===63&&c.unique_original_payloads===53&&c.verified_blobs===54&&I.receipts.length===54);
 ck("one archive zero execution",c.native_calls===0&&c.test_calls===0&&c.original_job_log_requests===0&&c.original_artifact_requests===0&&c.wrapper_artifact_requests===1&&c.other_git_writes===0);
 ck("aggregate exact",eq(H.pin(I.aggregate.body),I.aggregate.pin));
 ck("exact recovery capture",eq(m.recovery_capture,I.capturePlan)&&m.recovery_capture.file_count===118);
 ck("one original acquisition across chain",c.original_artifact_requests===0&&m.recovery_capture.original_archive_requests_by_capture===1&&m.recovery_capture.capture_post_attempts===0);
 ck("exact wrapper",m.recovery_capture.artifact===18364296483&&m.recovery_capture.sha256==="bb4f7985f8c3e86585d2e6a205d580d743a6af7f28f6601ca006ba4b977e9fb9"&&c.wrapper_artifact_requests===1);
 I.receipts.forEach((r,i)=>ck("receipt:"+i,r.index===i&&r.whole_readback_verified===true));
 for(const r of m.selected)ck("published role:"+r.role,I.receipts.some(p=>p.roles.includes(r.role)&&eq(p.original,r.original)));
 ck("manifest last",eq(I.receipts.at(-1).roles,["manifest"])&&eq(I.receipts.at(-1).original,I.manifest.pin));
 ck("accepted set exact",eq(m.original_links.original_qualified_sources,c.original_qualified_sources)&&eq(c.original_qualified_sources,agg.qualified_accepted_sources));
 for(const f of m.fixed_source_contracts){
  const s=f.source.git_blob,r=I.reports[s],d=I.done[s],mark=I.markers[s],leaf=m.original_links.leaf_outcomes.find(x=>x.source===s);
  if(leaf.observed_aggregate_state==="SKIPPED_DEPENDENCY"){
   const skip=I.skipped[s];
   ck("original skipped record exact:"+s,skip&&eq(H.pin(skip.body),skip.pin)&&eq(skip.data,agg.targets[s]));
   ck("skipped has failed dependency:"+s,leaf.source_contract.queue_dependencies.length>0&&leaf.source_contract.queue_dependencies.some(dep=>agg.targets[dep].status!=="ACCEPTED_FOUR_GATES"));
   ck("skipped unconsumed:"+s,!r&&!d&&!mark&&!I.promotions[s]&&agg.targets[s].consumption===null&&agg.targets[s].native_processes===0&&!leaf.object_publication_eligible);
   ck("skipped no native/object roles:"+s,m.selected.filter(x=>x.role.startsWith(s+"/")).every(x=>x.role===s+"/skipped"));
   continue;
  }
  ck("report exact:"+s,eq(H.pin(r.body),r.pin));ck("completion link:"+s,eq(d.data.result,r.pin));ck("consumption:"+s,eq(d.data.source_consumption,mark.pin)&&mark.data.source===s);
  if(!leaf.object_publication_eligible){ck("failed object excluded",s==="aaa7ab06133679fb256099f5fc4a21eb1324c5bd"&&!d.data.accepted&&r.data.status!=="PASS_LOCAL_ALL_FOUR_GATES"&&!m.selected.some(x=>x.role===s+"/accepted_object"||x.role===s+"/work_object"));continue;}
  const p=I.promotions[s];
  ck("four gates:"+s,d.data.accepted&&r.data.status==="PASS_LOCAL_ALL_FOUR_GATES"&&r.data.stages.length===4&&r.data.stages.every((x,i)=>x.status==="PASS"&&x.returncode===0&&(x.query_outputs??0)===f.events[i]));
  ck("zero replay:"+s,r.data.accepted_provider_stage_reruns_started===0&&r.data.accepted_source_recompilations_started===0&&r.data.accepted_provider_replays_started===0);
  ck("original integrity:"+s,eq(r.data.final_input_integrity_errors,[])&&eq(r.data.local_final_integrity_errors,[]));
  const objs=r.data.generated_objects_preserved.filter(x=>x.module===f.module);
  ck("unique accepted object:"+s,objs.length===1&&objs[0].component_accepted&&eq({bytes:objs[0].bytes,sha256:objs[0].sha256,git_blob:objs[0].logical_git_blob},leaf.object));
  ck("promotion authority:"+s,p.data.status==="FOUR_GATE_OBJECT_REUSED_NO_REPLAY"&&p.data.native_provider_calls===0&&eq(p.data.authority.report,r.pin)&&eq(p.data.authority.completion,d.pin)&&eq(p.data.authority.source_consumption,mark.pin)&&agg.promotions.some(v=>eq(v,p.data)));
  for(const k of ["archive","original_object","protected_shared_object"])ck("promotion object:"+s+":"+k,Object.keys(leaf.object).every(key=>p.data[k][key]===leaf.object[key]));
  for(const k of ["accepted_object","work_object"])ck("published object:"+s+":"+k,m.selected.some(x=>x.role===s+"/"+k&&eq(x.original,leaf.object)));
  const st=leaf.stages.find(x=>x.kind==="imported_axiom_audit"),log=I.logs[st.log.git_blob],lists=log.body.split("depends on axioms:").slice(1).map(x=>x.slice(x.indexOf("[")+1,x.indexOf("]")));
  ck("clean original axioms:"+s,log&&eq(log.pin,st.log)&&!log.body.includes("sorryAx")&&lists.length>0&&lists.every(x=>x.split(",").every(a=>["propext","Classical.choice","Quot.sound"].includes(a.trim()))));
 }
 return {schema:"P196_QUEUE4_CUSTODY_ROOT_RESULT_V1",checks:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,native_calls:0,provider_replays:0};
};
