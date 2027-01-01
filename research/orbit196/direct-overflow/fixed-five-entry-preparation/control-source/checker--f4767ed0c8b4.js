return function review(I,H){
 const rows=[],ck=(name,value)=>rows.push({name,pass:!!value}),norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const m=I.manifest.data,c=I.complete,agg=I.aggregate.data;
 ck("manifest exact",eq(H.pin(I.manifest.body),I.manifest.pin)&&eq(I.manifest.pin,c.manifest));
 ck("original and publication identity",m.original_run===53039924746&&m.original_job===164236622218&&m.publication_run===53042752420&&m.publication_head==="bd1ec2e0a6f1c01d9badf564bc93cbc03181aea2");
 ck("reviewed publisher",eq(m.script,I.publishedScript)&&eq(m.plan,I.publishedPlan));
 ck("original archive",m.original_archive.bytes===18122872&&m.original_archive.sha256==="d6773da30a72cf25d95cc378b2a12320b7aa028c28327f164bc1eebf375f787b");
 ck("73members60unique61posts",m.selected.length===73&&c.selected_original_members===73&&c.unique_original_payloads===60&&c.verified_blobs===61&&I.receipts.length===61);
 ck("one archive zero execution",c.native_calls===0&&c.test_calls===0&&c.original_job_log_requests===0&&c.original_artifact_requests===1&&c.other_git_writes===0);
 ck("aggregate exact",eq(H.pin(I.aggregate.body),I.aggregate.pin));
 I.receipts.forEach((r,i)=>ck("receipt:"+i,r.index===i&&r.whole_readback_verified===true));
 for(const r of m.selected)ck("published role:"+r.role,I.receipts.some(p=>p.roles.includes(r.role)&&eq(p.original,r.original)));
 ck("manifest last",eq(I.receipts.at(-1).roles,["manifest"])&&eq(I.receipts.at(-1).original,I.manifest.pin));
 ck("accepted set exact",eq(m.original_links.original_qualified_sources,c.original_qualified_sources)&&eq(c.original_qualified_sources,agg.qualified_accepted_sources));
 for(const f of m.fixed_source_contracts){
  const s=f.source.git_blob,r=I.reports[s],d=I.done[s],mark=I.markers[s],leaf=m.original_links.leaf_outcomes.find(x=>x.source===s);
  ck("report exact:"+s,eq(H.pin(r.body),r.pin));ck("completion link:"+s,eq(d.data.result,r.pin));ck("consumption:"+s,eq(d.data.source_consumption,mark.pin)&&mark.data.source===s);
  if(!leaf.object_publication_eligible){ck("failed object excluded",s==="41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0"&&!d.data.accepted&&r.data.status!=="PASS_LOCAL_ALL_FOUR_GATES"&&!m.selected.some(x=>x.role===s+"/accepted_object"||x.role===s+"/work_object"));continue;}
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
 return {schema:"P196_QUEUE3_CUSTODY_ROOT_RESULT_V1",checks:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,native_calls:0,provider_replays:0};
};
