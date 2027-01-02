function reviewNative48BoundObserver(I,H){
 const checks=[],findings=[];let topic="Whole immutable documents";
 const ck=(name,ok,detail)=>{checks.push({topic,name,pass:!!ok});if(!ok)findings.push({topic,name,detail});};
 const eq=(name,a,b)=>ck(name,H.equal(a,b));
 const get=k=>{const w=I.docs[k];if(!w)throw Error("Missing "+k);return JSON.parse(w.raw);};
 for(const [k,w] of Object.entries(I.docs)){eq(k+" whole Git/byte/SHA identity",H.textPin(w.raw),w.pin);ck(k+" full readback",w.readback===true);}
 const p=get("plan"),old=get("old_plan"),si=get("source_inverse"),pi=get("plan_inverse"),input=get("input"),u=get("unbound_peer"),h=get("handoff"),mr=get("member_readback"),pr=get("physical_readback"),stage=get("stage_readback"),release=get("release"),pub=get("publisher_result"),pubentry=get("publisher_entry"),dr=get("data_receipt");
 topic="Exact source and complete retained gates";
 eq("source inverse original identity",si.before,I.docs.old_source.pin);eq("source inverse current identity",si.after,I.docs.source.pin);
 eq("source inverse whole before",si.full_before_utf8,I.docs.old_source.raw);eq("source inverse whole after",si.full_after_utf8,I.docs.source.raw);
 eq("single source region",si.regions.length,1);const r=si.regions[0];
 eq("single region old slice",I.docs.old_source.raw.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);
 eq("single region new slice",I.docs.source.raw.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);
 eq("source whole forward",I.docs.old_source.raw.slice(0,r.start_utf16)+r.after+I.docs.old_source.raw.slice(r.start_utf16+r.before.length),I.docs.source.raw);
 eq("source whole reverse",I.docs.source.raw.slice(0,r.start_utf16)+r.before+I.docs.source.raw.slice(r.start_utf16+r.after.length),I.docs.old_source.raw);
 eq("old EXPECTED_PLAN literal",r.before,"const EXPECTED_PLAN="+JSON.stringify(I.docs.old_plan.pin)+";");
 eq("new EXPECTED_PLAN literal",r.after,"const EXPECTED_PLAN="+JSON.stringify(I.docs.plan.pin)+";");
 eq("prior full peer source",u.subject.source,I.docs.old_source.pin);eq("prior full peer plan",u.subject.plan,I.docs.old_plan.pin);
 eq("prior full peer findings",u.findings,[]);eq("prior full peer status",u.status,"CLOSED_UNBOUND_OBSERVER_PREPARATION_REVIEW");
 const start=I.docs.source.raw.indexOf("async function observeFinite196Native48(");
 ck("complete observer function located",start>0);eq("entire observer function byte literal",I.docs.source.raw.slice(start),I.docs.old_source.raw.slice(start));
 for(const marker of ['const activation=document("activation"),custody=document("custody");','if(present("RESTORED_QUALIFIED.json"))','const ready=new Set(restored?','source_dispositions:states','admitted_candidates:findings.length?[]:candidates','whole current-member readback pin','incomplete source requires partial batch','new_guard_source_compiler_invocations','actual_native_or_provider_execution_by_observer:0']){
  ck("retained complete gate marker "+marker,I.docs.source.raw.includes(marker));
 }
 topic="Plan inverse and literal target authority";
 eq("plan before identity",pi.before,I.docs.old_plan.pin);eq("plan after identity",pi.after,I.docs.plan.pin);
 eq("plan field count",pi.fields.length,14);eq("old full key order",Object.keys(old),pi.complete_old_key_order);eq("new full key order",Object.keys(p),pi.complete_new_key_order);
 const changed=new Set(pi.fields.map(f=>f.field));eq("exact changed field set",Array.from(changed).sort(),Object.keys(p).filter(k=>!H.equal(p[k],old[k])).sort());
 let fw=JSON.parse(JSON.stringify(old)),bw=JSON.parse(JSON.stringify(p));
 for(const f of pi.fields){
  eq("old field "+f.field,Object.prototype.hasOwnProperty.call(old,f.field),f.before_present);eq("new field "+f.field,Object.prototype.hasOwnProperty.call(p,f.field),f.after_present);
  eq("before field "+f.field,old[f.field],f.before);eq("after field "+f.field,p[f.field],f.after);
  if(f.after_present)fw[f.field]=f.after;else delete fw[f.field];if(f.before_present)bw[f.field]=f.before;else delete bw[f.field];
 }
 eq("whole plan forward",JSON.stringify(fw,null,2)+"\n",I.docs.plan.raw);eq("whole plan reverse",JSON.stringify(bw,null,2)+"\n",I.docs.old_plan.raw);
 for(const k of Object.keys(p))if(!changed.has(k))eq("literal full retained plan field "+k,p[k],old[k]);
 eq("current observer status",p.status,"BOUND_ORIGINAL_CURRENT_EVIDENCE_PENDING_ROOT_OBSERVER_ENTRY");eq("all origin bindings completed",p.unbound_fields,[]);
 eq("counts literal",p.counts,{copied_providers:233,copied_object_bytes:134077296,new_sources:9,source_bytes:51733,drivers:9,driver_bytes:11131,public_types:18,ordered_audits:16});
 eq("current nine targets",p.targets.length,9);
 for(let i=0;i<9;i++)eq("whole exact target "+i,p.targets[i],old.targets[i]);
 eq("sole policy change documents actual frozen233",p.concurrent_held_union_policy.qualification,old.concurrent_held_union_policy.qualification.replace("frozen229","frozen233"));
 for(const k of Object.keys(p.concurrent_held_union_policy).filter(k=>k!=="qualification"))eq("literal union policy "+k,p.concurrent_held_union_policy[k],old.concurrent_held_union_policy[k]);
 topic="Six original documents and actual custody";
 eq("input roles",Object.keys(input.documents).sort(),["activation","custody","inventory","jobs","result","run"]);
 const d={};for(const [k,w] of Object.entries(input.documents)){eq("input whole "+k,H.textPin(w.raw),w.pin);eq("origin binding document "+k,p.current_origin_binding.documents[k],w.pin);eq("Root handoff document "+k,h.documents[k],w.pin);d[k]=JSON.parse(w.raw);}
 eq("input pin in plan",p.current_origin_binding.input,I.docs.input.pin);
 eq("whole custody record",p.current_original_evidence.custody_record,d.custody);
 eq("custody pin",p.current_original_evidence.custody,input.documents.custody.pin);
 eq("exact original origin",p.current_origin_binding.origin,h.origin);
 eq("custody origin",d.custody.origin,h.origin);
 eq("original run id",d.run.id,h.origin.run_id);eq("original run head",d.run.head_sha,h.origin.head);eq("original run attempt",d.run.run_attempt,h.origin.attempt);eq("original run number",d.run.run_number,h.origin.run_number);
 eq("run terminal status",d.run.status,"completed");eq("run partial failure",d.run.conclusion,"failure");
 const jobs=Array.isArray(d.jobs)?d.jobs:d.jobs.jobs;const j=jobs.find(x=>x.id===h.origin.job_id);ck("unique actual job",jobs.filter(x=>x.id===h.origin.job_id).length===1);eq("actual job terminal",j.status,"completed");eq("actual job conclusion",j.conclusion,"failure");
 eq("result exact run",d.result.run_id,h.origin.run_id);eq("result exact head",d.result.head,h.origin.head);eq("result preserved failure",d.result.status,"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE");
 eq("result complete inventory pin",d.result.inventory,input.documents.inventory.pin);eq("result manifest",d.result.manifest,p.frozen.manifest);eq("result controller",d.result.controller,p.frozen.controller);
 eq("activation whole literal",d.activation,p.original_activation);eq("activation pin",input.documents.activation.pin,p.frozen.activation);
 eq("actual stage in activation",d.activation.stage_commit,h.origin.stage);eq("original expected stage",p.expected_run.stage,h.origin.stage);
 for(const k of ["run","jobs","result","inventory"])eq("custody exact "+k,d.custody[k],input.documents[k].pin);
 eq("no custody findings",d.custody.findings,[]);eq("no prior provider compilation",d.custody.prior_provider_compiler_invocations,0);
 eq("actual source entries",d.custody.source_compiler_invocations,5);eq("actual type entries",d.custody.imported_type_compiler_invocations,3);eq("admissions not claimed",d.custody.admissions_claimed,0);
 topic="Complete member and physical readbacks";
 eq("member readback identity",p.current_original_evidence.whole_member_readback,I.docs.member_readback.pin);eq("custody member readback",d.custody.member_readback,I.docs.member_readback.pin);
 eq("member inventory",mr.inventory,input.documents.inventory.pin);eq("member count",mr.file_count,68);eq("member total bytes",mr.total_bytes,2811991);eq("member unique count",mr.unique_blob_count,61);eq("member readback findings",mr.findings,[]);
 eq("complete member rows",mr.checks.length,d.inventory.files.length);eq("inventory file count",d.inventory.file_count,68);
 for(const row of d.inventory.files){const m=mr.checks.find(x=>x.path===row.path);ck("member row exists "+row.path,!!m);if(m){eq("whole member pin "+row.path,m.pin,row.pin);eq("member bytes verified "+row.path,m.byte_verified,true);}}
 eq("physical pin",p.current_original_evidence.physical_readback,I.docs.physical_readback.pin);eq("physical complete status",pr.status,"ALL_PATHS_MATCH");eq("physical paths",pr.paths,204);eq("physical mismatch count",pr.mismatches,0);
 eq("physical commit",pr.commit,d.custody.physical_checkpoint.commit);eq("physical all exact",pr.checks.every(x=>x.matched===true),true);
 const br=get("binary_readback");
 eq("binary readback exact pin",mr.binary_readback,I.docs.binary_readback.pin);eq("six complete binary records",br.results.length,6);eq("binary record findings",br.findings,[]);
 for(const b of br.results){const member=d.inventory.files.find(x=>x.path===b.path);ck("binary inventory path "+b.path,!!member);if(member)eq("binary whole pin "+b.path,b.pin,member.pin);eq("binary whole read "+b.path,b.whole_byte_read,true);eq("binary physical source ref "+b.path,b.source_ref,pr.commit);ck("binary source path belongs to exact checkpoint "+b.path,b.source_path.endsWith("/"+b.path));}
 eq("Root handoff pass indices",h.source_and_type_pass_indices,[0,3,4]);eq("Root handoff rejected indices",h.rejected_source_indices,[1,6]);eq("Root handoff explicit uninvoked",h.explicit_uninvoked_indices,[2,5,7,8]);eq("Root handoff full audits",h.full_type_audits_passed,7);
 const all=[...h.source_and_type_pass_indices,...h.rejected_source_indices,...h.explicit_uninvoked_indices].sort((a,b)=>a-b);eq("complete disjoint nine partition",all,[0,1,2,3,4,5,6,7,8]);
 topic="Prepared checkpoint and actual publication separation";
 eq("actual publisher parent",pub.parent,h.origin.stage);eq("actual publisher head",pub.commit,h.origin.head);eq("actual published activation",pub.activation,p.frozen.activation);
 eq("publication stage",p.current_publication_history.stage,pub.parent);eq("publication head",p.current_publication_history.head,pub.commit);
 eq("prepared readback pin",p.root_stage_readback,I.docs.stage_readback.pin);eq("prepared readback commit",stage.commit,p.current_publication_history.prepared_checkpoint.commit);
 ck("actual parent differs from prepared checkpoint",pub.parent!==stage.commit);eq("explicit false parent-equality flag",p.current_publication_history.actual_parent_equals_prepared_checkpoint,false);
 eq("prepared whole checkpoint retained",pubentry.prepared_checkpoint,p.current_publication_history.prepared_checkpoint);
 eq("stage whole readback clean",stage.mismatches,0);eq("stage all paths matched",stage.checks.every(x=>x.matched===true),true);
 eq("one actual publisher",p.current_publication_history.publisher_invocations,1);eq("one native activation",p.current_publication_history.native_activations,1);eq("no automatic retry",p.current_publication_history.automatic_retry,false);
 topic="Current control release and independent data-validation origin";
 eq("release status",release.status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");eq("release findings",release.findings,[]);
 for(const k of ["controller","manifest","workflow","peer"])eq("release exact "+k,release[k],p.original_activation[k]);
 eq("release count scope",release.counts,p.counts);eq("release immutable identity",p.original_activation.release,I.docs.release.pin);
 const data=p.complete_validation_preflight;
 eq("actual data receipt identity",data.receipt,I.docs.data_receipt.pin);eq("actual data input",data.input,dr.input);eq("actual data result",data.result,dr.result);eq("actual data origin",data.origin,dr.origin);
 eq("data receipt findings",dr.findings,[]);eq("data receipt status",dr.status,"ACTUAL_COMPLETE_PINNED_DATA_VALIDATION_PASS");
 eq("data exact documents",dr.documents,948);eq("data exact bytes",dr.document_bytes,166153826);eq("data require evaluations",dr.require_evaluations,11843);eq("data distinct sites",dr.distinct_require_sites,4199);eq("no unvisited sites",dr.unvisited_require_sites,0);
 ck("data origin distinct from native origin",dr.origin.run!==h.origin.run_id);eq("data does not invoke compiler",dr.execution.source_compiler_invocations,0);eq("data does not invoke type compiler",dr.execution.imported_type_compiler_invocations,0);
 eq("publisher consumes exact receipt",pubentry.actual_data_receipt,I.docs.data_receipt.pin);
 topic="Readiness and no reviewer execution";
 eq("Root handoff observer not entered",h.observer_invocations,0);eq("Root handoff adopter not entered",h.adopter_invocations,0);eq("Root handoff no source replay",h.actual_source_replays,0);
 eq("source inverse no observer",si.actual_observer_invocations,0);eq("source inverse no native",si.actual_native_invocations,0);eq("source inverse no original endpoint",si.original_endpoint_requests,0);
 for(const [k,v] of Object.entries(pi.execution))eq("plan inverse execution "+k,v,0);
 return {schema:"P196_FRONTIER_NATIVE48_BOUND_OBSERVER_STATIC_V1",comparisons:checks.length,topics:[...new Set(checks.map(x=>x.topic))],checks,findings,execution:{observer:0,adopter:0,native:0,compiler:0,original_endpoint:0,refs:0}};
}
