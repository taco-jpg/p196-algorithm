return function checkQueue5(I,B,H){
  const checks=[];const ok=(name,value,detail=null)=>checks.push({name,pass:!!value,...(detail===null?{}:{detail})});
  const canon=x=>x===undefined?"<undefined>":JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(a,b)=>canon(a)===canon(b),samePin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
  const rows=x=>Array.isArray(x)?Object.fromEntries(x.map(r=>[r.module,r])):x||{};
  const seen=new Set;function identities(v,path){if(!v||typeof v!=="object")return;if(typeof v.body==="string"&&v.pin){const p=H.pin(v.body);ok("pin:"+path,samePin(p,v.pin));if(seen.has(v.pin.git_blob))return;seen.add(v.pin.git_blob);return;}for(const[k,x]of Object.entries(v))identities(x,path+"."+k);}
  identities(I,"inputs");identities(B,"outputs");
  const base=JSON.parse(I.base_qualified_plan.body),oldClosure=JSON.parse(I.base_source_closure.body),Q=JSON.parse(I.queue3_result.body),qc=JSON.parse(I.queue3_completion.body),cust=JSON.parse(I.queue3_custody.body),guard=JSON.parse(I.known_guard.body);
  const p=JSON.parse(B.plan.body),overlay=JSON.parse(B.overlays.body),ctx=JSON.parse(B.original_context_scope.body),entry=JSON.parse(B.pending_entry.body);
  const expectedSources=["7678700ee02916cae886774f9051f22d4460f854","269564aa68dd04fa41eeee65cf869d49c9497b2e","0499188e6d515a306c2767f6399a640a2aa480c1","676277c69c51c117187d782346e71092bf9420db","e6f09d9544e9fb73d1e7393ebb13b45498810112"];
  const expectedEvents=[[3,0,6,3],[2,0,4,2],[2,0,4,2],[4,0,8,4],[4,0,8,4]];
  ok("closed_counts",p.provider_count===94&&p.pending_external_provider_count===5&&p.target_count===5&&p.node_count===104&&p.project_import_edges===186&&p.reachable_node_count===104);
  ok("no_entry_or_authority_freeze",p.execution_authorized===false&&p.authority_frozen===false&&entry.execution_authorized===false&&entry.authority_frozen===false);
  ok("selected_exact_source_order",eq(Object.values(p.targets).map(x=>x.source.git_blob),expectedSources)&&eq(entry.source_order,expectedSources));
  ok("all_source_body_pins_retained",Object.values(I.targets).every((t,j)=>t.source.pin.git_blob===expectedSources[j]));
  ok("bounded_consumption_snapshot",guard.consumed_count===878&&guard.consumed_source_ids.length===878&&guard.reserved_source_ids.length===44&&samePin(p.guard_snapshot.pin,I.known_guard.pin));
  ok("failed_old41c_is_consumed",guard.consumed_source_ids.includes("41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0")&&Q.targets["41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0"].status==="FAILED_CONSUMED");
  ok("new_targets_unentered_in_recorded_snapshot",expectedSources.every(s=>!guard.consumed_source_ids.includes(s)));
  ok("no_automatic_retry",entry.automatic_queue_retry===false&&entry.automatic_source_retry===false);
  ok("recorded_stage_resource_limits_literal",eq(entry.limits,JSON.parse(I.queue4_selection.body).limits));
  ok("current_context_not_fabricated",p.current_executable_context_complete===false&&p.current_pair_file_count===188&&p.conditional_future_provider_count_if_all_exact_caps_accepted===99&&p.conditional_future_initial_context_files_if_all_exact_caps_accepted===213);
  for(const f of ["native_calls","provider_replays","object_acquisitions","inverse_evaluations","orbit_computations"])ok("no_action:"+f,p[f]===0);
  ok("queue3_result_is_complete_original",samePin(I.queue3_result.pin,qc.result)&&Q.native_processes===17&&Q.provider_builds===0&&Q.provider_replays===0&&Q.final_shared_integrity_errors.length===0);
  ok("queue3_completion_exact_acceptance",eq(qc.accepted,Q.qualified_accepted_sources)&&qc.native_processes===17&&qc.final_shared_integrity_errors.length===0);
  ok("original_custody_scope",cust.checks.passed===203&&cust.checks.failed===0&&cust.native_calls===0&&cust.provider_replays===0&&cust.original_run===53039924746&&cust.original_job===164236622218);
  const baseOriginal=Object.entries(base.providers).filter(([,r])=>r.status!=="LOCAL_FOUR_GATE_VERIFIED");ok("83_original_base_rows",baseOriginal.length===83);
  for(const[m,r]of Object.entries(base.providers)){ok("base_row_literal:"+m,eq(p.providers[m],r));ok("base_pair_literal:"+m,samePin(p.providers[m].source,r.source)&&samePin(p.providers[m].object,r.object));}
  for(const[m,a]of Object.entries(I.qualified_rows)){const r=JSON.parse(a.body);ok("qualified_row_literal:"+m,eq(p.providers[m],r));ok("qualified_object_present:"+m,!!r.object&&r.status==="LEAN_VERIFIED_ORIGINAL_ACCEPTED_OBJECT_COPY_ONLY");ok("qualified_original_authority:"+m,r.authority.provider_replay_allowed===false&&r.authority.kind==="ORIGINAL_ROOT972_NATIVE_ALL_FOUR_GATES");}
  const pending=rows(oldClosure.targets);for(const[m,r]of Object.entries(pending)){ok("pending_cap_literal:"+m,eq(p.pending_providers[m],r));ok("pending_cap_no_object:"+m,p.pending_providers[m].object===null&&!p.providers[m]);ok("pending_cap_not_consumed_in_snapshot:"+m,!guard.consumed_source_ids.includes(r.source.git_blob));}
  const all={...p.providers,...p.pending_providers,...p.targets},graph={},order=[],state={};let graphError=null;
  for(const[m,r]of Object.entries(all)){ok("row_module:"+m,m===r.module);graph[m]=r.imports.filter(x=>x.startsWith("P196."));ok("graph_exact_imports:"+m,eq(p.graph[m],graph[m]));for(const d of graph[m])ok("graph_supplier:"+m+"->"+d,!!all[d]);}
  function visit(m){if(state[m]===2)return;if(state[m]===1)throw Error("cycle:"+m);if(!all[m])throw Error("missing:"+m);state[m]=1;graph[m].forEach(visit);state[m]=2;order.push(m);}
  try{Object.keys(p.targets).forEach(visit);}catch(e){graphError=String(e);}
  ok("dependency_graph_acyclic",graphError===null,graphError);ok("all_nodes_reachable",order.length===104);ok("topological_order_exact",eq(order,p.topological_order));ok("186_direct_edges",Object.values(graph).reduce((a,b)=>a+b.length,0)===186);
  const internal=Object.entries(p.targets).flatMap(([m,r])=>graph[m].filter(d=>p.targets[d]).map(d=>({consumer:m,dependency:d,consumer_source:r.source.git_blob,dependency_source:p.targets[d].source.git_blob})));
  ok("three_exact_internal_edges",internal.length===3&&eq(internal,p.internal_target_edges)&&eq(internal,entry.internal_target_edges));
  const nativeForbid=["41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0","d763f5fc1b6482235e14553f21e68b75fb62ddab","46a77e061a42c14181f8bfd274cd1867e0cb42eb"];
  for(const id of nativeForbid)ok("nondependency_excluded:"+id,!Object.values(all).some(r=>r.source.git_blob===id));
  const ws=s=>s.replace(/\s+/g," ").trim();
  const imports=s=>(s.match(/^import\s+[^\r\n]+/gm)||[]).flatMap(l=>l.trim().split(/\s+/).slice(1));
  const commands=s=>(s.match(/^#(?:print axioms|check)\s+[^\r\n]+/gm)||[]).map(x=>x.trim());
  function decl(text,name){const short=name.split(".").at(-1),needle=new RegExp("^(?:noncomputable\\s+)?(def|theorem)\\s+"+short+"\\b","m"),m=needle.exec(text);if(!m)return null;const begin=m.index+m[0].length,assign=text.indexOf(":=",begin);if(assign<0)return null;let rest=text.slice(assign+2);const boundary=/\n(?=(?:(?:private|noncomputable)\s+)*(?:theorem|def|abbrev)\b|set_option\b|namespace\b|end\b|#)/.exec(rest);if(boundary)rest=rest.slice(0,boundary.index);rest=rest.replace(/\/-[\s\S]*?-\//g,"").trim();return{kind:m[1],header:text.slice(begin,assign).trim(),body:rest};}
  let ti=0;
  for(const[name,t]of Object.entries(I.targets)){
    const op=JSON.parse(t.plan.body),r=Object.values(rows(op.targets))[0],s=JSON.parse(B.specs[name].body),peer=JSON.parse(t.peer.body),report=JSON.parse(t.peer_report.body);
    ok("target_row_literal:"+name,eq(p.targets[r.module],r));
    ok("target_spec_three_pins:"+name,s.source_git_sha1===t.source.pin.git_blob&&s.audit_git_sha1===t.full.pin.git_blob&&s.imported_axiom_git_sha1===t.imported.pin.git_blob);
    ok("source_exact_imports:"+name,eq(imports(t.source.body),r.imports));
    ok("full_single_target_import:"+name,eq(imports(t.full.body),[r.module]));
    ok("imported_single_target_import:"+name,eq(imports(t.imported.body),[r.module]));
    ok("source_queries_count_order:"+name,eq(s.source_commands,commands(t.source.body))&&eq(s.source_queries,r.query_names.map(n=>["axioms",n])));
    ok("imported_queries_count_order:"+name,eq(s.imported_axiom_commands,commands(t.imported.body))&&eq(s.imported_axiom_queries,r.query_names.flatMap(n=>[["check",n],["axioms",n]])));
    ok("full_queries_count_order:"+name,eq(s.audit_commands,commands(t.full.body))&&eq(s.audit_queries,r.query_names.map(n=>["axioms",n])));
    ok("exact_event_vector:"+name,eq(s.ordered_native_events,expectedEvents[ti])&&eq(op.ordered_native_events,expectedEvents[ti])&&eq([commands(t.source.body).length,0,commands(t.imported.body).length,commands(t.full.body).length],expectedEvents[ti]));
    ok("full_literal_decl_count:"+name,(t.full.body.match(/^example\b/gm)||[]).length===r.contracts.length&&r.full_theorem_count+r.predicate_bodies===r.contracts.length);
    for(const c of r.contracts){
      const d=decl(t.source.body,c.name);ok("complete_public_header:"+c.name,!!d&&ws(d.header)===ws(c.header));
      if(c.kind==="definition"){
        ok("complete_definition_body:"+c.name,!!d&&ws(d.body)===ws(c.body));
        const b=c.header.replace(/\s*:\s*(?:Prop|List\s*\(List Nat\))\s*$/,"").trim(),short=c.name.split(".").at(-1),ap=(short+" "+c.arguments).trim();
        const candidates=[`example ${b} : ${ap} = (${c.body}) := rfl`,`example ${b} : ${ap} = ${c.body} := rfl`,`example ${b} : ${ap} ↔ (${c.body}) := Iff.rfl`].map(ws);
        ok("full_literal_definition_expansion:"+c.name,candidates.some(q=>ws(t.full.body).includes(q)));
      }else{
        const expected=ws(`example ${c.header} := ${c.name} ${c.arguments}`);
        ok("full_literal_type_and_all_arguments:"+c.name,ws(t.full.body).includes(expected));
      }
    }
    for(const role of ["source","full","imported","plan"]){ok("peer_packet_selected:"+name+":"+role,samePin(peer.selected[role],t[role].pin));ok("peer_report_selected:"+name+":"+role,samePin(report.selected[role],t[role].pin));}
    ok("closed_distinct_peer:"+name,peer.status==="CLOSED_SOURCE_API_UNCOMPILED"&&peer.failed===0&&report.status==="CLOSED_SOURCE_API_UNCOMPILED"&&(report.failed??report.failures)===0&&samePin(peer.payloads.report,t.peer_report.pin));
    ok("spec_disabled_no_retry:"+name,s.enabled===false&&s.automatic_retry===false&&s.required_leaf_stage_count===4);
    const deps=graph[r.module].filter(x=>p.targets[x]).map(x=>p.targets[x].source.git_blob);ok("literal_internal_dependencies:"+name,eq(s.dependencies,deps));
    for(const d of deps)ok("target_order_allows_dependency:"+name+":"+d,expectedSources.indexOf(d)<ti);
    ti++;
  }
  let differenceCount=0;
  for(const[name,t]of Object.entries(I.targets)){
    const op=JSON.parse(t.plan.body);
    for(const[group,rr]of [["providers",rows(op.providers)],["pending_providers",rows(op.pending_providers)],["targets",rows(op.targets)]])for(const[m,old]of Object.entries(rr)){
      const selected=all[m];ok("historical_module_join:"+name+":"+m,!!selected);
      if(!selected)continue;
      if(eq(old,selected))continue;
      differenceCount++;
      const found=overlay.records.filter(o=>o.original_plan_key===name&&o.container===group&&o.module===m);ok("one_explicit_overlay:"+name+":"+m,found.length===1);
      const o=found[0];if(!o)continue;
      ok("whole_original_overlay_row:"+name+":"+m,eq(o.original_row,old)&&samePin(o.original_plan,t.plan.pin));
      ok("whole_selected_overlay_row:"+name+":"+m,eq(o.selected_row,selected));
      const fields=[...new Set([...Object.keys(old),...Object.keys(selected)])].filter(f=>!eq(old[f],selected[f]));ok("exact_overlay_field_set:"+name+":"+m,eq(fields,o.changed_fields));
      if(fields.includes("source"))ok("only_measured_source_repair:"+name+":"+m,eq(fields,["source"])&&old.source.git_blob==="41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0"&&selected.source.git_blob==="7678700ee02916cae886774f9051f22d4460f854");
      else ok("source_identity_never_changes:"+name+":"+m,samePin(old.source,selected.source));
      for(const f of ["imports","audit","imported_audit","contracts","definition_endpoints","theorem_endpoints","full_theorem_count","predicate_bodies"])ok("public_identity:"+name+":"+m+":"+f,eq(old[f],selected[f]));
      if(old.object)ok("already_qualified_object_never_changes:"+name+":"+m,samePin(old.object,selected.object));
    }
  }
  ok("all_27_overlays_exact",differenceCount===27&&overlay.record_count===27&&overlay.records.length===27);
  ok("two_old41c_rebindings_only",overlay.records.filter(o=>o.changed_fields.includes("source")).length===2);
  const stageKinds=["compile","default_replay","imported_axiom_audit","full_literal_audit"],extraModules=["P196.Direct196Overflow.COneAOneFiveParentFinite","P196.Direct196Overflow.COneAOneFiveParentActual"];
  let idx=0;
  for(const[m,E]of Object.entries(I.original_evidence)){
    const row=JSON.parse(E.row.body),r=JSON.parse(E.report.body),prom=JSON.parse(E.promotion.body),cons=JSON.parse(E.consumption.body),done=JSON.parse(E.completion.body),cr=ctx.records[m];
    ok("accepted_original_report:"+m,r.status==="PASS_LOCAL_ALL_FOUR_GATES"&&r.modules.length===1&&r.modules[0].accepted===true&&r.modules[0].module===m&&r.accepted_modules.includes(m));
    ok("original_four_stages:"+m,eq(r.stages.map(x=>x.kind),stageKinds)&&r.stages.every(x=>x.status==="PASS"&&x.returncode===0&&!x.timed_out&&!x.output_limit_exceeded&&x.protected_unchanged));
    ok("original_query_counts:"+m,eq([r.modules[0].source_query_count,0,r.modules[0].imported_axiom_query_count,r.modules[0].full_audit_query_count],row.source_stage_query_contract));
    ok("original_final_integrity:"+m,r.final_input_integrity_errors.length===0&&r.local_final_integrity_errors.length===0&&r.runtime_inputs_unchanged===true);
    ok("original_zero_provider_execution:"+m,r.accepted_provider_replays_started===0&&r.accepted_provider_stage_reruns_started===0&&r.accepted_source_recompilations_started===0&&r.provider_reconstruction_attempts===0);
    ok("original_consumption_pin:"+m,samePin(r.source_consumption.pin,E.consumption.pin)&&samePin(row.authority.source_consumption,E.consumption.pin));
    ok("original_completion_pin:"+m,samePin(row.authority.completion,E.completion.pin)&&samePin(Q.targets[row.source.git_blob].completion,E.completion.pin));
    ok("original_report_pin:"+m,samePin(row.authority.native_report,E.report.pin)&&samePin(done.result,E.report.pin));
    ok("original_completion_accepts_exact_source:"+m,done.accepted===true&&done.module===m&&done.source===row.source.git_blob&&cons.automatic_reentry_allowed===false&&cons.module===m&&cons.source===row.source.git_blob&&done.actual_stages===4&&done.started_stages===4&&done.provider_executions===0&&done.not_run_stages.length===0);
    const ob=r.generated_objects_preserved.find(x=>x.module===m);ok("original_verified_object:"+m,!!ob&&ob.component_accepted===true&&ob.logical_git_blob===row.object.git_blob&&ob.bytes===row.object.bytes&&ob.sha256===row.object.sha256);
    ok("original_promotion_identity:"+m,prom.module===m&&samePin(prom.source,row.source)&&samePin(prom.original_object,row.object)&&samePin(prom.protected_shared_object,row.object)&&samePin(prom.authority.report,E.report.pin)&&samePin(prom.authority.completion,E.completion.pin)&&samePin(prom.authority.source_consumption,E.consumption.pin));
    ok("original_promotion_no_replay:"+m,prom.native_provider_calls===0&&prom.authority.provider_replay_allowed===false&&prom.authority.canonical_registry_admission===false);
    const originalQualified=cust.objects.find(x=>x.module===m);ok("custody_exact_object_and_source:"+m,!!originalQualified&&originalQualified.source===row.source.git_blob&&samePin(originalQualified.object,row.object)&&samePin(row.authority.custody_adoption,I.queue3_custody.pin));
    ok("queue3_actual_accepted_membership:"+m,Q.targets[row.source.git_blob].status==="ACCEPTED_FOUR_GATES"&&Q.targets[row.source.git_blob].native_processes===4&&Q.qualified_accepted_sources.includes(row.source.git_blob));
    ok("preserved_context_counts:"+m,r.fixed_queue_context.initial_provider_count===88&&r.fixed_queue_context.effective_provider_count===89+idx&&r.restored_accepted_objects.length===89+idx&&cr.original_effective_provider_count===89+idx);
    ok("prior_promotions_count:"+m,r.fixed_queue_context.prior_promotions.length===idx+1&&eq(cr.original_prior_promotions,r.fixed_queue_context.prior_promotions));
    const extra=r.restored_accepted_objects.filter(x=>!p.providers[x.module]);ok("exact_two_nonimport_metadata_rows:"+m,eq(extra.map(x=>x.module),extraModules)&&eq(cr.metadata_only_original_rows,extra));
    ok("original_ready_pins_retained:"+m,samePin(cr.initial_ready,r.fixed_queue_context.initial_ready)&&samePin(cr.leaf_ready,r.fixed_queue_context.ready));
    for(const r0 of r.restored_accepted_objects){
      const now=p.providers[r0.module];
      if(!now){ok("extra_metadata_not_native:"+m+":"+r0.module,extraModules.includes(r0.module)&&!all[r0.module]);continue;}
      ok("original_context_source_pair:"+m+":"+r0.module,r0.source_git_blob===now.source.git_blob&&r0.source_identity.bytes===now.source.bytes&&r0.source_identity.sha256===now.source.sha256);
      ok("original_context_object_pair:"+m+":"+r0.module,r0.object_git_blob===now.object.git_blob&&r0.bytes===now.object.bytes&&r0.sha256===now.object.sha256);
      ok("original_context_copy_only:"+m+":"+r0.module,r0.provider_compilation_or_replay===false);
    }
    idx++;
  }
  const failed=checks.filter(c=>!c.pass);
  return{schema:"P196_QUEUE5_SOURCE_CLOSURE_AUTHOR_CHECKS_V1",status:failed.length?"FAIL":"PASS_STATIC_SOURCE_METADATA_CLOSURE_ONLY",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,rows:checks,native_calls:0,provider_replays:0,inverse_evaluations:0,object_acquisitions:0,qualification:"Checks cover exact text identities, preserved source/audit/contracts, original peer bindings, literal import graph, original recorded four-gate metadata and disabled status. They do not execute Lean, replay providers, evaluate inverse tables, fetch binary objects, or replace independent source/API reviews."};
};
