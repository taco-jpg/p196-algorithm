// Independent static text/JSON review only. No submitted Python/Lean/controller evaluation.

// Inputs are complete immutable blobs listed in INPUTS.json; hashes use the retained textPin/equal helper.

function reviewNative62BoundData(c,H){
 const checks=[],ck=(id,ok,detail)=>checks.push({id,ok:!!ok,...(!ok&&detail!==undefined?{detail}:{})}),eq=(id,a,b)=>ck(id,H.equal(a,b));
 const pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),same=(id,a,b)=>eq(id,pin(a),pin(b));
 const E=c.entries,O=n=>E[n].object,raw=n=>E[n].raw,P=n=>E[n].pin;
 const structural=c.structural,cur=raw("bound_controller"),iv=O("binding_inverse");
 same("binding.parent",iv.parent,structural.controller.pin);same("binding.current",iv.successor,P("bound_controller"));same("binding.current_hash",H.textPin(cur),P("bound_controller"));
 ck("binding.astral_free_offsets",Array.from(structural.controller.raw).length===structural.controller.raw.length&&Array.from(cur).length===cur.length);
 eq("binding.exact_names",iv.operations.map(x=>x.name),["NATIVE62_TARGETS","NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY","NATIVE62_ARCHIVE_TRANSPORT_PIN","NATIVE62_AUTHORITY_PIN","NATIVE62_CANDIDATE_INVENTORY_PIN","NATIVE62_CUSTODY_COUNT","NATIVE62_FROZEN_COHORT_FACTS","NATIVE62_FROZEN_TARGET_COUNT","NATIVE62_MEASURED_REPAIRS_PIN","NATIVE62_PLAN_STATUS","NATIVE62_SOURCE_SELECTION_REVIEW_PIN"]);
 let f=structural.controller.raw;const G={...structural.interface.new_globals};
 for(const [i,o]of iv.operations.entries()){
  ck("binding.forward_site."+i,f.slice(o.offset_chars,o.offset_chars+o.old.length)===o.old);f=f.slice(0,o.offset_chars)+o.new+f.slice(o.offset_chars+o.old.length);
  const m=o.new.match(/^([A-Z0-9_]+)=json\.loads\((.*)\)$/);ck("binding.assignment_only."+i,!!m&&m[1]===o.name&&!o.old.includes("\n")&&!o.new.includes("\n"));if(m)G[o.name]=JSON.parse(JSON.parse(m[2]));
 }
 ck("binding.whole_forward",f===cur);let r=cur;for(let i=iv.operations.length-1;i>=0;i--){const o=iv.operations[i];ck("binding.reverse_site."+i,r.slice(o.offset_chars,o.offset_chars+o.new.length)===o.new);r=r.slice(0,o.offset_chars)+o.old+r.slice(o.offset_chars+o.new.length);}ck("binding.whole_reverse",r===structural.controller.raw);
 for(const item of structural.functions)ck("binding.unchanged_function."+item.label,cur.includes(item.source.raw));ck("binding.unchanged_terminal61_helper",cur.includes(structural.helper.raw));
 eq("binding.pending_four_freezes",iv.pending_root_freeze,["NATIVE62_PLAN_STATUS","NATIVE62_SELECTION_PIN","NATIVE62_CONTINUATION_PIN","NATIVE62_HISTORY_COMMIT_CONFIRMATION_PIN"]);
 eq("binding.disabled_status",G.NATIVE62_PLAN_STATUS,"UNACTIVATED_NATIVE62_ROOT_FREEZE_REQUIRED");
 for(const n of ["NATIVE62_SELECTION_PIN","NATIVE62_CONTINUATION_PIN","NATIVE62_HISTORY_COMMIT_CONFIRMATION_PIN"])eq("binding.unset."+n,G[n],null);
 const I=O("current_inventory"),S=O("current_selection"),T=O("current_intake"),F=O("bound_facts"),A=O("bound_authority"),C=O("bound_continuation"),D=O("bound_descriptor"),U=O("bound_custody"),Q=O("current_admission");
 const known={NATIVE62_CANDIDATE_INVENTORY_PIN:"current_inventory",NATIVE62_AUTHORITY_PIN:"bound_authority",NATIVE62_ARCHIVE_TRANSPORT_PIN:"bound_descriptor",NATIVE62_SOURCE_SELECTION_REVIEW_PIN:"current_admission"};
 for(const [n,k]of Object.entries(known))same("binding.pin."+n,G[n],P(k));
 eq("binding.targets",G.NATIVE62_TARGETS,S.subjects.map(s=>s.source.git_blob));eq("binding.target_count",G.NATIVE62_FROZEN_TARGET_COUNT,71);eq("binding.facts",G.NATIVE62_FROZEN_COHORT_FACTS,F);eq("binding.custody",G.NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,U.pins);eq("binding.custody_count",G.NATIVE62_CUSTODY_COUNT,675);
 same("intake.selection",T.selection,P("current_selection"));same("intake.inventory",T.inventory,P("current_inventory"));same("intake.admission",T.admission,P("current_admission"));same("intake.closure",T.closure,P("current_graph"));
 eq("selection.inventory_subjects",S.subjects,I.subjects);eq("selection.counts",S.counts,I.counts);
 eq("selection.counts_expected",S.counts,{subjects:71,ordered_audits:542,source_bytes:1131729,measured_original61_repairs:4,unchanged_original61_explicit_uninvoked:52,new_mathematical_modules:15,missing_imports:0,cycles:0});
 same("selection.registry",S.accepted_provider_registry,c.registry.pin);same("selection.consumption",S.cumulative_consumption,c.ledger.pin);same("selection.record",S.prior_native61_record,c.record.pin);same("selection.bundle",S.source_bundle,T.bundle);same("selection.authority",S.source_selection_authority,P("current_admission"));same("selection.inventory",S.candidate_inventory,P("current_inventory"));
 const subs=S.subjects,rs=c.registry.object,ls=c.ledger.object.consumed_source_ids,old=c.oldManifest.object.subjects,dis=c.dispositions.object.dispositions;
 const acceptedMap=new Map(rs.map(x=>[x.module,x])),acceptedIds=new Set(rs.map(x=>x.source.git_blob)),consumed=new Set(ls),positions=new Map(subs.map((x,i)=>[x.module,i]));
 ck("selection.unique_modules",positions.size===71);ck("selection.unique_sources",new Set(subs.map(x=>x.source.git_blob)).size===71);eq("selection.audit_sum",subs.reduce((n,x)=>n+x.audits.length,0),542);eq("selection.byte_sum",subs.reduce((n,x)=>n+x.source.bytes,0),1131729);eq("canonical.registry1073",rs.length,1073);eq("canonical.consumed756",ls.length,756);eq("canonical.unique756",consumed.size,756);
 const parts={};for(const s of subs)parts[s.partition]=(parts[s.partition]??0)+1;eq("selection.partition",parts,{measured_repair:4,unchanged_uninvoked:52,new_math:15});
 eq("selection.old_order",subs.filter(s=>s.original61_index!==null).map(s=>s.original61_index),old.map((s,i)=>i).filter(i=>!dis[i].classification.includes("PASS")));
 const expectedRepairs={2:"c9b7538c97e11c05c8e58d1abbaf56ae2a06184a",7:"492b78299ad6b9e8d4edcfbc54e8150241a2e164",37:"7f52b2773342c702dd02a731e42888dcc73595d0",51:"6df38e412bb7086bfb3898e8925cf655cf99c4e1"};
 for(const [i,s]of subs.entries()){
  eq("subject."+i+".index",s.index,i);ck("subject."+i+".unconsumed",!consumed.has(s.source.git_blob));ck("subject."+i+".unaccepted",!acceptedIds.has(s.source.git_blob)&&!acceptedMap.has(s.module));eq("subject."+i+".path",s.relative_source,s.module.replace(/\./g,"/")+".lean");
  for(const imp of s.imports)ck("subject."+i+".import."+imp,imp==="Std"||imp==="Lean"||acceptedMap.has(imp)||(positions.has(imp)&&positions.get(imp)<i));
  if(s.original61_index!==null){
   const j=s.original61_index,o=old[j],d=dis[j];eq("subject."+i+".disposition",s.original61_disposition,d);for(const k of ["module","relative_source","imports","audits"])eq("subject."+i+".old_"+k,s[k],o[k]);
   if(s.partition==="unchanged_uninvoked"){eq("subject."+i+".old_source",s.source,o.source);ck("subject."+i+".explicit_uninvoked",d.classification==="EXPLICIT_UNINVOKED"&&d.raw_status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER"&&d.invocations===0);}
   else{eq("subject."+i+".repair_source",s.source.git_blob,expectedRepairs[j]);eq("subject."+i+".repair_original",s.original_source,o.source);ck("subject."+i+".old_rejected_consumed",d.classification==="CONSUMED_COMPLETE_REJECTED"&&d.invocations===1&&consumed.has(o.source.git_blob));}
  }else ck("subject."+i+".fresh_peer",!!s.source_review_authority&&s.status==="POST_ORIGINAL61_NEW_MATH_UNINVOKED");
 }

 const gr=O("current_graph");eq("graph.counts",gr.counts,{nodes:713,selected:71,accepted:642,project_edges:1492,sdk_edges:32});eq("graph.missing",gr.missing,[]);eq("graph.cycles",gr.cycles,[]);
 const gm=new Map(gr.nodes.map(n=>[n.module,n]));ck("graph.unique713",gm.size===713);
 for(const n of gr.nodes){const a=acceptedMap.get(n.module),s=subs[positions.get(n.module)];ck("graph."+n.module+".authority",!!a!==!!s);if(a){eq("graph."+n.module+".source",n.source,a.source);eq("graph."+n.module+".imports",n.imports,a.imports);eq("graph."+n.module+".object",n.object,a.object);}else if(s){eq("graph."+n.module+".source",n.source,s.source);eq("graph."+n.module+".imports",n.imports,s.imports);}}
 const expectedEdges=gr.nodes.flatMap(n=>n.imports.filter(i=>i.startsWith("P196.")).map(i=>({from:n.module,to:i})));
 eq("graph.exact_project_edges",gr.project_edges.slice().sort((a,b)=>(a.from+"|"+a.to).localeCompare(b.from+"|"+b.to)),expectedEdges.sort((a,b)=>(a.from+"|"+a.to).localeCompare(b.from+"|"+b.to)));
 for(const e of gr.project_edges)ck("graph.edge."+e.from+"->"+e.to,gm.has(e.from)&&gm.has(e.to));
 for(const [name,p]of [["inventory",I.canonical],["intake",T.canonical]]){same("canonical."+name+".registry",p.registry,c.registry.pin);same("canonical."+name+".ledger",p.consumption,c.ledger.pin);}
 same("root_approval.selection",c.rootApproval.object.selection,P("current_selection"));same("root_approval.bundle",c.rootApproval.object.source_bundle,T.bundle);ck("root_approval.not_execution",c.rootApproval.object.source_selection_authorized===true&&c.rootApproval.object.execution_authorized===false&&c.rootApproval.object.activation_authorized_by_this_record===false);
 for(const [label,x]of [["authority",A],["continuation",C]]){same(label+".selection",x.selection,P("current_selection"));same(label+".candidate_inventory",x.candidate_inventory,P("current_inventory"));same(label+".accepted_registry",x.accepted_registry,c.registry.pin);same(label+".consumption",x.cumulative_consumption,c.ledger.pin);same(label+".source_approval",x.root_source_scope_review,c.rootApproval.pin);eq(label+".native61_custody",x.native61_input_custody,U.pins);ck(label+".no_reentry",(label==="authority"?x.unchanged_consumed_source_reentry_authorized:x.unchanged_consumed_reentry_authorized)===false);ck(label+".not_executed",x.execution_performed===false);}
 same("authority.continuation",A.continuation,P("bound_continuation"));same("authority.transport",A.archive_input_transport,P("bound_descriptor"));same("authority.workflow",A.current_workflow_source,structural.workflow.pin);
 eq("authority.generation",A.expected_run_number,62);eq("authority.prior_history_count",A.historical_run_count,61);eq("authority.limits",A.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1,workflow_minutes:65});eq("authority.provider_count",A.accepted_provider_count,1073);eq("authority.consumed_count",A.cumulative_consumed_count,756);eq("authority.selected71",A.selected_source_count,71);eq("authority.audits542",A.ordered_audit_count,542);eq("authority.contract_corrections",A.contract_corrections,[]);eq("authority.current_contract_changes",A.current_contract_changes,[]);
 eq("continuation.targets",C.target_git_blobs,subs.map(s=>s.source.git_blob));eq("continuation.dispositions",C.disposition_counts,{ADOPTED_PROVIDER:20,MEASURED_REPAIR:4,UNCHANGED_UNENTERED:52,POST61_NEW_MATH:15,HELD:0});eq("continuation.new_targets",C.post61_targets,subs.filter(s=>s.partition==="new_math").map(s=>s.source.git_blob));eq("continuation.audit_count",C.audit_count,542);eq("continuation.source_bytes",C.source_bytes,1131729);eq("continuation.global_consumed",C.global_consumed_count,756);eq("continuation.accepted_provider_invocations",C.accepted_provider_invocations,0);
 const oldC=O("prior_continuation"),oldA=O("prior_authority"),oldD=O("prior_descriptor");
 const changedC=["schema","selection","accepted_registry","cumulative_consumption","target_git_blobs","candidate_inventory","measured_repairs","current_source_dispositions","audit_count","source_bytes","disposition_counts","source_review_authorities","source_peer_pins","source_metadata_pins","global_consumed_count","root_source_scope_review","qualification"];
 const changedA=["schema","current_workflow_source","expected_run_number","historical_run_count","archive_input_transport","accepted_provider_count","cumulative_consumed_count","selection","continuation","candidate_inventory","selected_source_count","ordered_audit_count","qualification","accepted_registry","cumulative_consumption","current_source_selection_authority","source_selection_authority","measured_repairs","root_source_scope_review","current_source_dispositions","current_source_review_authorities"];
 const changedD=["schema","script_path","script","workflow_insertion","transport_scope","generation_change","qualification"];
 for(const [label,before,after,allowed]of [["continuation",oldC,C,changedC],["authority",oldA,A,changedA],["descriptor",oldD,D,changedD]])for(const k of Object.keys(before)){ck(label+".old_field_retained."+k,k in after);if(!allowed.includes(k))eq(label+".old_exact."+k,before[k],after[k]);}
 for(const [label,before,after]of [["continuation",oldC,C],["authority",oldA,A]])for(const [k,v]of Object.entries(after.prior_native61_current_bindings))eq(label+".historical_binding."+k,v,before[k]);
 same("descriptor.prior",D.original61_transport,P("prior_descriptor"));same("descriptor.old_script",D.original61_script,oldD.script);same("descriptor.current_script",D.script,structural.transport.pin);eq("descriptor.historical_generation",D.prior_native61_generation_change,oldD.generation_change);eq("descriptor.limits_unchanged",D.limits_unchanged,oldD.limits_unchanged);eq("descriptor.custody",D.native61_input_custody,U.pins);ck("descriptor.no_execution_or_mutation",D.controller_lazy_fetch===false&&D.worktree_replacement===false&&D.ref_updates===false&&D.compiler_invocations===0&&D.provider_invocations===0);
 same("custody.selection",U.source_selection,P("current_selection"));same("custody.parent_controller",U.parent_controller,structural.parent.pin);same("custody.record",U.native61_record,c.record.pin);same("custody.approval",U.root_source_approval,c.rootApproval.pin);eq("custody.count",U.count,U.pins.length);ck("custody.unique675",new Set(U.pins.map(p=>p.git_blob)).size===675);
 const custody=new Map(U.pins.map(p=>[p.git_blob,p]));
 for(const [id,p]of Object.entries({original_controller:structural.parent.pin,record:c.record.pin,registry:c.registry.pin,ledger:c.ledger.pin,approval:c.rootApproval.pin,selection:P("current_selection"),inventory:P("current_inventory"),admission:P("current_admission")}))same("custody.required."+id,custody.get(p.git_blob),p);
 for(const s of subs)same("custody.source."+s.index,custody.get(s.source.git_blob),s.source);
 for(const d of dis)for(const [path,p]of Object.entries(d.files))if(["RECEIPT.json","SOURCE.lean.txt","SOURCE_CONSUMED.json","STDOUT.txt","STDERR.txt","UNINVOKED.json"].includes(path))same("custody.original61."+d.index+"."+path,custody.get(p.git_blob),p);

 const history=O("current_history"),oldHistory=O("history_prior60"),run=O("original_run_raw"),confirm=O("current_confirmation");
 eq("history.count61",history.total_count,61);eq("history.rows61",history.workflow_runs.length,61);eq("history.prior_rows",history.workflow_runs.slice(0,60),oldHistory.workflow_runs);eq("history.new_row",history.workflow_runs[60],run);
 same("history.prior_pin",history.provenance.previous_snapshot,P("history_prior60"));same("history.run_pin",history.provenance.appended_original_metadata,P("original_run_raw"));eq("history.prior_provenance",history.provenance.previous_provenance,oldHistory.provenance);
 ck("history.no_collection_equivalence",history.provenance.collection_attempted===false&&history.provenance.collection_retry_count===0&&history.provenance.live_history_equivalence_claimed===false);
 ck("history.unique61",new Set(history.workflow_runs.map(r=>r.id)).size===61);
 eq("history.original61",[run.id,run.run_number,run.run_attempt,run.status,run.conclusion,run.workflow_id,run.head_sha],[52868908296,61,1,"completed","failure",472486473,"b8f7a2c459c5af1d562e60a01ed7861e8e501750"]);
 eq("confirmation.schema",confirm.schema,"P196_NATIVE62_COMMIT_FILTERED_ORIGINAL61_TERMINAL_CONFIRMATION_V1");eq("confirmation.commit",confirm.commit,run.head_sha);
 const matched=confirm.response.workflow_runs.filter(r=>r.workflow_id===472486473);ck("confirmation.single_expected_workflow",matched.length===1);
 if(matched.length===1)eq("confirmation.terminal",[matched[0].id,matched[0].run_number,matched[0].status,matched[0].conclusion],[run.id,61,"completed","failure"]);
 ck("confirmation.no_collection_retry",confirm.collection_request_count===0&&confirm.collection_retry_count===0&&confirm.commit_filtered_request_count===1&&confirm.commit_filtered_retry_count===0);
 const chain=O("current_chain"),prior=O("ancestry_prior61"),suffix=O("ancestry_prior47"),meta=O("ancestry_new_metadata"),ci=O("chain_binding_inverse"),cb=O("chain_unbound");
 const restored=JSON.parse(JSON.stringify(chain));restored.current_execution_authority=ci.operations[0].before;eq("chain.exact_authority_inverse",restored,cb);
 eq("chain.only_authority_edit",ci.operations.length,1);eq("chain.authority_path",ci.operations[0].path,["current_execution_authority"]);same("chain.authority",chain.current_execution_authority,P("bound_authority"));
 same("chain.inverse_parent",ci.parent,P("chain_unbound"));same("chain.inverse_current",ci.successor,P("current_chain"));same("chain.prior61_pin",chain.prior_native61_ancestry,P("ancestry_prior61"));same("chain.suffix_pin",chain.original47_ancestry,P("ancestry_prior47"));
 eq("chain.actual_counts",[chain.records.length,suffix.records.length,chain.full_record_count],[616,119,735]);ck("chain.bounded",chain.records.length<=640&&suffix.records.length<=128&&chain.full_record_count<=768);
 eq("chain.old570_prefix",chain.records.slice(-570),prior.records);eq("chain.old570_count",chain.preserved_prior61_prefix_count,570);eq("chain.suffix_join",chain.suffix_join_commit,suffix.records[0].commit);eq("chain.prior_suffix",prior.original47_ancestry,chain.original47_ancestry);
 const combined=chain.records.concat(suffix.records);ck("chain.unique_all",new Set(combined.map(r=>r.commit)).size===735);eq("chain.top",chain.checkpoint_parent,chain.records[0].commit);
 for(let i=0;i<combined.length;i++){
  const row=combined[i];ck("chain.row."+i+".identity",/^[a-f0-9]{40}$/.test(row.commit)&&/^[a-f0-9]{40}$/.test(row.tree)&&Array.isArray(row.parents)&&new Set(row.parents).size===row.parents.length);
  eq("chain.row."+i+".url",row.authenticated_url,"https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits/"+row.commit);
  if(i+1<combined.length)ck("chain.row."+i+".next_parent",row.parents.includes(combined[i+1].commit));
 }
 eq("chain.new_metadata_count",meta.captures.length,46);eq("chain.new_metadata_requests",meta.requests,46);eq("chain.new_metadata_retries",meta.retries,0);
 for(let i=0;i<46;i++){
  const m=meta.captures[i],r=chain.records[i],j=JSON.parse(m.full_metadata);same("chain.new_metadata."+i+".hash",H.textPin(m.full_metadata),m.pin);same("chain.new_metadata."+i+".row_pin",m.pin,r.metadata_pin);
  eq("chain.new_metadata."+i+".sha",j.sha,r.commit);eq("chain.new_metadata."+i+".tree",j.tree.sha,r.tree);eq("chain.new_metadata."+i+".all_parents",j.parents.map(p=>p.sha),r.parents);eq("chain.new_metadata."+i+".url",j.url,r.authenticated_url);
 }
 same("chain.capture.metadata",chain.native62_capture.full_metadata,P("ancestry_new_metadata"));same("chain.capture.history",chain.native62_capture.history,P("current_history"));same("chain.capture.confirmation",chain.native62_capture.original61_terminal_confirmation,P("current_confirmation"));same("chain.capture.approval",chain.native62_capture.source_approval,c.rootApproval.pin);
 ck("chain.capture.no_live_claim",chain.native62_capture.live_equivalence_claimed===false&&chain.native62_capture.prior_captures_remain_historical===true);
 for(const n of [54,55,56,57,58,59,60])eq("chain.preserved_count."+n,chain["preserved_prior"+n+"_prefix_count"],prior["preserved_prior"+n+"_prefix_count"]);
 return {schema:"P196_NATIVE62_BOUND_DATA_INDEPENDENT_CHECKS_V1",checks,check_count:checks.length,findings:checks.filter(x=>!x.ok),controller_or_source_evaluations:0};
}

function reviewNative62Template(c,H){
 const checks=[],ck=(id,ok,detail)=>checks.push({id,ok:!!ok,...(!ok&&detail!==undefined?{detail}:{})}),eq=(id,a,b)=>ck(id,H.equal(a,b));
 const pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),same=(id,a,b)=>eq(id,pin(a),pin(b));
 const E=c.entries,O=n=>E[n].object,P=n=>E[n].pin;
 const M=O("bound_manifest"),oldM=c.oldManifest.object,Ob=O("bound_observation"),oldOb=O("prior_observation"),I=O("bound_interface"),Tpl=O("disabled_activation"),Physical=O("bound_map"),S=O("current_selection"),C=O("bound_continuation"),A=O("bound_authority"),Chain=O("current_chain"),History=O("current_history"),F=O("bound_facts");
 const link={controller:"bound_controller",manifest:"bound_manifest",observation:"bound_observation",ancestry:"current_chain",authority:"bound_authority",continuation:"bound_continuation",selection:"current_selection",inventory:"current_inventory",admission:"current_admission",facts:"bound_facts",history:"current_history",terminal_confirmation:"current_confirmation",disabled_activation_template:"disabled_activation"};
 for(const [k,n]of Object.entries(link))same("interface."+k,I[k],P(n));
 same("interface.source_bundle",I.source_bundle,O("current_intake").bundle);same("interface.structural",I.structural_controller,c.structural.controller.pin);same("interface.parent",I.parent_controller,c.structural.parent.pin);
 eq("manifest.schema",M.schema,"P196_NATIVE62_FROZEN_TERMINAL_CONTINUATION_MANIFEST_V1");eq("manifest.subjects",M.subjects,S.subjects);eq("manifest.providers",M.providers,c.registry.object);eq("manifest.provider_count",M.provider_count,1073);eq("manifest.raw_bytes",M.provider_raw_bytes,c.registry.object.reduce((n,p)=>n+p.object.bytes,0));eq("manifest.raw_bytes_fixed",M.provider_raw_bytes,738961256);
 const allowed=["schema","inspected_head","subjects","providers","provider_count","provider_raw_bytes","preparation"];
 for(const k of Object.keys(oldM)){ck("manifest.old_field_retained."+k,k in M);if(!allowed.includes(k))eq("manifest.old_exact."+k,M[k],oldM[k]);}
 eq("manifest.exact_field_set",Object.keys(M).sort(),Object.keys(oldM).sort());eq("manifest.head",M.inspected_head,Chain.checkpoint_parent);eq("manifest.limits",M.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 const prep={schema:"NATIVE62_ORIGINAL61_MEASURED_CONTINUATION",selection:P("current_selection"),continuation:P("bound_continuation"),original61_record:c.record.pin,original61_manifest:c.oldManifest.pin,original61_controller:c.structural.parent.pin,current_execution_authority:P("bound_authority"),archive_input_transport:P("bound_descriptor"),candidate_inventory:P("current_inventory"),current_source_dispositions:S.current_disposition_overlay};
 for(const k of Object.keys(C).filter(k=>k==="historical_control_inventory"||k==="historical_input_custody"||/^native(50|51|52|53|54|55|56|57|58|59|60|61)_input_custody$/.test(k)))prep[k]=C[k];
 eq("manifest.preparation_exact",M.preparation,prep);
 const obLinks={controller:"bound_controller",authenticated_history_snapshot:"current_history",selection_pin:"current_selection",continuation_pin:"bound_continuation",archive_input_transport:"bound_descriptor",current_execution_authority:"bound_authority",evidence_ancestry_pin:"current_chain",history_commit_confirmation:"current_confirmation"};
 for(const[k,n]of Object.entries(obLinks))same("observation."+k,Ob[k],P(n));
 same("observation.registry",Ob.accepted_registry,c.registry.pin);same("observation.ledger",Ob.cumulative_consumption,c.ledger.pin);same("observation.workflow",Ob.workflow_source,c.structural.workflow.pin);
 eq("observation.manifest_sha",Ob.manifest_sha256,P("bound_manifest").sha256);eq("observation.targets",Ob.target_git_blobs,S.subjects.map(s=>s.source.git_blob));eq("observation.run_ids",Ob.historical_run_ids,oldOb.historical_run_ids.concat([52868908296]));eq("observation.next_number",Ob.expected_next_run_number,62);
 eq("observation.history_set",Ob.historical_run_ids.slice().sort(),History.workflow_runs.map(r=>r.id).sort());ck("observation.all61_completed_once",History.workflow_runs.every(r=>r.workflow_id===472486473&&r.run_attempt===1&&r.status==="completed"));
 ck("observation.offline_retry_qualification",Ob.live_history_claimed===false&&Ob.history_api_retry_performed===false&&Ob.api_retry_performed===(Ob.history_api_retry_performed||Ob.ancestry_metadata_retry_performed)&&Ob.history_collection_attempted===false&&Ob.history_collection_attempt_count===0&&Ob.history_collection_succeeded===false&&Ob.history_collection_retry_count===0&&Ob.history_collection_failure===null);
 ck("observation.author_disabled",Ob.root_freeze_required===true&&Ob.preparation_status==="AUTHOR_BOUND_NATIVE62_ROOT_FREEZE_REQUIRED");
 same("observation.preparation.controller",Ob.preparation.controller,P("bound_controller"));same("observation.preparation.manifest",Ob.preparation.manifest,P("bound_manifest"));eq("observation.preparation.counts",[Ob.preparation.accepted_before,Ob.preparation.consumed_before,Ob.preparation.selected_sources,Ob.preparation.ordered_audits],[1073,756,71,542]);
 const obChanged=["manifest_sha256","target_git_blobs","workflow_source","current_execution_authority","controller","historical_run_ids","expected_next_run_number","authenticated_history_snapshot","accepted_registry","cumulative_consumption","selection_pin","continuation_pin","archive_input_transport","evidence_ancestry_pin","capture_retrieval_qualification","preparation","history_commit_confirmation","root_freeze_required","preparation_status","current_source_qualification","root_source_scope_review","current_source_review_authorities"];
 for(const k of Object.keys(oldOb)){ck("observation.old_field_retained."+k,k in Ob);if(!obChanged.includes(k))eq("observation.old_exact."+k,Ob[k],oldOb[k]);}
 for(const[k,v]of Object.entries(Ob.prior_native61_current_bindings))eq("observation.prior_binding."+k,v,oldOb[k]);
 eq("template.schema",Tpl.schema,"P196_ROOT_NATIVE62_ACTIVATION_V1");ck("template.disabled",Tpl.root_authorized_original===false&&Tpl.expected_plan_parent===null&&Tpl.status==="DISABLED_TEMPLATE_ROOT_FREEZE_AND_STAGING_REQUIRED");
 const tpLinks={offline_history_pin:"bound_observation",selection_pin:"current_selection",continuation_pin:"bound_continuation",archive_input_transport:"bound_descriptor",current_execution_authority:"bound_authority"};
 for(const[k,n]of Object.entries(tpLinks))same("template."+k,Tpl[k],P(n));eq("template.targets",Tpl.target_git_blobs,S.subjects.map(s=>s.source.git_blob));eq("template.manifest_sha",Tpl.manifest_sha256,P("bound_manifest").sha256);eq("template.predecessor",[Tpl.previous_original_run,Tpl.previous_original_job],[52868908296,163669065132]);
 const entries=Physical.entries,paths=new Map(entries.map(e=>[e.path,e])),shas=new Set(entries.map(e=>e.sha)),custodyEntries=entries.filter(e=>e.path.startsWith(I.paths.input_custody));
 eq("map.count",entries.length,3550);eq("map.count_declared",Physical.count,entries.length);eq("map.custody3432",custodyEntries.length,3432);eq("map.custody_count_declared",Physical.input_custody_blob_count,custodyEntries.length);ck("map.unique_paths",paths.size===entries.length);ck("map.no_activation",!paths.has(I.paths.activation)&&Physical.activation_path_excluded===I.paths.activation);
 for(const [i,e]of entries.entries())ck("map.entry."+i,e.mode==="100644"&&e.type==="blob"&&/^[a-f0-9]{40}$/.test(e.sha)&&!e.path.startsWith("/")&&!e.path.split("/").some(x=>x===".."||x===""));
 for(const e of custodyEntries)eq("map.custody_filename."+e.sha,e.path,I.paths.input_custody+e.sha+".blob");
 for(const[k,v]of Object.entries(C))if((k==="historical_input_custody"||/^native\d+_input_custody$/.test(k))&&Array.isArray(v))for(const p of v)ck("map.required_custody."+k+"."+p.git_blob,shas.has(p.git_blob));
 for(const s of S.subjects)ck("map.source."+s.index,shas.has(s.source.git_blob));
 for(const r of Chain.records.concat(O("ancestry_prior47").records))ck("map.ancestry_metadata."+r.commit,shas.has(r.metadata_pin.git_blob));
 for(const [label,n]of Object.entries(link))ck("map.current_input."+label,shas.has(P(n).git_blob),{pin:P(n).git_blob});
 ck("map.intake_index_is_metadata_only",!c.structural.functions.some(x=>/get_blob\([^\n]*\bintake\b/.test(x.source.raw)));
 const pathPins={controller:P("bound_controller"),manifest:P("bound_manifest"),observation:P("bound_observation"),ancestry:P("current_chain"),authority:P("bound_authority"),continuation:P("bound_continuation"),activation_template:P("disabled_activation"),workflow:c.structural.workflow.pin,transport:c.structural.transport.pin};
 for(const[k,p]of Object.entries(pathPins))eq("map.literal_path."+k,paths.get(I.paths[k])?.sha,p.git_blob);
 eq("map.four_root_overrides",Physical.root_frozen_overrides_required,[I.paths.controller,I.paths.manifest,I.paths.observation,I.paths.ancestry]);
 same("map.interface",Physical.interface,P("bound_interface"));ck("map.no_mutation",Physical.execution_performed===false&&Physical.ref_mutations===0);
 const expectedFreeze=[{name:"NATIVE62_PLAN_STATUS",before:"UNACTIVATED_NATIVE62_ROOT_FREEZE_REQUIRED",after:"ROOT_FROZEN_NATIVE62_TERMINAL_CONTINUATION"},{name:"NATIVE62_SELECTION_PIN",before:null,after:P("current_selection")},{name:"NATIVE62_CONTINUATION_PIN",before:null,after:P("bound_continuation")},{name:"NATIVE62_HISTORY_COMMIT_CONFIRMATION_PIN",before:null,after:P("current_confirmation")}];
 eq("freeze.exact_four_assignments",I.root_freeze_assignments,expectedFreeze);
 let predicted=E.bound_controller.raw;for(const e of expectedFreeze){const before=e.name+"=json.loads("+JSON.stringify(JSON.stringify(e.before))+")",after=e.name+"=json.loads("+JSON.stringify(JSON.stringify(e.after))+")";ck("freeze.unique_site."+e.name,predicted.split(before).length===2);predicted=predicted.replace(before,after);}
 return {schema:"P196_NATIVE62_TEMPLATE_AND_CUSTODY_INDEPENDENT_CHECKS_V1",checks,check_count:checks.length,findings:checks.filter(x=>!x.ok),predicted_root_frozen:H.textPin(predicted),predicted_root_frozen_text:predicted,controller_or_source_evaluations:0};
}

function reviewNative62Metadata(c,H,extra){
 const checks=[],ck=(id,ok)=>checks.push({id,ok:!!ok}),eq=(id,a,b)=>ck(id,H.equal(a,b)),clone=v=>JSON.parse(JSON.stringify(v));
 const E=c.entries,Api=extra.api.object,Inv=extra.inverse.object,Index=extra.index.object,Final=extra.finalMap.object,Old=extra.oldMap.object;
 const docs=[...Object.values(E),c.registry,c.ledger,c.record,c.oldManifest,c.rootApproval,c.structural.parent,c.structural.controller,c.structural.wholeInverse,c.structural.transport,c.structural.workflow,c.structural.transportInverse,...Object.values(extra)].filter(x=>x&&x.pin&&typeof x.raw==="string");
 const bySha=new Map(docs.map(x=>[x.pin.git_blob,x]));
 const canonicalPin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const same=(id,a,b)=>eq(id,canonicalPin(a),canonicalPin(b));
 const get=(o,path)=>path.reduce((v,k)=>v[k],o);
 const set=(o,path,v,present)=>{let q=o;for(const k of path.slice(0,-1))q=q[k];if(present)q[path.at(-1)]=clone(v);else delete q[path.at(-1)];};
 const json=o=>JSON.stringify(o,null,2)+"\n";
 eq("inverse.six_documents",Inv.records.length,6);
 eq("inverse.operation_counts",Inv.records.map(r=>r.operation_count),[11,33,38,7,34,1]);
 for(const r of Inv.records){
  const before=bySha.get(r.parent.git_blob),after=bySha.get(r.successor.git_blob);
  ck("inverse.present."+r.name,!!before&&!!after); if(!before||!after)continue;
  same("inverse.parent_pin."+r.name,H.textPin(before.raw),r.parent);same("inverse.successor_pin."+r.name,H.textPin(after.raw),r.successor);
  const fw=clone(before.object),rev=clone(after.object);
  eq("inverse.count."+r.name,r.operations.length,r.operation_count);
  for(const [i,op]of r.operations.entries()){
   ck("inverse.top_level."+r.name+"."+i,op.path.length===1);
   for(const side of ["before","after"]){
    const spec=op[side],entry=side==="before"?before:after;
    ck("inverse.presence."+r.name+"."+i+"."+side,Boolean(Object.hasOwn(entry.object,op.path[0]))===spec.present);
    if(spec.present){same("inverse.reference."+r.name+"."+i+"."+side,spec.document,entry.pin);eq("inverse.path."+r.name+"."+i+"."+side,spec.path,op.path);}
   }
   if(op.before.present)eq("inverse.forward_before."+r.name+"."+i,get(fw,op.path),get(before.object,op.before.path));
   set(fw,op.path,op.after.present?get(after.object,op.after.path):null,op.after.present);
  }
  for(const [i,op]of [...r.operations].reverse().entries()){
   if(op.after.present)eq("inverse.reverse_before."+r.name+"."+i,get(rev,op.path),get(after.object,op.after.path));
   set(rev,op.path,op.before.present?get(before.object,op.before.path):null,op.before.present);
  }
  eq("inverse.whole_forward_bytes."+r.name,json(fw),after.raw);eq("inverse.whole_reverse_bytes."+r.name,json(rev),before.raw);
 }
 const sources=[c.structural.helper,...c.structural.functions.map(x=>x.source)];
 eq("api.seven_functions",Api.new_functions.length,7);
 for(const [i,r]of Api.new_functions.entries()){
  const s=sources[i];same("api.function_pin."+i,r.source,s.pin);eq("api.whole_function."+i,r.full_source,s.raw);ck("api.function_embedded."+i,E.bound_controller.raw.includes(s.raw));same("api.function_hash."+i,H.textPin(r.full_source),s.pin);
 }
 const globals=Object.entries(Api.new_generation_globals),lines=E.bound_controller.raw.split("\n");
 eq("api.globals_count",globals.length,55);
 for(const [name,value]of globals){const found=lines.filter(l=>l.startsWith(name+"=json.loads("));eq("api.global_unique."+name,found.length,1);if(found.length===1){const s=found[0].slice((name+"=json.loads(").length,-1);eq("api.global_value."+name,JSON.parse(JSON.parse(s)),value);}}
 const links={manifest:"bound_manifest",observation:"bound_observation",ancestry:"current_chain",authority:"bound_authority",continuation:"bound_continuation",source_selection:"current_selection",candidate_inventory:"current_inventory",admission:"current_admission",history:"current_history",terminal_confirmation:"current_confirmation"};
 for(const [a,b]of Object.entries(links))same("api.current."+a,Api.current_inputs[a],E[b].pin);
 same("api.root_approval",Api.current_inputs.root_source_approval,c.rootApproval.pin);same("api.bundle",Api.current_inputs.source_bundle,E.current_intake.object.bundle);
 same("api.parent_controller",Api.parent_controller,c.structural.parent.pin);same("api.controller",Api.controller,E.bound_controller.pin);same("api.interface",Api.interface,E.bound_interface.pin);
 eq("api.freeze",Api.root_freeze_contract,E.bound_interface.object.root_freeze_assignments);same("api.activation",Api.disabled_template,E.disabled_activation.pin);
 same("api.inverse.structural",Api.inverse_authorities.structural,c.structural.index.inverse);same("api.inverse.binding",Api.inverse_authorities.data_binding,E.binding_inverse.pin);same("api.inverse.metadata",Api.inverse_authorities.referenced_metadata,extra.inverse.pin);same("api.inverse.transport",Api.inverse_authorities.transport,c.structural.transportInverse.pin);
 eq("api.scope",Api.scope,{subjects:71,audits:542,source_bytes:1131729,accepted_providers:1073,consumed:756,uninvoked:52,repairs:4,new_math:15});
 ck("api.no_execution",Object.values(Api.no_execution).every(n=>n===0));
 same("index.api",Index.api,extra.api.pin);same("index.interface",Index.interface,E.bound_interface.pin);same("index.final_map",Index.physical_map,extra.finalMap.pin);
 same("map.parent",Final.parent_map,extra.oldMap.pin);same("map.api",Final.complete_author_api,extra.api.pin);
 const newPaths=new Map(Final.entries.map(e=>[e.path,e]));
 for(const e of Old.entries)eq("map.inherited."+e.path,newPaths.get(e.path),e);
 eq("map.additional_paths",Final.entries.length-Old.entries.length,36);eq("map.additional_custody",Final.input_custody_blob_count-Old.input_custody_blob_count,18);
 eq("index.scope",[Index.counts.subjects,Index.counts.audits,Index.counts.source_bytes,Index.counts.unchanged_uninvoked,Index.counts.measured_repairs,Index.counts.new_math],[71,542,1131729,52,4,15]);
 eq("index.ancestry",[Index.current_capture.prefix,Index.current_capture.suffix,Index.current_capture.total],[616,119,735]);eq("index.bounds",Index.current_capture.limits,{prefix:640,suffix:128,total:768});
 eq("index.no_live_equivalence",Index.current_capture.final_live_equivalence,false);
 return {schema:"P196_NATIVE62_METADATA_INVERSE_AND_FINAL_API_INDEPENDENT_CHECKS_V1",checks,check_count:checks.length,findings:checks.filter(x=>!x.ok),source_or_control_evaluations:0,physical_availability_claimed:false};
}

function reviewNative62RootFreeze(c,H,R){
 const checks=[],ck=(id,ok)=>checks.push({id,ok:!!ok}),eq=(id,a,b)=>ck(id,H.equal(a,b)),clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n",pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),same=(id,a,b)=>eq(id,pin(a),pin(b));
 const E=c.entries,F=R.freeze.object,D=R.data.object,C=R.chain.object,O=R.observation.object,M=R.manifest.object;
 same("freeze.parent",F.parent,E.bound_controller.pin);same("freeze.successor",F.successor,R.controller.pin);
 eq("freeze.operation_count",F.operation_count,4);eq("freeze.names",F.operations.map(x=>x.name),E.bound_interface.object.root_freeze_assignments.map(x=>x.name));
 let forward=E.bound_controller.raw,reverse=R.controller.raw;
 for(const [i,op]of F.operations.entries()){
  const expected=E.bound_interface.object.root_freeze_assignments[i];
  eq("freeze.before_assignment."+i,op.before,expected.name+"=json.loads("+JSON.stringify(JSON.stringify(expected.before))+")");
  eq("freeze.after_assignment."+i,op.after,expected.name+"=json.loads("+JSON.stringify(JSON.stringify(expected.after))+")");
  ck("freeze.unique_forward."+i,forward.split(op.before).length===2);forward=forward.replace(op.before,op.after);
 }
 for(const [i,op]of [...F.operations].reverse().entries()){ck("freeze.unique_reverse."+i,reverse.split(op.after).length===2);reverse=reverse.replace(op.after,op.before);}
 eq("freeze.whole_forward",forward,R.controller.raw);eq("freeze.whole_reverse",reverse,E.bound_controller.raw);same("freeze.predicted_pin",R.predicted,R.controller.pin);
 ck("freeze.not_activation",F.activation===false&&F.execution_count===0);same("freeze.same_selection",F.source_selection,E.current_selection.pin);
 const pairs={manifest:[E.bound_manifest,R.manifest],observation:[E.bound_observation,R.observation],ancestry:[E.current_chain,R.chain]};
 eq("data.three_documents",D.operations.map(o=>o.label),["manifest","observation","ancestry"]);
 for(const op of D.operations){
  const [before,after]=pairs[op.label];same("data.before."+op.label,op.before,before.pin);same("data.after."+op.label,op.after,after.pin);
  const fw=clone(before.object),rv=clone(after.object);
  for(const [i,f]of op.fields.entries()){
   ck("data.before_presence."+op.label+"."+i,Object.hasOwn(before.object,f.key)===Object.hasOwn(f,"before"));
   if(Object.hasOwn(f,"before"))eq("data.before_value."+op.label+"."+i,fw[f.key],f.before);
   eq("data.after_value."+op.label+"."+i,after.object[f.key],f.after);fw[f.key]=clone(f.after);
  }
  for(const f of [...op.fields].reverse())if(Object.hasOwn(f,"before"))rv[f.key]=clone(f.before);else delete rv[f.key];
  eq("data.whole_forward."+op.label,json(fw),after.raw);eq("data.whole_reverse."+op.label,json(rv),before.raw);
 }
 same("data.freeze_inverse",D.controller_inverse,R.freeze.pin);same("data.same_selection",D.source_selection_unchanged,E.current_selection.pin);eq("data.compiler_count",D.compiler_invocations,0);
 const oldC=E.current_chain.object;eq("chain.preserved_all616",C.records.slice(8),oldC.records);eq("chain.counts",[C.records.length,C.prefix_record_count,C.suffix_record_count,C.full_record_count],[624,624,119,743]);
 ck("chain.bounds",C.prefix_record_count<=640&&C.suffix_record_count<=128&&C.full_record_count<=768);same("chain.prior",C.prior_native62_author_ancestry,E.current_chain.pin);eq("chain.preserved_count",C.preserved_native62_author_prefix_count,616);
 const allowedChain=["checkpoint_parent","records","prefix_record_count","full_record_count"];
 for(const k of Object.keys(oldC))if(!allowedChain.includes(k))eq("chain.old_field."+k,C[k],oldC[k]);
 eq("chain.head",C.checkpoint_parent,C.records[0].commit);eq("chain.capture",C.native62_root_stage_capture,{head:C.checkpoint_parent,new_metadata_requests:8,metadata_retries:0,history_collection_requests:0,history_collection_retries:0,all_prior_records_preserved:true,live_equivalence_claimed:false});
 for(let i=0;i<8;i++){
  const row=C.records[i],meta=R.metadata[i],actual=meta.object;same("chain.metadata_pin."+i,meta.pin,row.metadata_pin);
  eq("chain.metadata_commit."+i,actual.sha,row.commit);eq("chain.metadata_tree."+i,actual.tree.sha,row.tree);eq("chain.metadata_parents."+i,actual.parents.map(p=>p.sha),row.parents);eq("chain.metadata_url."+i,actual.url,row.authenticated_url);
  ck("chain.authenticated_repo."+i,actual.url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits/"+row.commit);
  ck("chain.link."+i,row.parents.includes(C.records[i+1].commit));
 }
 eq("manifest.only_head_changed",{...M,inspected_head:E.bound_manifest.object.inspected_head},E.bound_manifest.object);eq("manifest.head",M.inspected_head,C.checkpoint_parent);
 same("observation.frozen_controller",O.controller,R.controller.pin);same("observation.ancestry",O.evidence_ancestry_pin,R.chain.pin);eq("observation.manifest_hash",O.manifest_sha256,R.manifest.pin.sha256);
 same("observation.preparation_controller",O.preparation.controller,R.controller.pin);same("observation.preparation_manifest",O.preparation.manifest,R.manifest.pin);
 eq("observation.freeze_status",O.root_freeze_required,false);eq("observation.status",O.preparation_status,"ROOT_FROZEN_NATIVE62_STAGED_PENDING_ACTIVATION");
 const changed=["manifest_sha256","controller","evidence_ancestry_pin","capture_retrieval_qualification","preparation","root_freeze_required","preparation_status"];
 for(const k of Object.keys(E.bound_observation.object))if(!changed.includes(k))eq("observation.old_field."+k,O[k],E.bound_observation.object[k]);
 for(const k of Object.keys(E.bound_observation.object.preparation))if(!["controller","manifest","status","checkpoint"].includes(k))eq("observation.preparation_old."+k,O.preparation[k],E.bound_observation.object.preparation[k]);
 eq("observation.preparation_checkpoint",O.preparation.checkpoint,"CP512");eq("custody.prior46_materialized",R.materialization.length,46);for(const r of R.materialization)ck("custody.prior_member."+r.index,r.readback&&r.exact);
 return {schema:"P196_NATIVE62_ROOT_FREEZE_AND_EXTERNAL_CAPTURE_INDEPENDENT_CHECKS_V1",checks,check_count:checks.length,findings:checks.filter(x=>!x.ok),root_frozen:R.controller.pin,ancestry_counts:{prefix:624,suffix:119,total:743},known_missing_metadata_materialization:{prior:46,new:8,whole_readback_verified:true},physical_stage_readback_performed_by_reviewer:false,source_or_controller_evaluations:0};
}
