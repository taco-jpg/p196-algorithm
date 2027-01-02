function validateNative39AuthorityComponent(d,H,block,builder){
 const checks=[],findings=[],D=k=>JSON.parse(d.documents[k].raw),E=(name,x,y)=>{const pass=H.equal(x,y);checks.push({name,pass});if(!pass)findings.push({name});},T=(n,x)=>E(n,x,true);
 const a=D("adoption38"),p=D("providers203"),c=D("current1146"),r=D("ratification38"),oldp=D("prior_providers198"),oldc=D("prior_current1137"),m=D("prior_manifest38"),o=D("observation"),k=D("custody"),inv=D("inventory"),rb=D("member_readback"),ir=D("initial_member_readback"),ph=D("physical_readback"),comp=D("companion_readback"),ar=D("adopter_result"),ae=D("adopter_entry"),ac=D("adopter_receipt"),ap=D("adopter_peer"),am=D("adopter_input_map"),post=D("postcheck");
 for(const [role,w] of Object.entries(d.documents)){E("whole."+role,H.textPin(w.raw),w.pin);T("JSON."+role,D(role)!==null);E("role."+role,d.baseline[d.document_baseline_roles[role]],w.pin);}
 const rel=[
 ["prior.schema",m.schema,"P196_FINITE196_NATIVE38_MANIFEST_V1"],
 ["prior.current",m.current_consumption,{authority:d.baseline.current1137,count:1137,excluded_source_ids:oldc.excluded_source_ids}],
 ["prior.providers",m.baseline.actual198,d.baseline.actual198],
 ["prior.adoption",m.baseline.native37_adoption,d.baseline.native37_adoption],
 ["prior.ratification",m.baseline.native37_ratification,d.baseline.native37_ratification],
 ["prior.counts",m.counts,{copied_providers:198,copied_object_bytes:109550152,new_sources:12,source_bytes:171762,drivers:12,driver_bytes:21834,public_types:26,ordered_audits:26}],
 ["adoption.schema",a.schema,"P196_FINITE196_NATIVE38_ROOT_ADOPTION_V1"],
 ["adoption.status",a.status,"VERIFIED_COMPLETE_NATIVE38_PARTITION"],
 ["adoption.prior",a.prior_actual198,d.baseline.actual198],
 ["adoption.prior_adoption",a.prior_adoption,d.baseline.native37_adoption],
 ["adoption.closed",[a.comparisons,a.findings,a.complete_batch,a.prior_provider_scopes_unchanged,a.provider_recompilations],[1528,[],true,true,0]],
 ["adoption.counts",[a.original_provider_count,a.provider_count_after_admission,a.new_original_object_bytes],[198,203,3997984]],
 ["dispositions.observer",a.source_dispositions,o.source_dispositions],
 ["dispositions.manifest",a.source_dispositions.map(x=>({index:x.index,module:x.module,source:x.source})),m.build_order.map((x,index)=>({index,module:x.module,source:x.source}))],
 ["consumed.rows",a.consumed,a.source_dispositions.filter(x=>x.consumed===true)],
 ["consumed.indexes",a.consumed.map(x=>x.index),[0,1,2,3,5,6,7,8,9]],
 ["rejected.indexes",a.rejected_sources.map(x=>x.index),[0,1,8,9]],
 ["source_rejected.indexes",a.source_rejected_only.map(x=>x.index),[8,9]],
 ["uninvoked.indexes",a.uninvoked.map(x=>x.index),[4,10,11]],
 ["unresolved",[a.unresolved_sources,a.no_source_entry],[[],[]]],
 ["admitted.indexes",a.source_and_type_admissions.map(x=>x.index),[2,3,5,6,7]],
 ["held.indexes",a.held_source_objects.map(x=>x.index),[0,1]],
 ["held.bytes",a.held_source_objects.reduce((s,x)=>s+x.object.bytes,0),2528296],
 ["held.replay",a.held_source_recompilation_authorized,false],
 ["provider.schema",p.schema,"P196_ACTUAL203_QUALIFIED_PROVIDER_TABLE_V1"],
 ["provider.status",p.status,"ACTUAL_COMPLETE_FINITE196_NATIVE38_PARTITION_ADOPTED"],
 ["provider.retained",p.retained_actual198,d.baseline.actual198],
 ["provider.adoption",p.adoption,d.baseline.native38_adoption],
 ["provider.current",p.current1146,d.baseline.current1146],
 ["provider.first198",p.providers.slice(0,198),oldp.providers],
 ["provider.append5",p.providers.slice(198),a.source_and_type_admissions],
 ["provider.count",p.providers.length,203],
 ["provider.distinct_modules",new Set(p.providers.map(x=>x.module)).size,203],
 ["provider.distinct_sources",new Set(p.providers.map(x=>x.source.git_blob)).size,203],
 ["provider.bytes",p.providers.reduce((s,x)=>s+x.object.bytes,0),113548136],
 ["provider.binary_outer",p.binary_full_readback,{prior198:oldp.binary_full_readback,native38:a.binary_full_readback}],
 ["provider.counts",p.counts,{prior_qualified:198,new_source_and_type_admissions:5,providers:203,total_object_bytes:113548136,new_object_bytes:3997984,new_public_types:17,new_ordered_audits:17}],
 ["current.schema",c.schema,"P196_CURRENT_ORIGINAL1146_CONSUMPTION_V1"],
 ["current.status",c.status,"ROOT_ADOPTED_CURRENT_EXACT1146"],
 ["current.prior",c.prior_context,d.baseline.current1137],
 ["current.prior_count",c.prior_count,1137],
 ["current.adoption",c.native38_adoption,d.baseline.native38_adoption],
 ["current.observation",c.native38_observation,d.baseline.native38_observation],
 ["current.inventory",c.native38_inventory,d.baseline.native38_inventory],
 ["current.entered",c.entered_native38,a.consumed],
 ["current.entered_count",c.entered_native38_count,9],
 ["current.uninvoked",c.native38_uninvoked,a.uninvoked],
 ["current.union",c.excluded_source_ids,[...new Set([...oldc.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])].sort()],
 ["current.count",[c.count,new Set(c.excluded_source_ids).size],[1146,1146]],
 ["current.execution",[c.source_or_provider_or_audit_execution_by_author,c.historical_registry_or_ledger_writes,c.original_endpoint_requests],[0,0,0]],
 ["ratification.schema",r.schema,"P196_NATIVE38_ROOT_RATIFICATION_V1"],
 ["ratification.status",r.status,"ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS"],
 ["ratification.prior",r.prior_authority,{providers198:d.baseline.actual198,current1137:d.baseline.current1137,adoption37:d.baseline.native37_adoption,ratification37:d.baseline.native37_ratification,object_bytes:109550152}],
 ["ratification.outputs",r.actual_authority,{adoption:d.baseline.native38_adoption,current:d.baseline.current1146,providers:d.baseline.actual203}],
 ["ratification.origin",r.origin,a.origin],
 ["ratification.open",[r.original196,r.unrestricted_all_N_DFA],["OPEN","OPEN"]],
 ["observer.schema",o.schema,"P196_FINITE196_NATIVE38_OBSERVATION_V1"],
 ["observer.status",o.status,"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES"],
 ["observer.counts",[o.comparisons,o.checks.length,o.restored_providers,o.selected_sources,o.admitted_candidates.length,o.admitted_source_count,o.admitted_full_types,o.admitted_ordered_audits,o.current_member_count],[1528,1528,198,12,5,5,17,17,121]],
 ["observer.flags",[o.complete_batch,o.all_current_members_read,o.findings,o.actual_native_or_provider_execution_by_observer,o.old_original_endpoint_requests],[true,true,[],0,0]],
 ["inventory.counts",[inv.file_count,inv.files.length,inv.unique_blob_count,new Set(inv.files.map(x=>x.pin.git_blob)).size,inv.total_bytes,inv.files.reduce((s,x)=>s+x.pin.bytes,0)],[121,121,103,103,7427868,7427868]],
 ["readback.counts",[rb.whole_text_members,rb.whole_binary_members,rb.total_members,rb.total_bytes,rb.binary_checks.length],[109,12,121,7427868,12]],
 ["readback.origin",rb.origin,a.origin],
 ["readback.pins",[rb.inventory,rb.result,rb.text_readback,rb.checkpoint_readback],[d.baseline.native38_inventory,d.baseline.native38_original_result,d.baseline.native38_initial_member_readback,d.baseline.native38_raw_evidence_checkpoint_readback]],
 ["readback.commit",rb.commit,d.baseline.native38_raw_evidence_checkpoint],
 ["initial.counts",[ir.whole_text_members,ir.binary_members_pending_physical_base64_read,ir.checks.length,ir.checks.filter(x=>x.text_readback===true).length,ir.checks.filter(x=>x.text_readback===null).length],[109,0,121,109,12]],
 ["initial.origin",ir.origin,a.origin],
 ["initial.inventory",ir.inventory,d.baseline.native38_inventory],
 ["initial.tree",ir.raw_tree,inv.raw_tree],
 ["custody.keys",Object.keys(k.documents).sort(),["run","jobs","result","inventory","activation"].sort()],
 ["observer.keys",Object.keys(o.documents).sort(),["run","jobs","result","inventory","activation","custody"].sort()],
 ["custody.projection",k.documents,Object.fromEntries(["run","jobs","result","inventory","activation"].map(n=>[n,o.documents[n]]))],
 ["custody.separate_pin",o.documents.custody,d.baseline.native38_custody],
 ["custody.result_record",k.result_record,{pin:d.baseline.native38_original_result,result:D("original_result")}],
 ["custody.pins",[k.complete_member_readback,k.physical_checkpoint,k.physical_path_readback],[d.baseline.native38_member_readback,d.baseline.native38_raw_evidence_checkpoint,d.baseline.native38_raw_evidence_checkpoint_readback]],
 ["custody.flags",[k.complete_current_member_access,k.original_job_log_requests,k.source_compiler_invocations_by_custody,k.type_compiler_invocations_by_custody],[true,1,0,0]],
 ["adopter.map_roles",Object.keys(am.documents).length,38],
 ["adopter.peer_counts",[ap.comparisons,ap.findings],[2574,[]]],
 ["adopter.result_schema",ar.schema,"P196_FINITE196_NATIVE38_ADOPTION_BUILDER_RESULT_V1"],
 ["adopter.result_status",ar.status,"DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION"],
 ["adopter.counts",[ac.actual_invocations,ac.complete_results,ac.valid_results,ar.complete_batch],[1,1,1,true]],
 ["adopter.execution",ar.execution,{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0}],
 ["adopter.receipt_execution",ac.execution,ar.execution],
 ["adopter.outputs",ac.outputs,r.actual_authority],
 ["postcheck.status",[post.status,post.comparisons,post.findings,post.actual_builder_invocations],["PASS",44,[],1]],
 ["postcheck.outputs",post.outputs,r.actual_authority],
 ["fresh.counts",[d.selected_targets.length,d.selected_targets.reduce((s,x)=>s+x.source.bytes,0),d.selected_targets.reduce((s,x)=>s+x.driver.bytes,0),d.selected_targets.reduce((s,x)=>s+x.public_types,0),d.selected_targets.reduce((s,x)=>s+x.audits,0)],[6,67060,9904,11,11]]
 ];
 for(const x of rel)E(...x);
 for(const x of a.source_and_type_admissions){
  const y=o.admitted_candidates.find(z=>z.index===x.index),t=m.build_order[x.index];
  for(const f of ["index","module","source","driver","object","object_member","type_object_member","printed_axioms"])E("admission."+x.index+"."+f,x[f],y[f]);
  E("admission."+x.index+".status",x.status,"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
  E("admission."+x.index+".origin",x.original_run,a.origin);
  for(const [field,target] of [["source","source"],["source_API","api"],["source_peer","peer"],["imports","imports"]])E("admission."+x.index+".selected."+field,x[field],t[target]);
  E("admission."+x.index+".driver",x.driver,t.public_type_audit.source);E("admission."+x.index+".types",x.public_types,t.public_type_audit.public_type_count);
  E("admission."+x.index+".audit_source",x.ordered_source_audits,t.audits);E("admission."+x.index+".audit_type",x.ordered_type_audits,x.ordered_source_audits);E("admission."+x.index+".audit_observed",x.ordered_source_audits,y.ordered_audits);
  E("admission."+x.index+".printed_names",x.printed_axioms.map(z=>z.declaration),x.ordered_source_audits);T("admission."+x.index+".axioms",x.printed_axioms.every(z=>z.axioms.every(q=>["propext","Classical.choice","Quot.sound"].includes(q))));
 }
 for(const x of a.held_source_objects){const h=D("held_qualified_"+x.index);E("held."+x.index+".flags",[x.admitted,x.source_consumed,x.source_replay_authorized],[false,true,false]);E("held."+x.index+".source",h.source,x.source);E("held."+x.index+".object",h.original.candidate_object,x.object);E("held."+x.index+".status",[h.status,h.usable_fresh_object,h.original.status,h.original.exit_code,h.imported_type_audit.status],["IMPORT_TYPE_AUDIT_REJECTED",false,"PASS",0,"REJECTED"]);T("held."+x.index+".type_failure",h.imported_type_audit.exit_code!==0);T("held."+x.index+".unadmitted",!p.providers.some(y=>y.source.git_blob===x.source.git_blob));}
 const oe=D("observer_entry"),or=D("observer_receipt"),op=D("observer_peer");
 for(const f of ["source","plan","input","peer"])E("observer.entry_receipt."+f,oe[f],or[f]);
 for(const [field,key] of [["source","native38_observer"],["plan","native38_observer_plan"],["input","native38_observer_input"]]){E("observer.binding."+field,oe[field],d.baseline[key]);E("observer.peer."+field,op[field],oe[field]);}
 E("observer.receipt_result",or.observation,d.baseline.native38_observation);E("observer.receipt_origin",or.origin,a.origin);E("observer.entry_origin",oe.origin,a.origin);E("observer.no_execution",[or.source_type_provider_invocations,or.old_original_endpoint_requests,or.ref_mutations],[0,0,0]);
 const rows=new Map(ir.checks.map(x=>[x.path,x])),bins=new Map(rb.binary_checks.map(x=>[x.path,x])),prs=new Map(ph.checks.map(x=>[x.path,x]));
 E("members.distinct",[rows.size,bins.size,prs.size],[121,12,262]);
 for(const f of inv.files){
  const t=rows.get(f.path),b=bins.get(f.path),phys=prs.get("research/checkpoints/494839-finite196-native38/original/"+f.path);
  E("member."+f.path+".initial",t.pin,f.pin);E("member."+f.path+".tree",t.tree_match,true);E("member."+f.path+".physical",phys.sha,f.pin.git_blob);E("member."+f.path+".physical_match",phys.matched,true);
  if(b){E("member."+f.path+".marker",t.text_readback,null);E("member."+f.path+".binary_expected",b.expected,f.pin);E("member."+f.path+".binary_actual",b.actual,f.pin);E("member."+f.path+".binary_match",b.matched,true);}else E("member."+f.path+".text",t.text_readback,true);
 }
 for(const [n,v,cnt,commit] of [["original",ph,262,d.baseline.native38_raw_evidence_checkpoint],["companion",comp,128,d.baseline.native38_companion_checkpoint]]){E("physical."+n+".shape",[v.schema,v.status,v.paths,v.checks.length,v.mismatches,v.commit],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",cnt,cnt,0,commit]);T("physical."+n+".all",v.checks.every(x=>x.matched===true));}
 const run=D("run"),jobs=D("jobs"),activation=D("activation"),result=D("original_result"),le=D("original_log_entry"),lr=D("original_log_receipt"),pe=D("publication_entry"),pr=D("publication_receipt"),pub=D("publication_result");
 E("run.exact",[run.id,run.head_sha,run.run_attempt,run.run_number,run.status,run.conclusion],[a.origin.run_id,a.origin.head,1,1,"completed","failure"]);
 E("job.exact",[jobs.jobs.length,jobs.jobs[0].id,jobs.jobs[0].run_id],[1,a.origin.job_id,a.origin.run_id]);
 E("original.result_pins",[result.manifest,result.controller,result.inventory],[d.baseline.native38_original_manifest,d.baseline.native38_original_controller,d.baseline.native38_inventory]);E("original.raw_tree",result.raw_tree,inv.raw_tree);
 E("log.entry",[le.run_id,le.job_id,le.head,le.attempt],[a.origin.run_id,a.origin.job_id,a.origin.head,1]);E("log.receipt",lr.origin,a.origin);E("log.pins",[lr.entry,lr.log],[d.baseline.native38_original_log_entry,k.original_job_log]);E("log.counts",[lr.complete_original_job_log_requests,lr.original_result_marker_count,lr.source_type_provider_invocations_by_reader],[1,1,0]);
 E("publisher.pins",[pr.entry,pr.result],[d.baseline.native38_publisher_entry,d.baseline.native38_publisher_result]);E("publisher.origin",[pr.head,pub.commit,pr.actual_parent,pub.parent,pe.stage],[a.origin.head,a.origin.head,a.origin.stage,a.origin.stage,a.origin.stage]);E("publisher.activation",[pr.activation,pub.activation],[d.baseline.native38_original_activation,d.baseline.native38_original_activation]);
 E("activation.pins",[activation.controller,activation.manifest,activation.workflow],[d.baseline.native38_original_controller,d.baseline.native38_original_manifest,d.baseline.native38_original_workflow]);E("activation.counts",[activation.source_count,activation.full_public_type_count,activation.ordered_audit_count,activation.prior_provider_compiler_invocations_authorized],[12,26,26,0]);
 for(const [n,v] of Object.entries({adoption:a,current:c,providers:p})){const w=ar.documents[n];E("actual_output."+n+".pin",w.pin,r.actual_authority[n]);E("actual_output."+n+".whole",H.textPin(w.raw),w.pin);E("actual_output."+n+".parsed",JSON.parse(w.raw),v);E("actual_output."+n+".data",w.data,v);}
 E("adopter.source",[ae.source,ac.source,ap.source,am.source],[d.baseline.native38_adopter,d.baseline.native38_adopter,d.baseline.native38_adopter,d.baseline.native38_adopter]);
 E("adopter.lowercase_peer",[ae.root_peer,ac.root_peer],[d.baseline.native38_adopter_peer,d.baseline.native38_adopter_peer]);
 E("adopter.bindings",[ap.bindings,am.bindings],[d.baseline.native38_adopter_bindings,d.baseline.native38_adopter_bindings]);
 E("adopter.input_maps",[ae.input_map,ac.input_map,ap.input_map],[d.baseline.native38_adopter_input_map,d.baseline.native38_adopter_input_map,d.baseline.native38_adopter_input_map]);
 E("adopter.map_current",[am.documents.observation,am.documents.prior_providers,am.documents.prior_consumption],[d.baseline.native38_observation,d.baseline.actual198,d.baseline.current1137]);
 E("postcheck.pin",[ac.postcheck,r.postcheck],[d.baseline.native38_root_postcheck,d.baseline.native38_root_postcheck]);T("postcheck.all",post.checks.every(x=>x.pass===true));
 for(const t of d.selected_targets)T("fresh."+t.module,!c.excluded_source_ids.includes(t.source.git_blob));
 T("uninvoked.fresh",a.uninvoked.every(x=>!c.excluded_source_ids.includes(x.source.git_blob)));
 const F=new Function(builder+";return buildNative39AuthorityBlock;")();E("block.regeneration",F(d,H),block);
 T("block.last_assignment",block.endsWith('    providers = providers39["providers"]\n'));
 T("block.current1146",block.includes("CURRENT_CONSUMED_COUNT == 1146"));
 T("block.no_actual_call",!/\b(?:subprocess|invoke_original_guard|restore_providers|buildFinite196Native38Adoption|main)\s*\(/.test(block.replace(/"(?:[^"\\]|\\.)*"|\'(?:[^\'\\]|\\.)*\'/g,"")));
 T("block.no_import_or_def",!/\n\s*(?:import|from|def|class)\s/.test(block));
 T("block.no_multiquote_json",!block.includes("json.loads('''")&&!block.includes('json.loads("""'));
 for(const [i,x] of [...block.matchAll(/json\.loads\(("(?:[^"\\]|\\.)*")\)/g)].entries()){let ok=true;try{JSON.parse(JSON.parse(x[1]));}catch{ok=false;}T("block.json_literal."+i,ok);}
 return{schema:"P196_NATIVE39_ACTUAL203_AUTHORITY_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,scope:"Pure whole-document identities, exact metadata selectors and emitted-text validation. Root owns complete Python evaluation and actual invocation.",execution:{python:0,Lean:0,native:0,observer:0,adopter:0,original_endpoints:0,refs:0}};
}
