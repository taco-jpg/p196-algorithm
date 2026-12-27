function declarations(src){
 const starts=[...src.matchAll(/^(private\s+)?(theorem|lemma|def|abbrev|structure)\s+([^\s(:]+)/gm)];
 return starts.map((m,i)=>{
  const end=starts[i+1]?.index??src.length,whole=src.slice(m.index,end),k=whole.indexOf(":=");
  if(k<0)throw new Error("No declaration assignment:"+m[3]);
  return {name:m[3],kind:m[2],private:!!m[1],offset:m.index,line:src.slice(0,m.index).split("\n").length,
   header:whole.slice(0,k),body:whole.slice(k),whole};
 });
}


function verifyNative60ScalarCompatibility(files,H){
 const records=[];function check(id,pass,detail){records.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
 const j=p=>JSON.parse(files[p]),f=p=>files[p],fp=p=>H.fingerprint(f(p)),eq=(a,b)=>H.canon(a)===H.canon(b),copy=x=>JSON.parse(JSON.stringify(x)),js=x=>JSON.stringify(x,null,2)+"\n";
 const recipe=j("DATA_INPUT_RECIPE.json");
 check("recipe_paths_unique",new Set(recipe.paths).size===recipe.paths.length);
 for(const p of recipe.paths){const e=recipe.bindings[p],a=fp(p);check("whole_current_input:"+p,!!e&&a.bytes===e.bytes&&a.sha256===e.sha256&&a.git_blob_sha1===e.git_blob_sha1);}
 const compat=j("CASE_SCALAR_SOURCE_COMPATIBILITY.json"),types=j("current_case/PUBLIC_TYPES.json"),review=j("current_case/INDEPENDENT_SOURCE_REVIEW.json"),root=j("current_case/ROOT_SOURCE_AUTHENTICATION.json"),iface=j("CURRENT_DECLARATION_INTERFACE.json"),delta=j("METADATA_SCALAR_ADAPTATION_DELTA.json");
 const prior=j("prior_68118405/COMPATIBILITY_DATA_CHECKS.json");
 check("prior562_exact_saved_report",prior.check_count===562&&prior.failed===0&&compat.prior_completed_compatibility.reexecuted===false);
 check("prior_report_identity",fp("prior_68118405/COMPATIBILITY_DATA_CHECKS.json").sha256===compat.prior_completed_compatibility.report.sha256);
 const old=declarations(f("prior_68118405/current_case/Source.lean.txt")),hist=declarations(f("prior_68118405/historical_case/Source.lean.txt")),now=declarations(f("current_case/Source.lean.txt")),by=new Map(now.map(x=>[x.name,x])),histby=new Map(hist.map(x=>[x.name,x]));
 const ep=types.endpoint.split(".").pop();
 check("declaration_counts44_to49",old.length===44&&hist.length===44&&now.length===49);
 for(const d of old){check("same_current_header:"+d.name,by.get(d.name)?.header===d.header);check("same_historical47a_header:"+d.name,histby.get(d.name)?.header===by.get(d.name)?.header);if(d.name!==ep)check("same_prior_complete_declaration:"+d.name,d.whole===by.get(d.name)?.whole);}
 check("five_new_private_helpers",now.filter(d=>!old.some(o=>o.name===d.name)).length===5&&now.filter(d=>!old.some(o=>o.name===d.name)).every(d=>d.private));
 check("complete_public_statement_exact",by.get(ep)?.header===old.find(d=>d.name===ep)?.header);
 check("public_proof_changed",by.get(ep)?.body!==old.find(d=>d.name===ep)?.body&&iface.public_proof_changed&&!iface.entire_public_suffix_unchanged);
 check("literal_audit_exact",f("current_case/FullTypeAudit.lean.txt")===f("prior_68118405/current_case/FullTypeAudit.lean.txt"));
 check("full_source_type_join",types.complete_source_type===review.complete_source_type&&types.complete_source_type===iface.complete_source_type);
 check("full_literal_audit_type_join",types.complete_literal_audit_type===review.complete_literal_audit_type&&types.complete_literal_audit_type===iface.complete_literal_audit_type);
 check("genuine_source_candidate",review.status==="PASS_UNCOMPILED"&&review.candidate.commit===compat.current_selected_pending_case.commit);
 check("genuine_source_exact_body",review.source.sha256===fp("current_case/Source.lean.txt").sha256&&review.audit.sha256===fp("current_case/FullTypeAudit.lean.txt").sha256);
 check("exact17_14_five",review.original_binders===17&&review.original_premises===14&&review.original_conclusion_implications===5);
 check("no_added_public_premises",Array.isArray(review.additional_public_premises)&&review.additional_public_premises.length===0&&Array.isArray(review.new_public_premises)&&review.new_public_premises.length===0);
 check("current_source_uncompiled",review.compiled===false&&review.native_acceptance===null&&review.new_object===null);
 check("root_current_candidate",root.candidate.commit===review.candidate.commit&&root.status==="PASS_ROOT_COMPLETE_SOURCE_AUTHENTICATION");
 check("root_source_only",root.compiled===false&&root.native_acceptance===null&&root.new_object===null&&root.approved_for_native===false);
 check("root_resource_identity",eq(root.resource_limits,compat.limits));
 check("genuine_full_scope_retained",iface.original_binders===17&&iface.original_premises===14&&iface.original_conclusion_implications===5&&iface.unchanged_old_headers===44);
 check("source_delta27_is_retained_evidence",j("current_case/SOURCE_DELTA.json").groups.length===27&&compat.proof_lineage.old_context_four_groups_reexecuted===false);
 function at(o,p){const a=p.split("/").slice(1).map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));let z=o;for(const k of a.slice(0,-1))z=z[k];return[z,a.at(-1)];}
 function apply(o,ops,backward,label){for(const op of backward?[...ops].reverse():ops){const[z,k]=at(o,op.path);if(backward){check("inverse_present:"+label+":"+op.path,Object.hasOwn(z,k)&&eq(z[k],op.after));if(op.before_present)z[k]=copy(op.before);else delete z[k];}else{check("forward_present:"+label+":"+op.path,Object.hasOwn(z,k)===op.before_present&&(!op.before_present||eq(z[k],op.before)));z[k]=copy(op.after);}}return o;}
 check("six_metadata_groups",delta.groups.length===6&&delta.operation_count===38);
 for(const g of delta.groups){
  const a=f(g.historical_file),b=f(g.current_file);
  check("metadata_before_identity:"+g.current_file,fp(g.historical_file).sha256===g.before.sha256);
  check("metadata_after_identity:"+g.current_file,fp(g.current_file).sha256===g.after.sha256);
  check("metadata_forward_exact:"+g.current_file,js(apply(JSON.parse(a),g.operations,false,g.current_file))===b);
  check("metadata_inverse_exact:"+g.current_file,js(apply(JSON.parse(b),g.operations,true,g.current_file))===a);
 }
 const adm=j("prepared/CASE59_ADMISSION_BINDING.json"),dep=j("prepared/DEPENDENCY_ADMISSION_RESOLUTION.json"),control=j("prepared/CASE59_CURRENT_CONTROL_RESOLUTION.json"),ctx=j("original60_current/CONTEXT_DRAFT.json"),schema=j("original60_current/INPUT_SCHEMA.json"),templ=j("original60_current/ROOT_INPUT_TEMPLATE.json");
 check("pending_current_Case_source",adm.required_source_commit===review.candidate.commit&&adm.required_source.sha256===fp("current_case/Source.lean.txt").sha256);
 check("genuine_current_source_authority",adm.required_source_review===compat.current_selected_pending_case.source_review.commit&&adm.required_root_source_authentication===compat.current_selected_pending_case.root_source_authentication.commit);
 check("Case_admission_unresolved",adm.resolved===false&&adm.object===null&&adm.root_admission===null&&adm.native_head===null&&adm.provider_records===null);
 check("actual59_prospective60_only",dep.current_accepted_input_count===59&&dep.proposed_accepted_input_count===60&&!dep.supplier_native_accepted_now&&dep.supplier_native_admission===null);
 check("current_controls_not_invented",control.review===null&&control.actual_genuine_control_review_now===null&&control.case_native_active_head===null&&control.case_original_object===null&&control.case_root_native_admission===null);
 check("current_scalar_gate_exact",control.prepared_candidate===compat.current_scalar_gate.candidate&&control.current_prepared_gate_readback===compat.current_scalar_gate.readback);
 check("all_future_native60_slots_null",Object.values(compat.pending).every(x=>x===null));
 check("original60_no_current_snapshot",ctx.expected_snapshot===null&&ctx.accepted_imports_sha256===null&&ctx.candidate===null);
 check("original60_verifier_remains_unexecuted",schema.original_verifier_executed===false&&schema.original_endpoint_requests===0&&compat.unchanged_original60.verifier_executions===0&&compat.unchanged_original60.decoder_executions===0);
 check("original60_root_intake_only",templ.root_only_activation_and_original_intake===true&&templ.control_review_commit===null);
 check("unchanged_Twentieth_source",fp("prior_68118405/twentieth/Source.lean.txt").sha256===compat.unchanged_twentieth.source.sha256);
 check("unchanged_Twentieth_audit",fp("prior_68118405/twentieth/FullTypeAudit.lean.txt").sha256===compat.unchanged_twentieth.audit.sha256);
 check("unchanged_Twentieth_controller",fp("prior_68118405/historical_native60/run_gate.py").sha256===compat.unchanged_twentieth.controller.sha256);
 check("unchanged_Twentieth_workflow",fp("prior_68118405/historical_native60/WORKFLOW.yml").sha256===compat.unchanged_twentieth.workflow.sha256);
 check("unchanged_original60_verifier",fp("prior_68118405/original60/VERIFY_TWENTIETH60_ORIGINAL.DRAFT.js").sha256===compat.unchanged_original60.verifier.sha256);
 check("native3921_unchanged_descriptor",compat.native_unit.bytes===3921&&compat.native_unit.sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 check("same8GiB_1200CPU_wall_1CPU_64MiBstack",eq(compat.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 const failure=j("actual_second_failure/INDEPENDENT_FAILURE_REVIEW.json");
 check("actual_failure_evidence_retained",fp("actual_second_failure/INDEPENDENT_FAILURE_REVIEW.json").sha256==="ecc9383d5d8204261063544ef7c898d05f20ba2f8ec78041b13d85e8a89a12e7");
 check("both_prior_sources_and_failures_preserved",compat.proof_lineage.historical47a.failed_original.compile_returncode===124&&compat.proof_lineage.context282f.reported_execution.terminal_result.returncode===124);
 check("no_measured_speedup",iface.performance_improvement===null&&compat.current_selected_pending_case.native_acceptance===null);
 check("metadata_only_no_execution",Object.values(compat.execution).every(x=>x===false||x===0)&&delta.controller_edits===0&&delta.resource_edits===0&&delta.source_edits===0);
 return {schema:1,status:records.every(r=>r.pass)?"PASS_BLOCKED_NATIVE60_SCALAR_SOURCE_COMPATIBILITY_DATA":"FAIL_BLOCKED_NATIVE60_SCALAR_SOURCE_COMPATIBILITY_DATA",check_count:records.length,failed:records.filter(r=>!r.pass).length,records,scope:{current_accepted:59,prospective_accepted:60,new_modules:1,endpoints:1,native_stages:3},old562_suite_reexecuted:false,current_source_proofs_executed:false,original_verifier_executions:0,current_native_acceptance:null};
}
