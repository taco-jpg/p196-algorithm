function declarations(src){
 const starts=[...src.matchAll(/^(private\s+)?(theorem|lemma|def|abbrev|structure)\s+([^\s(:]+)/gm)];
 return starts.map((m,i)=>{
  const end=starts[i+1]?.index??src.length,whole=src.slice(m.index,end),k=whole.indexOf(":=");
  if(k<0)throw new Error("No declaration assignment:"+m[3]);
  return {name:m[3],kind:m[2],private:!!m[1],offset:m.index,line:src.slice(0,m.index).split("\n").length,
   header:whole.slice(0,k),body:whole.slice(k),whole};
 });
}

function verifyCase60Compatibility(files,H){
  const checks=[],J=p=>JSON.parse(files[p]),eq=(a,b)=>H.canon(a)===H.canon(b);
  const ck=(id,ok,detail=null)=>checks.push({id,pass:!!ok,detail});
  const fp=t=>H.fingerprint(t),identity=(got,want)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>got[k]===want[k]);
  const refs=J("REFERENCE_BINDINGS.json").files,face=J("DECLARATION_INTERFACE.json"),comp=J("CASE_SOURCE_COMPATIBILITY.json");
  ck("reference_count_40",refs.length===40);
  ck("reference_paths_unique",new Set(refs.map(r=>r.file)).size===refs.length);
  for(const r of refs){const p=fp(files[r.file]);for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("whole_"+r.file+"_"+k,p[k]===r[k]);}
  const old=files["historical_case/Source.lean.txt"],src=files["current_case/Source.lean.txt"],audit=files["current_case/FullTypeAudit.lean.txt"],delta=J("current_case/SOURCE_DELTA.json");
  ck("old_source_exact",identity(fp(old),face.historical_source));
  ck("current_source_exact",identity(fp(src),face.current_source));
  ck("literal_audit_exact",identity(fp(audit),face.audit));
  ck("four_proof_operations",delta.groups.length===4&&delta.exact_reversible_groups===4);
  let fwd=old;for(const g of delta.groups){
    ck("source_unique_forward_"+g.id,fwd.split(g.before).length===2);
    ck("source_before_pin_"+g.id,identity(fp(g.before),g.before_identity));
    ck("source_after_pin_"+g.id,identity(fp(g.after),g.after_identity));
    fwd=fwd.replace(g.before,g.after);
  }
  ck("source_whole_forward",fwd===src);
  let inv=src;for(const g of [...delta.groups].reverse()){
    ck("source_unique_inverse_"+g.id,inv.split(g.after).length===2);
    inv=inv.replace(g.after,g.before);
  }
  ck("source_whole_inverse",inv===old);
  const od=declarations(old),nd=declarations(src);
  ck("44_declarations_each",od.length===44&&nd.length===44);
  ck("44_interface_rows",face.rows.length===44);
  const changed=[];
  for(let n=0;n<od.length;n++){
    const a=od[n],b=nd[n],r=face.rows[n];
    ck("declaration_order_"+n,a.name===b.name&&a.name===r.name&&a.kind===b.kind&&a.private===b.private);
    ck("exact_header_"+a.name,a.header===b.header&&r.header_unchanged===true);
    ck("header_pins_"+a.name,identity(fp(a.header),r.old_header)&&identity(fp(b.header),r.current_header));
    ck("body_pins_"+a.name,identity(fp(a.whole),r.old_body)&&identity(fp(b.whole),r.current_body));
    ck("body_equality_label_"+a.name,r.body_unchanged===(a.whole===b.whole));
    if(a.whole!==b.whole)changed.push(a.name);
  }
  const publicName=face.endpoint.split(".").at(-1),pubOld=od.find(d=>d.name===publicName),pub=nd.find(d=>d.name===publicName);
  ck("only_two_changed_bodies",eq(changed,["actual_grand_three_frame",publicName]));
  ck("42_whole_bodies_unchanged",nd.length-changed.length===42&&face.complete_declarations_unchanged===42);
  ck("public_statement_exact",pub.header===pubOld.header&&pub.header==="theorem "+publicName+face.complete_source_type+" ");
  ck("public_proof_changed_explicit",pub.body!==pubOld.body&&face.public_proof_changed===true&&face.entire_public_suffix_unchanged===false);
  ck("literal_audit_full_type",audit.includes("example"+face.complete_literal_audit_type+" := by"));
  ck("full_17_14_five",eq([face.original_binders,face.original_premises,face.original_conclusion_implications],[17,14,5])&&eq(face.additional_public_premises,[]));
  ck("same_imports",eq([...old.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1])));
  const rowsOld=od.find(d=>d.name==="SevenNineteenthRows"),rowsNew=nd.find(d=>d.name==="SevenNineteenthRows");
  ck("SevenNineteenthRows_exact",!!rowsOld&&rowsOld.whole===rowsNew.whole);
  const ptypes=J("current_case/PUBLIC_TYPES.json"),sr=J("current_case/INDEPENDENT_SOURCE_REVIEW.json"),ra=J("current_case/ROOT_SOURCE_AUTHENTICATION.json"),cr=J("current_case/INDEPENDENT_CONTROL_REVIEW.json");
  ck("source_review_status_schema",sr.schema===1&&sr.status==="PASS_UNCOMPILED");
  ck("source_review_candidate",sr.candidate.commit===face.current_source.commit&&sr.candidate.commit==="282f9f6f4d76dcd70af709928f0813f8f0c4558e");
  ck("source_review_pins",identity(fp(src),sr.source)&&identity(fp(audit),sr.audit));
  ck("source_review_scope",eq(sr.exact_source_scope,{new_modules:1,endpoints:1}));
  ck("source_review_full_types",sr.complete_source_type===face.complete_source_type&&sr.complete_literal_audit_type===face.complete_literal_audit_type);
  ck("source_type_metadata_equal",ptypes.complete_source_type===face.complete_source_type&&ptypes.complete_literal_audit_type===face.complete_literal_audit_type);
  ck("source_review_44_42_4",sr.declarations.unchanged_headers===44&&sr.declarations.unchanged_bodies===42&&sr.repair.exact_groups===4);
  ck("source_review_no_native",sr.native_acceptance===null&&sr.compiled===false&&sr.new_object===null);
  ck("root_auth_status",ra.status==="PASS_ROOT_COMPLETE_SOURCE_AUTHENTICATION");
  ck("root_auth_candidate",eq(ra.candidate,sr.candidate));
  ck("root_auth_genuine",ra.genuine.commit==="416e7f4be5e81ee4423839af5317faf8a5c1c96a"&&identity(fp(files["current_case/INDEPENDENT_SOURCE_REVIEW.json"]),ra.genuine.main));
  ck("root_auth_source_audit",identity(fp(src),ra.source)&&identity(fp(audit),ra.audit));
  ck("root_auth_full_types",ra.full_source_type===face.complete_source_type&&ra.full_literal_type===face.complete_literal_audit_type);
  ck("root_auth_no_native",ra.native_acceptance===null&&ra.compiled===false&&ra.approved_for_native===false);
  ck("genuine_controls_status",cr.status==="PASS_EIGHTEENTH_CASE_CONTEXT_PRUNING59_SOURCE_CONTROL_REVIEW_INACTIVE");
  ck("genuine_controls_scope",eq(cr.approved_scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3}));
  ck("genuine_controls_current_source",cr.current_source_authority.candidate===face.current_source.commit&&cr.current_source_authority.genuine_review==="416e7f4be5e81ee4423839af5317faf8a5c1c96a"&&cr.current_source_authority.root_authentication==="285558df42e9029f319ded038535c07d3c1da127");
  ck("genuine_controls_source_and_audit",identity(fp(src),cr.source)&&identity(fp(audit),cr.audit));
  ck("genuine_controls_full_type",cr.complete_source_type===face.complete_source_type&&cr.complete_literal_audit_type===face.complete_literal_audit_type);
  ck("genuine_controls_no_admission",cr.native_acceptance===null&&cr.new_object===null);
  const ctx=J("CURRENT_CASE_CONTEXT.json"),git=J("ACTUAL_CONTEXT_GIT.json"),raw=git.current_Case_raw_commit,norm=git.current_Case_normal_commit,pins=J("current_case/gate_pins.json"),oldPins=J("historical_native60/gate_pins.json");
  ck("actual_head_exact",raw.sha==="86e15a7ed775a4e9324c935e6a8ca48d071bf9ac"&&norm.sha===raw.sha&&ctx.current_active_head===raw.sha);
  ck("actual_parent_genuine_controls",eq(raw.parents.map(p=>p.sha),["6172fbfe6378ad1bbf6290424d89d0a149924975"]));
  ck("actual_whole_tree_exact",raw.tree.sha===ctx.current_active_tree);
  ck("actual_three_finalization_paths",norm.files.length===3);
  const suffixes=[".github/workflows/research-f86-eighteenth-case-context-pruning-native-20261225.yml",ctx.current_root+"/INDEPENDENT_CONTROL_REVIEW.json",ctx.current_root+"/gate_pins.json"];
  ck("actual_finalization_path_set",eq(norm.files.map(f=>f.filename).sort(),suffixes.sort()));
  const actualFiles=[[suffixes.find(p=>p.endsWith(".yml")),"current_case/ACTIVE_WORKFLOW.yml"],[ctx.current_root+"/INDEPENDENT_CONTROL_REVIEW.json","current_case/INDEPENDENT_CONTROL_REVIEW.json"],[ctx.current_root+"/gate_pins.json","current_case/gate_pins.json"]];
  for(const [path,file] of actualFiles)ck("actual_git_blob_"+file,norm.files.find(f=>f.filename===path)?.sha===fp(files[file]).git_blob_sha1);
  ck("active_pin_control_report",pins.control_review.sha256===fp(files["current_case/INDEPENDENT_CONTROL_REVIEW.json"]).sha256);
  ck("active_current_source_pin",pins.targets.length===1&&pins.targets[0].source_sha256===fp(src).sha256&&pins.targets[0].audit_sha256===fp(audit).sha256);
  ck("active_current59_scope",eq(pins.new_scope,cr.approved_scope)&&pins.enabled===true);
  ck("same_accepted59_manifest",pins.files["accepted_imports.json"]===oldPins.files["original59/accepted_imports.json"]&&pins.files["accepted_imports.json"]==="023fe192ecf6b2234291d5ab29f62b54fd2a3adfe8c8aecd6c357bf636a529fa");
  ck("actual_workflow_genuinely_reviewed",fp(files["current_case/ACTIVE_WORKFLOW.yml"]).sha256===cr.approved_workflow_sha256);
  const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
  ck("limits_preserved",eq(comp.limits,limits)&&eq(oldPins.limits,limits)&&eq(pins.limits,limits)&&eq(cr.approved_limits,limits));
  const target=J("historical_native60/TARGETS.json").targets[0],ep=J("historical_native60/ENDPOINTS.json").endpoints[0],tr=J("twentieth/INDEPENDENT_SOURCE_REVIEW.json"),ts=files["twentieth/Source.lean.txt"],ta=files["twentieth/FullTypeAudit.lean.txt"];
  ck("Twentieth_source_unchanged",fp(ts).bytes===target.source_bytes&&fp(ts).sha256===target.source_sha256&&identity(fp(ts),tr.source));
  ck("Twentieth_audit_unchanged",fp(ta).bytes===target.audit_bytes&&fp(ta).sha256===target.audit_sha256&&identity(fp(ta),tr.audit));
  ck("Twentieth_imports_current_unchanged_Case_module",eq(target.source_imports,[face.module])&&ts.includes("import "+face.module+"\n"));
  ck("Twentieth_public_contract",eq([ep.explicit_arguments,ep.proof_premises,ep.conclusion_implications],[17,14,5])&&ep.additional_public_premises===0&&eq(ep.new_public_premises,[]));
  ck("Twentieth_full_types",ep.literal_type===tr.complete_source_type&&ep.audit_literal_type===tr.complete_literal_audit_type);
  ck("Twentieth_still_uncompiled",ep.native_acceptance===null&&tr.native_acceptance===null);
  const ctl=files["historical_native60/run_gate.py"],wf=files["historical_native60/WORKFLOW.yml"],unit=J("historical_native60/NATIVE_UNIT_BOUNDARY.json");
  ck("unchanged_Twentieth_controller",identity(fp(ctl),comp.unchanged_twentieth.controller));
  ck("unchanged_Twentieth_workflow",identity(fp(wf),comp.unchanged_twentieth.workflow));
  ck("provider_still_explicitly_blocked",ctl.includes("CURRENT_PROVIDER_INTERFACE_COMPLETE = False")&&ctl.includes("need(CURRENT_PROVIDER_INTERFACE_COMPLETE is True and ADMISSION_COMMIT is not None"));
  ck("pending_native60_gate_disabled",oldPins.enabled===false);
  const native=ctl.slice(ctl.indexOf(unit.start_marker),ctl.indexOf(unit.following_marker));
  ck("native3921_exact",identity(fp(native),{bytes:3921,sha256:"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4",git_blob_sha1:"d360d103c9ef569e6400ca7ed617f8c46566187d",mode:"100644"}));
  ck("no_hardcoded_old_Case_hash_in_controller",!ctl.includes(face.historical_source.sha256)&&!ctl.includes(face.historical_source.commit));
  const verifier=files["original60/VERIFY_TWENTIETH60_ORIGINAL.DRAFT.js"];
  ck("original60_verifier_unchanged",identity(fp(verifier),comp.unchanged_original60.verifier)&&fp(verifier).sha256==="28e888ceb6af3f4af525b2c77e9b3a8925abb9555c6171c97c48c071a626fb28");
  ck("no_hardcoded_old_Case_hash_in_original_verifier",!verifier.includes(face.historical_source.sha256)&&!verifier.includes(face.historical_source.commit));
  ck("original_verifier_never_executed",comp.unchanged_original60.verifier_executions===0&&comp.unchanged_original60.decoder_executions===0&&comp.unchanged_original60.code_edits===0);
  const md=J("METADATA_ADAPTATION_DELTA.json");
  ck("six_metadata_only_groups",md.groups.length===6&&md.source_code_changed===false&&md.controller_code_changed===false&&md.workflow_changed===false&&md.verifier_code_changed===false&&md.resources_changed===false);
  const allowed={
    "prepared/CASE59_ADMISSION_BINDING.json":["required_source_commit","required_source","source_compatibility","required_source_review","required_root_source_authentication"],
    "prepared/DEPENDENCY_ADMISSION_RESOLUTION.json":["Case_source_review_genuine","Case_source_commit","Case_root_source_authentication","Case_controls_review","source_compatibility"],
    "prepared/CASE59_CURRENT_CONTROL_RESOLUTION.json":["review","review_file","prepared_candidate","actual_genuine_control_review_now","source_controller_workflow_unchanged","Twentieth_source_controller_workflow_unchanged","new_control_join_checks","current_DATA_report","case_native_active_head","current_case_execution","source_compatibility"],
    "original60_current/CONTEXT_DRAFT.json":["authority.supplier_source_compatibility","preparation_history.later_Case_source_compatibility","preparation_history.historical_records_preserved"],
    "original60_current/INPUT_SCHEMA.json":["pending_source_admission.Case_gate_current_control","pending_source_admission.Case_current_source","pending_source_admission.Case_source_review","pending_source_admission.Case_Root_source_authentication","pending_source_admission.source_compatibility"],
    "original60_current/ROOT_INPUT_TEMPLATE.json":["known_supplier_source_compatibility","known_Case_preparation_context"]
  };
  const get=(o,path)=>path.reduce((a,k)=>a[k],o),set=(o,path,v,exists)=>{let x=o;for(const k of path.slice(0,-1))x=x[k];if(exists)x[path.at(-1)]=v;else delete x[path.at(-1)];},has=(o,path)=>{const par=get(o,path.slice(0,-1));return Object.prototype.hasOwnProperty.call(par,path.at(-1));},dump=o=>JSON.stringify(o,null,2)+"\n";
  for(const g of md.groups){
    ck("metadata_paths_allowed_"+g.current_file,eq(g.operations.map(o=>o.path.join(".")),allowed[g.current_file]));
    ck("metadata_before_pin_"+g.current_file,identity(fp(files[g.historical_file]),g.before));
    ck("metadata_after_pin_"+g.current_file,identity(fp(files[g.current_file]),g.after));
    const a=J(g.historical_file);
    for(let n=0;n<g.operations.length;n++){const o=g.operations[n];ck("metadata_old_value_"+g.current_file+"_"+n,has(a,o.path)===o.before_exists&&(!o.before_exists||eq(get(a,o.path),o.before)));set(a,o.path,o.after,o.after_exists);}
    ck("metadata_whole_forward_"+g.current_file,dump(a)===files[g.current_file]);
    const b=J(g.current_file);for(const o of [...g.operations].reverse())set(b,o.path,o.before,o.before_exists);
    ck("metadata_whole_inverse_"+g.current_file,dump(b)===files[g.historical_file]);
  }
  const pa=J("prepared/CASE59_ADMISSION_BINDING.json"),pd=J("prepared/DEPENDENCY_ADMISSION_RESOLUTION.json"),pc=J("prepared/CASE59_CURRENT_CONTROL_RESOLUTION.json");
  ck("current_pending_Case_identity",pa.required_source_commit===face.current_source.commit&&pa.required_source.sha256===fp(src).sha256&&pa.required_audit.sha256===fp(audit).sha256&&pa.required_supplier_module===face.module);
  ck("current_pending_Case_authorities",pa.required_source_review===ra.genuine.commit&&pa.required_root_source_authentication==="285558df42e9029f319ded038535c07d3c1da127"&&pd.Case_controls_review==="6172fbfe6378ad1bbf6290424d89d0a149924975");
  ck("pending_Case_not_admitted",pa.resolved===false&&pd.supplier_native_accepted_now===false&&pd.supplier_native_admission===null);
  for(const k of ["native_head","original_run","original_job","original_attempt","object","root_admission","original_independent_review","original_custody","mode","complete_originals_or_selected_projection","provider_records"])ck("provider_unresolved_"+k,pa[k]===null);
  ck("current_controls_join",pc.actual_genuine_control_review_now===ctx.current_controls.commit&&pc.review.sha256===fp(files["current_case/INDEPENDENT_CONTROL_REVIEW.json"]).sha256&&pc.case_native_active_head===raw.sha);
  ck("Case_changed_Twentieth_unchanged_label",pc.source_controller_workflow_unchanged===false&&pc.Twentieth_source_controller_workflow_unchanged===true);
  const oc=J("original60_current/CONTEXT_DRAFT.json"),os=J("original60_current/INPUT_SCHEMA.json"),ot=J("original60_current/ROOT_INPUT_TEMPLATE.json");
  ck("original_schema_later_current_control",os.pending_source_admission.Case_gate_current_control===ctx.current_controls.commit);
  ck("original_context_native_authorities_null",oc.authority.supplier_native_admission===null&&oc.authority.current_control_review===null&&oc.authority.activation===null);
  ck("original_template_actual_fields_null",Object.values(ot.actual).every(x=>x===null));
  ck("original_template_required_resolution_null",Object.values(ot.required_current_resolution).every(x=>x===null));
  ck("original_template_current_gate_blocked",ot.phase==="BLOCKED_PREPARATION_NO_CURRENT_NATIVE_AUTHORITY"&&ot.control_review_commit===null);
  ck("compatibility_descriptors_exact",md.groups.every(g=>g.operations.filter(o=>o.path.at(-1)==="source_compatibility"||o.path.at(-1)==="supplier_source_compatibility"||o.path.at(-1)==="known_supplier_source_compatibility").every(o=>identity(fp(files["CASE_SOURCE_COMPATIBILITY.json"]),o.after))));
  const graph=J("historical_native60/EXACT_SOURCE_CLOSURE.json");
  ck("graph_59_current_60_prospective_61_total",Object.keys(graph.current_accepted59_graph).length===59&&Object.keys(graph.proposed_accepted60_graph).length===60&&Object.keys(graph.graph).length===61&&graph.total_nodes===61&&graph.project_edges===98&&graph.standard_edges===5);
  ck("same_pending_Case_graph_imports",eq(graph.pending_case_supplier_graph[face.module], [...src.matchAll(/^import (.+)$/gm)].map(m=>m[1])));
  ck("same_target_graph_imports",eq(graph.target_graph[target.module],target.source_imports));
  ck("accepted59_only",comp.current_accepted_inputs===59&&ctx.currently_accepted_inputs===59&&pd.current_accepted_input_count===59);
  ck("no_promoted_pool_or_objects",Object.values(comp.pending).every(x=>x===null)&&ctx.accepted60_manifest===null&&ctx.Case_original_object===null&&ctx.Case_Root_admission===null);
  ck("precise_prospective_scope",eq(comp.prospective_native_scope,{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3}));
  const fail=J("ROOT_REPORTED_SECOND_TIMEOUT.json"),hist=J("HISTORY_AND_ROLE.json");
  ck("previous_in_progress_snapshot_preserved",fail.earlier_snapshot.status==="IN_PROGRESS"&&hist.initial_in_progress_snapshot.status==="IN_PROGRESS");
  ck("actual_second_timeout_reported",fail.current_snapshot.status==="FAILURE"&&fail.current_snapshot.terminal_result.returncode===124&&fail.current_snapshot.terminal_result.timeout===true&&fail.current_snapshot.terminal_result.seconds===1200.021442211);
  ck("empty_diagnostic_no_hotspot",fail.current_snapshot.terminal_result.compile_log_bytes===0&&fail.current_snapshot.terminal_result.observed_hotspot===null);
  ck("no_new_object_replay_audit",fail.current_snapshot.terminal_result.new_object===null&&fail.current_snapshot.terminal_result.replay===null&&fail.current_snapshot.terminal_result.imported_audit===null);
  ck("both_old_and_new_timeouts_preserved",ctx.historical_failure.run_id===52072942298&&ctx.historical_failure.compile_returncode===124&&ctx.reported_execution.run_id===52083101003&&ctx.reported_execution.terminal_result.returncode===124);
  ck("Root_original_only_Cap_zero",fail.current_snapshot.original_log_requests===1&&fail.Cap_original_requests===0&&fail.cap_native_actions===0);
  ck("role_disclosure",hist.current_Case_source_author===true&&hist.current_Twentieth_source_author===true&&hist.current_independent_source_review_claim===false);
  ck("no_old_suite_reexecution",hist.old_suites_reexecuted===false&&comp.execution.old_suites_reexecuted===false);
  ck("no_execution_or_ref",["Lean","controller","project_helper","model","native","original_endpoint","ref"].every(k=>comp.execution[k]===false));
  return {schema:1,status:checks.every(x=>x.pass)?"PASS_BLOCKED_CASE60_SOURCE_COMPATIBILITY_DATA":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,scope:"Metadata-only source compatibility; no original verifier, controller or native execution",accepted_inputs:59,accepted60_promoted:false,checks};
}
