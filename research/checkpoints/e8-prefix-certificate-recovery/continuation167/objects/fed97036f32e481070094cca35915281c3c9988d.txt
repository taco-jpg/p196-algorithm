function verifyUpperTailNative01(input,texts){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const checks=[],ck=(id,pass,evidence={})=>{checks.push({id,pass:!!pass,evidence});return !!pass;},same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),J=x=>JSON.stringify(x,null,2)+"\n";
 const pins=new Map(),read=p=>{if(!p||typeof p.git_blob!=="string")throw Error("invalid input pin");const s=texts[p.git_blob];if(typeof s!=="string")throw Error("missing ordinary body "+p.git_blob);if(!pins.has(p.git_blob)){const q=G.textPin(s);ck("full_git_identity:"+p.git_blob,q.git_blob===p.git_blob,{expected:p.git_blob,actual:q.git_blob});if(p.sha256)ck("full_sha256:"+p.git_blob,q.sha256===p.sha256,{expected:p.sha256,actual:q.sha256});if(p.bytes!==undefined)ck("full_bytes:"+p.git_blob,q.bytes===p.bytes,{expected:p.bytes,actual:q.bytes});pins.set(p.git_blob,q);}return s;},parse=p=>JSON.parse(read(p));
 const C=parse(input.config),A=parse(input.actual.admission),P=parse(input.actual.plan),F=parse(input.actual.freeze),D=parse(input.actual.descriptor),R=parse(input.actual.required105),S=parse(input.actual.staging),CF=parse(input.actual.changed_files),SS=parse(input.actual.source_phase),SA=parse(input.actual.source_api),PUB=parse(input.actual.original_publication),AUD=parse(input.actual.original_audit),GUARD=parse(input.actual.guard);
 const O=parse(input.current.outer),API=parse(input.current.api),INV=parse(input.current.inverse),RT=parse(input.current.runtime),SC=parse(input.current.source_contract),HC=parse(input.current.helper_contract),CC=parse(input.current.call_contract),oldO=parse(C.baseline.controls.outer),oldRT=parse(C.baseline.runtime),SRC=read(input.actual.source);
 const oldW=read(C.baseline.controls.wrapper),W=read(input.current.wrapper),WF=read(input.current.workflow);
 ck("fixed_parent",C.fixed_parent.commit==="617fa1a3266cda6eaa3bcb038566a916783f9862"&&C.fixed_parent.tree==="721ce6ce220a84573ee66e1af0687f703fb4ea3d");
 ck("new_branch_workflow",O.branch===C.branch&&O.workflow_path===C.workflow&&CC.branch===C.branch&&CC.workflow===C.workflow);
 ck("executed_baseline_is_actual_failed_strict",C.baseline.candidate==="75725a49f33d25262af3ab7eb760561cb2671c31"&&C.baseline.run===52263463099&&C.baseline.job===161622739792&&C.baseline.attempt===1&&C.baseline.conclusion==="failure");
 const state=parse(C.baseline.root165_state),diag=parse(C.baseline.diagnosis);
 ck("baseline_run_durable_state",JSON.stringify(state).includes(String(C.baseline.run))&&JSON.stringify(state).includes(C.baseline.candidate));
 ck("baseline_failure_durable_diagnosis",JSON.stringify(diag).includes(String(C.baseline.run))&&JSON.stringify(diag).includes("11779edc1b41ccefd05ede776a9884e73fd44860"));
 const invSources={wrapper:[C.baseline.controls.wrapper,input.current.wrapper],workflow:[C.baseline.controls.workflow,input.current.workflow]};
 for(const [name,v]of Object.entries(INV.text)){
  const [bp,ap]=invSources[name];let t=read(bp);ck("inverse_before_pin:"+name,same(v.before,bp));
  for(const [gi,g]of v.groups.entries()){
   ck("text_group_before_hash:"+name+":"+gi,G.textPin(t).git_blob===g.before_source.git_blob);
   const found=[];let k=0;while((k=t.indexOf(g.before,k))>=0){found.push(k);k+=g.before.length;}
   ck("all_selected_occurrences:"+name+":"+gi,same(found,g.before_offsets_utf16)&&found.length===g.occurrences,{count:found.length});
   t=t.split(g.before).join(g.after);
   ck("text_group_after_hash:"+name+":"+gi,G.textPin(t).git_blob===g.after_source.git_blob);
  }
  ck("complete_text_forward:"+name,t===read(ap));
  for(const g of [...v.groups].reverse())for(const i of [...g.after_offsets_utf16].reverse()){ck("reverse_selected_slice:"+name+":"+i,t.slice(i,i+g.after.length)===g.after);t=t.slice(0,i)+g.before+t.slice(i+g.after.length);}
  ck("complete_text_reverse:"+name,t===read(bp));
 }
 ck("exact_three_wrapper_groups",INV.text.wrapper.group_count===3&&INV.text.wrapper.region_count===3);
 ck("exact_seven_workflow_groups",INV.text.workflow.group_count===7&&INV.text.workflow.region_count===45);
 for(const [name,v]of Object.entries(INV.json)){
  const before=JSON.parse(read(v.before)),after=JSON.parse(read(v.after));
  const apply=(x,forward)=>{const y=JSON.parse(JSON.stringify(x));for(const g of v.groups){const a=forward?"before":"after",b=forward?"after":"before";ck("json_precondition:"+name+":"+b+":"+g.path[0],Object.hasOwn(y,g.path[0])===g[a+"_present"]&&(!g[a+"_present"]||same(y[g.path[0]],g[a])));if(g[b+"_present"])y[g.path[0]]=g[b];else delete y[g.path[0]];}return Object.fromEntries((forward?v.after_key_order:v.before_key_order).map(k=>[k,y[k]]));};
  ck("complete_json_forward:"+name,J(apply(before,true))===read(v.after));
  ck("complete_json_reverse:"+name,J(apply(after,false))===read(v.before));
 }
 const derived=eval("("+read(input.generator)+")")(parse(input.generator_inputs),texts);
 for(const[name,row]of Object.entries(derived.files))ck("frozen_generator_reproduction:"+name,row.text===read(input.current[name]));
 ck("frozen_API_generator_reproduction",eval("("+read(input.api_generator)+")")(parse(input.api_generator_inputs),texts)===read(input.current.api));
 let defs=0,whole=0,changed=[];
 for(const group of API.function_API.groups){
  const before=read(group.baseline_source),after=read(group.current_source);
  ck("decl_count:"+group.file,[...after.matchAll(/^def [A-Za-z_]\w*\(/gm)].length===group.definition_count);
  for(const d of group.definitions){
   defs++;
   for(const [side,src]of [["baseline",before],["current",after]]){
    const q=d[side],id=group.file+"."+d.name+":"+side;
    ck("declaration_slice:"+id,src.slice(q.start_utf16,q.end_utf16)===q.text);
    ck("header_slice:"+id,src.slice(q.start_utf16,q.header_end_utf16)===q.header);
    ck("header_containment:"+id,q.start_utf16<q.header_end_utf16&&q.header_end_utf16<=q.end_utf16&&q.header.endsWith(":"));
    ck("complete_definition_pin:"+id,same(G.textPin(q.text),q.pin));
    ck("complete_header_pin:"+id,same(G.textPin(q.header),q.header_pin));
   }
   ck("unchanged_signature:"+group.file+"."+d.name,d.baseline.header===d.current.header);
   ck("truthful_whole_definition_flag:"+group.file+"."+d.name,d.whole_bytes_unchanged===(d.baseline.text===d.current.text));
   if(d.whole_bytes_unchanged)whole++;else changed.push(group.file+"."+d.name);
  }
 }
 ck("65signatures64whole1schema",defs===65&&whole===64&&same(changed,["wrapper.common"]),{definitions:defs,whole,changed});
 for(const n of API.nested_definitions.definitions){
  const group=API.function_API.groups.find(g=>g.file===n.file),owner=group.definitions.find(d=>d.name===n.owner),src=read(group.current_source);
  ck("nested_signature:"+n.file+"."+n.name,src.slice(n.start_utf16,n.header_end_utf16)===n.header&&n.header_end_utf16<=owner.current.end_utf16);
  ck("nested_owner_unchanged:"+n.file+"."+n.name,owner.whole_bytes_unchanged&&same(n.enclosing_definition,owner.current.pin));
 }
 ck("seven_nested",API.nested_definitions.count===7);
 for(const [side,src]of [["baseline",read(C.baseline.controls.workflow)],["current",WF]])for(const [i,b]of API.workflow_python_blocks[side].entries()){
  ck("workflow_python_slice:"+side+":"+i,src.slice(b.start_utf16,b.end_utf16)===b.text);
  ck("workflow_python_pin:"+side+":"+i,same(G.textPin(b.text),b.pin)&&same(G.textPin(b.dedented_text),b.dedented_pin));
 }
 ck("three_workflow_blocks",API.workflow_python_blocks.current.length===3);
 ck("limits_exact",same(O.limits,oldO.limits)&&same(O.limits,C.limits)&&same(HC.limits,C.limits)&&same(CC.limits,C.limits));
 ck("input_contract_exact",same(O.accepted_input,oldO.accepted_input)&&same(O.accepted_input,A.accepted_input.identity)&&same(O.accepted_input,P.native_input)&&same(F.actual_input,P.native_input));
 ck("transport_contract_exact",same(O.intake_transport,oldO.intake_transport));
 ck("official_runtime_exact",same(O.runtime_artifact,oldO.runtime_artifact)&&O.runtime_artifact.bytes===964151560);
 for(const [name,p]of Object.entries(C.baseline.controls))if(!["wrapper","outer","workflow"].includes(name))read(p);
 ck("helpers_exact_except_paths",same(Object.fromEntries(Object.entries(O.helpers).map(([n,v])=>[n,{...v,path:v.path.split(C.ci_directory).join(C.baseline.ci_directory)}])),oldO.helpers));
 ck("279f_exact_frozen_intake",P.intake_sha256===C.selected_validator.sha256&&P.required_result_intake.sha256===C.selected_validator.sha256&&P.required_result_intake.bytes===95776&&O.proof.intake_sha256===C.selected_validator.sha256);
 ck("279f_exact_wrapper_constant",W.includes('INTAKE = "'+C.selected_validator.sha256+'"'));
 ck("39b5_exact_transport",O.helpers.content_transport.sha256===C.matching_transport.sha256&&O.helpers.content_transport.bytes===C.matching_transport.bytes);
 ck("10d_not_selected",!O.proof.intake_sha256.includes(C.binding_correction.unexecuted_incidental_pointer.sha256)&&O.proof.intake_sha256!==C.binding_correction.unexecuted_incidental_pointer.sha256);
 for(const h of C.mandatory_histories){read(h.pin);const w=S.writes.find(w=>w.path.endsWith("/"+h.filename));ck("mandatory_history_installed:"+h.filename,!!w&&w.sha256===h.pin.sha256&&w.bytes===h.pin.bytes);}
 ck("actual_root_status",A.status==="ACTUAL_SOURCE01_FREEZE_ADMITTED_NO_KERNEL_CREDIT"&&A.restrictions.new_kernel_theorems===0);
 ck("actual_source_exact",same(input.actual.source,A.source)&&same(D.targets[0].git_blob,A.source.git_blob));
 ck("one_new_target",same(O.proof.target_order,[A.scope.module])&&same(P.target_order,[A.scope.module])&&same(D.target_order,[A.scope.module])&&Object.keys(P.modules).length===1);
 ck("two_endpoints",O.proof.target_count===1&&O.proof.endpoint_count===2&&same(O.proof.endpoint_counts,[2])&&same(P.modules[A.scope.module].endpoints,A.scope.endpoints));
 ck("exact_target_source",P.modules[A.scope.module].sha256===A.source.sha256&&P.modules[A.scope.module].bytes===A.source.bytes);
 ck("source_options_unchanged",same(D.targets[0].options,P.modules[A.scope.module].options)&&D.targets[0].options.every(x=>SRC.includes(x)));
 ck("source_import_exact",same(P.modules[A.scope.module].imports,["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"])&&SRC.includes("import P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"));
 for(const t of API.complete_public_types){ck("public_type_current_slice:"+t.name,SRC.slice(t.start_utf16,t.start_utf16+t.source_header.length)===t.source_header);ck("public_type_pin:"+t.name,same(G.textPin(t.statement),t.statement_pin));ck("source_API_header:"+t.name,SA.own_declarations.some(d=>d.name===t.name&&d.header===t.source_header));}
 ck("source_and_proofs_reused",same(input.actual.source_genuine,C.source_genuine)&&API.source_proof_changes===0&&input.mathematical_review_repeated===false);
 ck("frozen_LOCAL_binding",O.proof.source_commit===A.local_source.commit&&O.proof.source_tree===A.local_source.tree&&F.source_commit===A.local_source.commit&&F.source_tree===A.local_source.tree);
 ck("frozen_plan_binding",O.proof.plan_sha256===A.actual_plan.sha256&&O.proof.plan_bytes===A.actual_plan.bytes&&O.proof.plan_path===F.source_plan.path&&F.source_plan.sha256===A.actual_plan.sha256);
 ck("frozen_bundle_binding",O.proof.source_bundle.sha256===A.opaque_bundle.sha256&&O.proof.source_bundle.bytes===A.opaque_bundle.bytes&&same(F.bundle.sha256,A.opaque_bundle.sha256)&&F.bundle.bytes===A.opaque_bundle.bytes);
 const commitRecord=parse(input.actual.commit_record);ck("commit_record_context",commitRecord.source_commit===A.local_source.commit&&commitRecord.source_tree===A.local_source.tree&&commitRecord.parent_commit===A.local_source.parent&&commitRecord.remote_ref_mutations===0);
 ck("freeze_staging_binding",F.staging_review_sha256===A.actual_staging.sha256&&S.source_input_plan_sha256===A.actual_plan.sha256&&SS.staging_review_sha256===A.actual_staging.sha256);
 ck("complete_changed_files_binding",F.changed_files_sha256===A.actual_changed_files.sha256&&CF.all_preexisting_sources_preserved===true);
 ck("source_phase_no_compiler",SS.compiler_invocations===0&&SS.checker_invocations===0&&SS.original_intake_main_invocations===0&&SS.target_count===1&&SS.printed_endpoints===2);
 ck("all28_actual_staged_writes",S.writes.length===28&&same(SC.frozen_source_support_writes,S.writes)&&same(RT.frozen_source_consumers.complete_staged_writes,S.writes));
 for(const r of input.staged_bodies){const body=read(r.pin),w=S.writes.find(w=>w.path===r.path),f=CF.files.find(f=>f.path===r.path);ck("staged_source_binding:"+r.path,!!w&&w.sha256===r.pin.sha256&&w.bytes===r.pin.bytes);ck("changed_source_binding:"+r.path,!!f&&f.sha256===r.pin.sha256&&f.bytes===r.pin.bytes);ck("original_member_binding:"+r.path,PUB.files.some(f=>f.git_blob_sha===r.pin.git_blob&&f.sha256===r.pin.sha256&&f.bytes===r.pin.bytes));}
 const map=parse(A.accepted_input.map),rec=parse(A.accepted_input.receipt),acceptedPlan=parse(A.accepted_input.plan);
 ck("complete_actual625_map",Object.keys(map).length===625&&rec.pairs===625);
 ck("actual625_plan_receipt_hash",rec.modules_sha256===A.accepted_input.map.sha256&&rec.source_plan_sha256===A.accepted_input.plan.sha256);
 ck("accepted_root625",JSON.stringify(parse(A.accepted_input.root)).includes(A.accepted_input.map.git_blob));
 ck("required105_complete_count",Object.keys(R.records).length===105&&R.count===105&&R.ordered_required_modules.length===105);
 const closure=new Set();function walk(m){if(closure.has(m))return;closure.add(m);const r=R.records[m];if(!r)return;for(const i of r.imports||[])if(i.startsWith("P196."))walk(i);}
 walk("P196.NeutralNineCap.EightBulkPhaseNineSixthProfile");
 ck("target_import_closure105",closure.size===105&&[...closure].every(x=>Object.hasOwn(R.records,x)));
 const order=new Map(R.ordered_required_modules.map((n,i)=>[n,i]));
 for(const [name,r]of Object.entries(R.records)){
  ck("complete_accepted_record:"+name,same(r,map[name]));
  ck("staging_complete_accepted_record:"+name,same(r,S.accepted_dependency_bindings[name]));
  ck("required_source_digest:"+name,r.source_sha256===map[name]?.source_sha256);
  ck("required_object_digest:"+name,r.object_sha256===map[name]?.object_sha256);
  ck("required_provenance:"+name,same(r.provenance,map[name]?.provenance));
  for(const dep of r.imports||[])if(dep.startsWith("P196."))ck("dependency_before_consumer:"+name+"<-"+dep,order.has(dep)&&order.get(dep)<order.get(name));
 }
 ck("no_target_in_accepted_map",!map[A.scope.module]&&!R.records[A.scope.module]);
 ck("no_other_pending_providers",R.pending_external_source_dependencies.length===0&&SC.selected_pending_providers.length===0&&O.scope.pending_external_source_dependencies.length===0);
 const sparse=WF.split("\n").filter(l=>/^            \//.test(l)).map(l=>l.trim().slice(1));
 ck("complete107_checkout_paths",sparse.length===107&&new Set(sparse).size===107&&same(sparse,RT.entries.map(e=>e.path)));
 for(const e of RT.entries){
  ck("safe_runtime_leaf:"+e.path,e.mode==="100644"&&e.type==="blob"&&!e.path.startsWith("/")&&!e.path.split("/").includes("..")&&/^[0-9a-f]{40}$/.test(e.pin.git_blob)&&Number.isInteger(e.pin.bytes)&&e.pin.bytes>0);
  if(!e.opaque)read(e.pin);
  if(e.kind==="existing_opaque_bundle_fresh_alias")ck("bundle_current_origin",e.origin_path===A.opaque_bundle.path&&e.pin.git_blob===A.opaque_bundle.git_blob&&e.path===O.proof.source_bundle.path);
  if(e.kind==="ordinary_frozen_receipt_fresh_alias")ck("freeze_current_origin",e.origin_path===A.complete_original_graft.prefix+"/original_output/freeze/FREEZE_RECEIPT.json"&&same(e.pin,A.actual_freeze));
  if(!e.path.startsWith(C.ci_directory)&&e.path!==C.workflow){const old=oldRT.entries.find(x=>x.path===e.path);ck("unchanged_inherited_runtime:"+e.path,!!old&&same(old.pin,e.pin));}
 }
 ck("sixteen_ordinary_ninetyone_opaque",RT.entries.filter(e=>!e.opaque).length===16&&RT.entries.filter(e=>e.opaque).length===91);
 for(const [name,h]of Object.entries(O.helpers)){const r=RT.entries.find(x=>x.path===h.path);ck("helper_physical_binding:"+name,!!r&&r.pin.sha256===h.sha256&&r.pin.bytes===h.bytes);}
 ck("workflow_outer_digest",WF.includes("WRAPPER_PLAN_SHA256: '"+input.current.outer.sha256+"'"));
 ck("workflow_wrapper_digest_and_bytes",WF.includes("plan['wrapper']['sha256']=='"+input.current.wrapper.sha256+"'")&&WF.includes("plan['wrapper']['bytes']=="+input.current.wrapper.bytes));
 ck("new_watched_workflow_path",WF.includes(C.workflow)&&WF.includes(C.ci_directory+"/**")&&WF.includes(C.branch));
 ck("first_attempt_preserved",W.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"')||W.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 ck("first_attempt_workflow",WF.includes("github.run_attempt == 1")||WF.includes("GITHUB_RUN_ATTEMPT")||WF.includes("run_attempt'])==1"));
 ck("no_dispatch_added",!WF.includes("workflow_dispatch:")&&!WF.includes("schedule:"));
 ck("gate_source_required_hash",W.includes(C.baseline.controls.gate.sha256)&&W.includes(C.baseline.controls.utility.sha256));
 ck("original_audit_scope",AUD.status==="PASS"&&AUD.graft===A.complete_original_graft.tree&&AUD.file_count===374&&AUD.check_count===418);
 ck("root_original_audit_reused",AUD.checks.every(x=>x.pass===true));
 ck("originals_and_ownlogs_consumed",A.original_collection.originals.every(x=>x.status==="CONSUMED_FOREVER")&&CC.original_state.source01_producer_log==="CONSUMED_FOREVER"&&CC.original_state.source01_collector_log==="CONSUMED_FOREVER");
 ck("original_guard_binding",same(CC.original_state.effective_guard,A.original_collection.effective_guard)&&JSON.stringify(GUARD).includes("CONSUMED_FOREVER"));
 const sem=parse(input.actual.source_semantic_checks);ck("source_admission_semantics_reused",sem.status==="PASS"&&sem.check_count===695&&sem.checks.every(x=>x.status==="PASS"));
 ck("null_native_no_kernel_credit",API.actual_native_result===null&&O.scope.current_native_run===null&&O.scope.current_native_result===null&&SC.current_native_result===null&&SC.source_accepted===false);
 ck("root_exclusive_activation",CC.activation_owner==="ROOT"&&Object.values(CC.root_exclusive).every(x=>x===true));
 return{schema:"p196.e8.upper-tail-ten-sixth625-native01.author-static-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAILED",check_count:checks.length,failed:checks.filter(x=>!x.pass).length,checks,counts:{functions:defs,unchanged_whole_definitions:whole,nested:API.nested_definitions.count,required_records:105,checkout_leaves:107},source_math_repeated:false,root_source_semantic_checks_reused:695,root_original_canonical_checks_reused:418,original_requests:0,opaque_body_reads:0,LOCAL_remote_GETs:0,runtime_actions:0,ref_actions:0};
}
