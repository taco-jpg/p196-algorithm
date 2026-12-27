function reviewGeneric16Repair1(input, pinText) {
  const checks=[], rec=(id,actual,expected)=>{const pass=JSON.stringify(actual)===JSON.stringify(expected);checks.push({id,actual,expected,pass});return pass;};
  const old=input.old.raw, current=input.current.raw, delta=JSON.parse(input.delta.raw), request=JSON.parse(input.request.raw);
  for(const [name,r] of Object.entries(input.pinned)){
    const p=pinText(r.raw);for(const k of ["bytes","sha256","git_blob"])rec(name+"."+k,p[k],r.pin[k]);
  }
  const edit=delta.edits[0],occ=(s,x)=>s.split(x).length-1;
  rec("one_material_edit",delta.edits.length,1);
  rec("one_old_span",occ(old,edit.before),1);
  rec("one_new_span",occ(current,edit.after),1);
  rec("forward_exact",old.replace(edit.before,edit.after)===current,true);
  rec("inverse_exact",current.replace(edit.after,edit.before)===old,true);
  rec("byte_delta",pinText(current).bytes-pinText(old).bytes,40);
  const decls=s=>{
    const re=/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_]+)/gm,out=[];let m;
    while((m=re.exec(s))!==null)out.push({name:m[3],kind:m[2],private:!!m[1],start:m.index});
    return out.map((r,i)=>{const text=s.slice(r.start,i+1<out.length?out[i+1].start:s.length),end=text.indexOf(":="),where=text.indexOf(" where\n");return {...r,text,header:(end>=0?text.slice(0,end):where>=0?text.slice(0,where):text).trimEnd()};});
  };
  const prior=decls(old), now=decls(current);
  rec("declaration_count",now.length,23);
  rec("declaration_names",now.map(x=>x.name),prior.map(x=>x.name));
  for(let i=0;i<now.length;i++)rec("header."+now[i].name,now[i].header,prior[i].header);
  const defs=now.filter(x=>x.kind==="def");
  rec("definition_count",defs.length,7);
  for(const r of defs)rec("definition."+r.name,r.text,prior.find(x=>x.name===r.name).text);
  for(const r of now.filter(x=>x.kind==="theorem"&&x.name!=="acceptance_iff"))rec("unchanged_proof."+r.name,r.text,prior.find(x=>x.name===r.name).text);
  const imports=s=>s.split("\n").filter(x=>/^import /.test(x));
  rec("sole_Core_import",imports(current),["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
  rec("imports_unchanged",imports(current),imports(old));
  const ns=(current.match(/^namespace (.+)$/m)||[])[1];
  const printed=s=>s.split("\n").filter(x=>/^#print axioms /.test(x)).map(x=>ns+"."+x.slice(14));
  rec("print_commands_unchanged",printed(current),printed(old));
  rec("ordered_endpoints",printed(current),request.required_review_fields.ordered_endpoints);
  const newProof=now.find(x=>x.name==="acceptance_iff").text;
  rec("repair_exact_local_proof",newProof.includes("have hp : projectState (withRollingPair M).start = M.start := by\n    apply Fin.ext\n    change 0 / 16 = 0\n    exact Nat.zero_div 16\n  rw [hp]"),true);
  rec("repair_no_new_assumption_declaration",/^(axiom|opaque|constant)\s/m.test(current)&&!/^(axiom|opaque|constant)\s/m.test(old),false);
  const failure=JSON.parse(input.failure.raw),receipt=JSON.parse(input.receipt.raw),custody=JSON.parse(input.custody.raw);
  rec("failure_status",failure.status,"REJECTED_SINGLE_START_PROJECTION_ELABORATION_ERROR");
  rec("failure_exact_old_source",failure.source.git_blob,input.old.pin.git_blob);
  rec("failure_current_actual_tuple",failure.actual,request.actual_failure);
  rec("failed_original_compiler_status",receipt.status,"COMPILER_ERROR");
  rec("failed_original_returncode",receipt.returncode,1);
  rec("failed_original_source",receipt.source_sha256,input.old.pin.sha256);
  rec("failed_original_log_identity",receipt.compiler_log_sha256,input.log.pin.sha256);
  rec("one_recorded_rfl_error",input.log.raw.split(": error: tactic 'rfl' failed").length-1,1);
  rec("recorded_line114_error",input.log.raw.includes(".lean:114:4: error: tactic 'rfl' failed"),true);
  rec("recorded_goal_matches_repair",input.log.raw.includes("⊢ ↑(projectState (withRollingPair M).start) = ↑M.start"),true);
  rec("error_generated_sorryAx_rejected",failure.error_generated_sorryAx_REJECTED,true);
  rec("old_no_object",failure.object,null);
  rec("old_no_official_helper",failure.official_helper_invocations,0);
  rec("old_no_kernel",failure.kernel_invocations,0);
  rec("old_no_fresh_audit",failure.fresh_audit_invocations,0);
  rec("old_original_closed",failure.original_requests,1);
  rec("old_decoder_closed",failure.decoder_invocations,1);
  rec("old_archive_unread",failure.archive_requests,0);
  rec("old_scopes_permanently_closed",failure.original_and_decoder_permanently_closed,true);
  rec("old_unchanged_source_retry_forbidden",failure.same_source_retry_authorized,false);
  const inventory=JSON.parse(input.inventory.raw);
  rec("accepted_inventory_count",inventory.modules.length,13);
  rec("accepted_inventory_no_pending",inventory.pending_full_dependency_modules,0);
  const priorAPI=JSON.parse(input.prior_API.raw);
  rec("prior_API_scope_adopted",priorAPI.peer_comparisons_adopted,1507);
  rec("prior_API_endpoints",priorAPI.ordered_endpoints,printed(current));
  rec("resource_contract_preserved",request.resource_proposal,priorAPI.resource_proposal);
  const observed={
    status:"PASS_ROLLING_PAIR_RESIDUE_MEMORY_SINGLE_SITE_REPAIR1_SOURCE_API",
    source_sha256:input.current.pin.sha256,source_bytes:input.current.pin.bytes,source_git_blob:input.current.pin.git_blob,
    module:request.subject.module,namespace:ns,material_edit_count:1,exact_forward_inverse_derivation:checks.filter(x=>["forward_exact","inverse_exact"].includes(x.id)).every(x=>x.pass),
    all_23_declaration_headers_unchanged:checks.filter(x=>x.id.startsWith("header.")).every(x=>x.pass),
    all_7_definitions_unchanged:checks.filter(x=>x.id.startsWith("definition.")).every(x=>x.pass),
    imports_unchanged:imports(current).join("\n")===imports(old).join("\n"),
    all_other_proof_bodies_unchanged:checks.filter(x=>x.id.startsWith("unchanged_proof.")).every(x=>x.pass),
    ordered_endpoints:printed(current),new_assumptions:0,accepted_existing_dependencies:13,pending_dependencies:0,prospective_imports:13,prospective_closure:14,compiled:false,object:null,full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
  for(const [key,v] of Object.entries(request.required_review_fields))rec("required_field."+key,observed[key],v);
  return {schema:"p196.frontier.generic16.repair1.source_comparisons.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),observed,source_only:true,compiler_calls:0,original_calls:0,decoder_calls:0,old_validator_replays:0};
}
