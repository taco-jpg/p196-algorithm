"use strict";
function verifySixZeroGate(I,H){
 const checks=[],C=(id,pass)=>checks.push({id,pass:pass===true});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.git_blob_sha1)===(b.git_blob??b.git_blob_sha1);
 const regions=source=>{
  const lines=source.split(/(?<=\n)/),entries=[],stack=[];let offset=0;
  for(const line of lines){
   const m=line.match(/^([ ]*)(def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/);
   if(m){const indent=m[1].length;while(stack.length&&stack[stack.length-1].indent>=indent)stack.pop();entries.push({name:[...stack.map(x=>x.short),m[3]].join("."),kind:m[2],indent,start:offset});stack.push({short:m[3],indent});}
   offset+=line.length;
  }
  return Object.fromEntries(entries.map(e=>{
   let end=source.length,pos=e.start;
   const tail=source.slice(e.start).split(/(?<=\n)/);
   for(let k=0;k<tail.length;k++){const line=tail[k],trim=line.trim();if(k&&trim&&!trim.startsWith("#")&&line.match(/^ */)[0].length<=e.indent){end=pos;break;}pos+=line.length;}
   return [e.name,{...e,end,body:source.slice(e.start,end)}];
  }));
 };
 const b=I.baseline,c=I.current,bw=I.baseline_workflow,cw=I.workflow;
 const br=regions(b),cr=regions(c),d=I.delta;

 for(const [label,oldText,newText,edits,n]of[["controller",b,c,d.controller.patches,31],["workflow",bw,cw,d.workflow.patches,3]]){
  C(label+"_patch_count",edits.length===n);let x=oldText;
  for(const p of edits){C(label+"_occurrences:"+p.id,x.split(p.before).length-1===p.occurrences);x=x.split(p.before).join(p.after);}
  C(label+"_complete_forward",x===newText);
  for(const p of edits.slice().reverse())x=x.split(p.after).join(p.before);
  C(label+"_complete_inverse",x===oldText);
 }
 C("baseline_region_names",eq(Object.keys(br),I.functions.regions.map(x=>x.name)));
 C("sole_added_helper",eq(Object.keys(cr).filter(k=>!br[k]),["restore_accepted_six_zero"]));
 for(const item of I.functions.regions){
  const old=br[item.name],cur=cr[item.name];
  C("baseline_region_pin:"+item.name,!!old&&pinEq(H(old.body),item.before));
  C("current_region_pin:"+item.name,!!cur&&pinEq(H(cur.body),item.after));
  C("declared_region_equality:"+item.name,!!old&&!!cur&&(old.body===cur.body)===item.byte_identical);
 }
 for(const n of ["restore_original_imports","provider_module","native_limits","child_limits","observed_axioms","NativeGate.stage","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage.kill_group","NativeGate.stage.interrupt","execute","main"])C("protected_body:"+n,br[n]?.body===cr[n]?.body);
 C("helper_document_matches",d.new_helper.body.trimEnd()===cr.restore_accepted_six_zero.body.trimEnd());
 C("strict_stage_reused",I.functions.native_stage_body_byte_identical===true);
 C("resource_caps_preserved",c.includes("CAP=8*1024**3")&&c.includes("BUDGET=1200")&&cw.includes('timeout --signal=TERM --kill-after=10s 1200')&&cw.includes('ulimit -v 8388608')&&cw.includes('fetch-depth: 2'));
 C("original_source_object_integrity_loop",cr["NativeGate.require_integrity"].body.includes('for entry in self.bound["dependencies"].values():'));
 C("new_target_loop_only",cr["NativeGate.execute"].body.includes('for index,target in enumerate(self.scope["targets"],1):')&&cr["NativeGate.execute"].body.includes('assert len(self.receipts)==3 and len(self.accepted)==1'));
 C("restore_has_no_native_command",!/\b(?:subprocess\.|Popen|os\.system|lean4checker\s*\()/.test(cr.restore_accepted_six_zero.body));

 const scope=I.scope,t=scope.targets[0],F="P196.Foundations.LychrelDigitSums",S="P196.Actual196NongrowthAdjacency.TenThirteenSixZeroPrefixImageObstruction",M="P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero";
 C("fixed_scope_1_2_3_2",scope.new_module_count===1&&scope.new_endpoint_count===2&&scope.new_native_stages===3&&scope.old_module_count===2&&scope.targets.length===1);
 C("accepted_module_not_new_target",t.module===M&&!scope.targets.some(x=>x.module===S));
 C("exact_two_old_direct_imports",eq(t.imports,[F,S]));
 C("descriptor_exact",H(stable(scope.targets)).sha256===I.contract.target_descriptor_sha256&&c.includes('TARGET_DESCRIPTOR_SHA="'+I.contract.target_descriptor_sha256+'"'));
 C("current_core_bound_in_documents",scope.source_commit==="97c6c62369ae72377886554d3f6ddfc167b0eb16"&&I.contract.reviewed_commit===scope.source_commit&&I.contract.source_snapshot===scope.source_commit);
 C("scope_remains_inactive",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&scope.accepted_six_zero_custody_ready===false);
 C("custody_remains_explicitly_unbound",I.slot.status==="PENDING_ORIGINAL_BYTE_CUSTODY"&&I.slot.genuine_intake_review===null&&I.slot.artifact.parts===null&&I.slot.artifact.carrier_commit===null&&I.slot.artifact.member_count===null&&I.contract.blockers.length>0);
 C("custody_armed_guard",cr.load_scope.body.includes('assert scope["accepted_six_zero_custody_ready"] is True'));
 C("custody_bound_slot_guard",cr.restore_accepted_six_zero.body.includes('assert spec["status"]=="BOUND_ORIGINAL_SIX_ZERO_BYTES"'));
 C("project_order_and_counts",eq(I.project.project_order,[F,S,M])&&I.project.old_module_count===2&&I.project.new_module_count===1&&I.project.new_endpoint_count===2&&I.project.new_native_stages===3);
 C("project_edges",eq(I.project.project_edges[F],[])&&eq(I.project.project_edges[S],[F])&&eq(I.project.project_edges[M],[F,S]));
 C("project_no_old_native",I.project.native_reexecution_of_old===0&&I.project.old_modules.every(x=>x.new_native_calls===0));
 C("foundation_intake_unchanged_selection",eq(I.intake.selected_old_modules,[F])&&I.intake.old_module_builds===0&&I.intake.old_module_replays===0);

 const r=I.source_review,src=I.source,aud=I.audit;
 C("genuine_repair_source_review",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit==="a19a7a9ec60cc123aa857f6970fe2249bd77acf5"&&r.native_acceptance===false&&r.checks_failed===0&&r.blockers.length===0);
 for(const role of ["source","audit"])C("paired_origin:"+role,r[role].commit===t[role+"_origin_commit"]&&r[role].path===t[role+"_origin_path"]&&r[role].bytes===t[role+"_bytes"]&&r[role].sha256===t[role+"_sha256"]&&r[role].git_blob_sha1===t[role+"_git_blob"]);
 C("current_source_pin",pinEq(H(src),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
 C("current_audit_pin",pinEq(H(aud),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
 C("source_import_list",eq([...src.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),[F,S]));
 C("audit_import_list",eq([...aud.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),[M]));
 const pubs={},exps={};for(const m of src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const at=m.index+m[0].length;pubs[M+"."+m[1]]=src.slice(at,src.indexOf(":=",at)).trim();}
 const examples=[...aud.matchAll(/^example\b/gm)];for(let i=0;i<examples.length;i++){const at=examples[i].index+examples[i][0].length;exps[t.endpoints[i]]=aud.slice(at,aud.indexOf(":=",at)).trim();}
 C("complete_full_two_types",examples.length===2&&eq(pubs,r.full_public_types)&&eq(exps,r.full_expanded_types)&&eq(pubs,exps)&&eq(Object.keys(pubs),t.endpoints));
 C("genuine_expanded_flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
 C("source_axiom_commands",eq([...src.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),t.source_axiom_commands));
 C("audit_axiom_commands",eq([...aud.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),t.endpoints));
 const o=I.original,or=o.root_transcript_review,accepted=o.accepted_first_module.receipt;
 C("fixed_original_partial_identity",o.status==="FIRST_MODULE_FULL2_ACCEPTED_SECOND_MODULE_COMPILE_REJECTED"&&o.original_identity.run_id===51911750729&&o.original_identity.job_id===160498405748&&o.activation==="1b6d757bfd291259a65a848b28768f67ddc3cf3d");
 C("original_root_53_checks",or.checks_passed===53&&or.checks_failed===0&&or.checks.length===53&&or.checks.every(x=>x.pass===true));
 C("original_partial_counts",or.accepted_module_count===1&&or.accepted_endpoint_count===2&&or.native_stage_count===4&&or.full_cohort_native_acceptance===false);
 C("original_selected_object",accepted.module===S&&accepted.object.bytes===548056&&accepted.object.sha256==="f933748b593ae883d86da02221c6b1e20146ad6ef04d63147ffb4ca76e62c7d5"&&eq(accepted.object,I.slot.object));
 C("three_pass_then_failed",eq(or.stages.map(x=>[x.name,x.status]),[["01-compile","PASS"],["01-replay","PASS"],["01-audit","PASS"],["02-compile","FAILED"]]));
 C("failed_second_remains_rejected",o.rejected_second_module.native_acceptance===false&&cr.restore_accepted_six_zero.body.includes('assert "accepted-targets.json" not in bodies')&&cr.restore_accepted_six_zero.body.includes('assert failed["status"]=="FAILED"'));

 const helper=cr.restore_accepted_six_zero.body;
 C("four_parts_total",[2097152,2097152,2097152,438749].reduce((x,y)=>x+y,0)===6730205);
 for(const [id,s]of[
  ["fixed_zip_hash",'assert len(raw)==arc["bytes"] and sha(raw)==arc["sha256"]'],
  ["directory_count_bound",'assert len(entries)==arc["member_count"] and 1<=len(entries)<=133'],
  ["expanded_bytes_bound",'assert sum(item.file_size for item in entries)<=256*1024**2'],
  ["complete_manifest_set",'assert set(manifest["files"])==set(bodies)-{"artifact-bindings.json"}'],
  ["only_source_object_written",'for suffix,data in ((".lean",source),(".olean",obj)):'],
  ["genuine_report_pass",'assert custody["checks_failed"]==0 and custody["blockers"]==[]'],
  ["genuine_report_partition",'assert custody["original_cohort_status"]=="FAILED_FIRST_MODULE_ACCEPTED"'],
  ["genuine_report_run_job",'assert original["run_id"]==identity["run_id"] and original["job_id"]==identity["job_id"]'],
  ["genuine_report_head",'assert original["head_sha"]==identity["head"] and original["run_attempt"]==1'],
  ["genuine_report_archive",'assert original["artifact_bytes"]==arc["bytes"] and original["artifact_sha256"]==arc["sha256"]'],
  ["genuine_report_carrier",'assert custody["carrier"]["commit"]==arc["carrier_commit"]'],
  ["computed_whole_identity",'assert archived["computed_git_blob"]==arc["git_blob"]'],
  ["stored_whole_absent",'assert archived["path"] is None and archived["git_blob"] is None'],
  ["whole_blob_status_absent",'assert archived["whole_blob_status"]=="ABSENT"'],
  ["member_bytes_and_name",'assert {k:item[k] for k in pin}==pin and item["member"]==member'],
  ["member_carrier_path",'assert item["carrier_path"]==arc["carrier_path"]+"/members/"+member']
 ])C("restore_guard:"+id,helper.includes(s));
 const xd=I.cross_delta;let revised=I.initial_controller;
 C("cross_binding_exact_two_regions",xd.patches.length===2);
 for(const p of xd.patches){C("cross_binding_occurrences:"+p.id,revised.split(p.before).length-1===p.occurrences);revised=revised.split(p.before).join(p.after);}
 C("cross_binding_whole_forward",revised===c);
 for(const p of xd.patches.slice().reverse())revised=revised.split(p.after).join(p.before);
 C("cross_binding_whole_inverse",revised===I.initial_controller);
 const bad=checks.filter(x=>!x.pass);
 return {schema:"p196-six-zero-repaired-gate-source-checks-v1",status:"SOURCE_CHECKS_ONLY_CUSTODY_PENDING",checks,checks_passed:checks.length-bad.length,checks_failed:bad.length,failures:bad.map(x=>x.id),region_pins:Object.fromEntries(Object.entries(cr).map(([name,x])=>[name,{kind:x.kind,pin:H(x.body)}])),original_payload_reads:0,native_invocations:0};
}

