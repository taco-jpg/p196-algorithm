function applyGuardedOfficialShapeCorrection(input, H) {
 const clone=x=>JSON.parse(JSON.stringify(x)), j=x=>JSON.stringify(x,null,2)+"\n";
 const s=clone(input.state);s.raw={};s.changed=[];s.history_aliases=[];
 const pin=f=>({bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});
 function keep(path){const p="history/official_shape_correction_0001/"+path;if(!s.files[p]){s.files[p]={...clone(input.state.files[path]),path:p};s.history_aliases.push({old_path:path,history_path:p,pin:pin(input.state.files[path])});}}
 function put(path,raw){if(input.state.files[path]&&!s.changed.includes(path)){keep(path);s.changed.push(path);}s.raw[path]=raw;s.files[path]={path,mode:"100644",...H.pinText(raw)};return s.files[path];}
 for(const p of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"])keep(p);
 put("history/official_shape_correction_0001/Root_partial_review.json",input.root_partial_raw);
 const finding=JSON.parse(input.root_partial_raw),shape=JSON.parse(input.state.raw["expected_official_protection_shape.json"]),requirements=input.state.requirements;
 if(finding.reviewed_commit!==input.parent_commit||finding.defect_rows.length!==4)throw Error("unexpected bound finding");
 const row_edits=[];
 for(const d of finding.defect_rows){
  const i=shape.original_fixed_files.findIndex(x=>x.path===d.path),r=requirements.destinations.find(x=>x.path===d.path);
  if(i<0||!r)throw Error("missing exact current row");
  const before=clone(shape.original_fixed_files[i]),after={...before,sha256:r.sha256,bytes:r.bytes};
  if(before.sha256!==d.actual.sha256||before.bytes!==d.actual.bytes||after.sha256!==d.expected.sha256||after.bytes!==d.expected.bytes)throw Error("finding and current requirement disagree");
  row_edits.push({index:i,path:d.path,before,after});shape.original_fixed_files[i]=after;
 }
 put("expected_official_protection_shape.json",j(shape));s.official_shape=shape;
 const plan=clone(input.state.plan),oldPlan=pin(input.state.files["plan.json"]);
 plan.expected_official_protection_shape_sha256=s.files["expected_official_protection_shape.json"].sha256;
 put("plan.json",j(plan));s.plan=plan;
 const beforeCode=input.state.raw["run_first_compile.py"],beforeLiteral="PLAN_SHA = '"+oldPlan.sha256+"'",afterLiteral="PLAN_SHA = '"+s.files["plan.json"].sha256+"'";
 if(beforeCode.split(beforeLiteral).length!==2)throw Error("expected unique PLAN_SHA assignment");
 const afterCode=beforeCode.replace(beforeLiteral,afterLiteral);
 if(afterCode.replace(afterLiteral,beforeLiteral)!==beforeCode)throw Error("non-exact coordinator inverse");
 put("run_first_compile.py",afterCode);
 const programEdit={path:"run_first_compile.py",before:pin(input.state.files["run_first_compile.py"]),after:pin(s.files["run_first_compile.py"]),before_text:beforeLiteral,after_text:afterLiteral,count:1,before_offset:beforeCode.indexOf(beforeLiteral),forward_exact:true,inverse_exact:true,program_executions:0};
 const named=JSON.parse(input.state.raw["metadata/named_dispatch_fields.json"]);named.source_sha256=s.files["run_first_compile.py"].sha256;named.source_bytes=s.files["run_first_compile.py"].bytes;put("metadata/named_dispatch_fields.json",j(named));
 const dispatch=clone(input.state.dispatch_contract);
 for(const r of dispatch.bindings)if(r.path==="plan.json"||r.path==="run_first_compile.py")r.identity=pin(s.files[r.path]);
 put("activation_dispatch_contract.json",j(dispatch));s.dispatch_contract=dispatch;
 const derivative=JSON.parse(input.state.raw["derivations/run_first_compile.py.json"]);
 derivative.operations.push({label:"current official protection shape plan digest",before:beforeLiteral,after:afterLiteral,count:1,before_offsets:[programEdit.before_offset]});
 derivative.after=pin(s.files["run_first_compile.py"]);derivative.operation_count+=1;derivative.substitution_count+=1;
 derivative.current_continuation={parent_commit:input.parent_commit,Root_partial_commit:input.Root_partial_commit,prior_derivative_checks_adopted:227,prior_derivations_replayed:0,new_exact_edit:programEdit};
 put("derivations/run_first_compile.py.json",j(derivative));
 const summary=JSON.parse(input.state.raw["derivations/summary.json"]),sr=summary.programs.find(x=>x.path==="run_first_compile.py");
 sr.after=pin(s.files["run_first_compile.py"]);sr.operation_count+=1;sr.substitution_count+=1;summary.operation_count+=1;summary.substitution_count+=1;
 summary.current_continuation={parent_commit:input.parent_commit,Root_partial_commit:input.Root_partial_commit,exact_immediate_program_operations:1,exact_immediate_program_substitutions:1,prior_checks_replayed:0};
 put("derivations/summary.json",j(summary));
 const delta={schema:"p196-guarded-horn-official-shape-correction-0001-v1",status:"INERT_NARROW_CORRECTION_PENDING_ROOT_DELTA_REVIEW",parent_commit:input.parent_commit,parent_tree:input.parent_tree,Root_partial_review_commit:input.Root_partial_commit,Root_partial_review:pin(s.files["history/official_shape_correction_0001/Root_partial_review.json"]),rows:row_edits,affected_row_count:4,scalar_identity_substitutions:8,plan_change:{field:"expected_official_protection_shape_sha256",before:input.state.plan.expected_official_protection_shape_sha256,after:plan.expected_official_protection_shape_sha256},program_edit:programEdit,requirements_unchanged:true,execution_inputs_unchanged:true,Lean_source_unchanged:true,decoder_and_producer_unchanged:true,resource_limits_unchanged:true,retained_Root_comparisons:{exact_derivative_passes:227,current_data_passes:599,known_source_defect_resolved:"four stale target-specific rows in original_fixed_files",replayed:0},old_author_checks_replayed:0,source_only:true,execution_authorized:false,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,compiler_calls:0,decoder_calls:0,original_calls:0,ref_mutations:0};
 put("official_shape_correction_0001.json",j(delta));s.delta=delta;s.program_edit=programEdit;
 s.request=clone(input.state.request);s.decoder_request=clone(input.state.decoder_request);
 return s;
}
return {applyGuardedOfficialShapeCorrection};