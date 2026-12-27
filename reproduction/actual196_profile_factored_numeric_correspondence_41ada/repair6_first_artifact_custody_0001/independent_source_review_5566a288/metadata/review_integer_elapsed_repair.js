function reviewIntegerElapsedRepair(o) {
 const checks=[], old=o.old, cur=o.current, before=old["collect_custody.py"].raw, after=cur["collect_custody.py"].raw;
 const add=(id,pass,expected,observed)=>checks.push({id,pass:!!pass,expected,observed});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const count=(s,t)=>s.split(t).length-1;
 const beforeLine='self.state["download_seconds"] = time.monotonic() - start';
 const afterLine='self.state["download_milliseconds"] = int((time.monotonic() - start) * 1000)';
 add("source/one_old_assignment",count(before,beforeLine)===1,1,count(before,beforeLine));
 add("source/one_new_assignment",count(after,afterLine)===1,1,count(after,afterLine));
 add("source/exact_forward_one_substitution",before.replace(beforeLine,afterLine)===after,true,before.replace(beforeLine,afterLine)===after);
 add("source/exact_inverse_one_substitution",after.replace(afterLine,beforeLine)===before,true,after.replace(afterLine,beforeLine)===before);
 add("source/old_seconds_name_absent",!after.includes('"download_seconds"'),false,after.includes('"download_seconds"'));
 add("source/strict_float_rejection_unchanged",after.includes('parse_float=forbidden_number, parse_constant=forbidden_number'),true,after.includes('parse_float=forbidden_number, parse_constant=forbidden_number'));
 add("source/later_phase_strict_state_reload",after.includes('self.state = decode_json(read_regular(self.root / "state.json", 1048576))'),true,after.includes('self.state = decode_json(read_regular(self.root / "state.json", 1048576))'));
 add("source/journal_writer_unchanged",after.includes('replace_json(self.root / "state.json", self.state)'),true,after.includes('replace_json(self.root / "state.json", self.state)'));
 add("source/new_assignment_before_immediate_save",after.includes(afterLine+'\n            self.save()'),true,after.includes(afterLine+'\n            self.save()'));
 const oldRows=old["source_manifest.json"].value.files, newRows=cur["source_manifest.json"].value.files, prev=new Map(oldRows.map(r=>[r.path,r])), next=new Map(newRows.map(r=>[r.path,r]));
 const changed=oldRows.filter(r=>{const n=next.get(r.path);return !n||["bytes","sha256","git_blob"].some(k=>n[k]!==r[k]);}).map(r=>r.path).sort();
 const added=newRows.filter(r=>!prev.has(r.path)).map(r=>r.path).sort();
 add("manifest/only_four_prior_rows_changed",eq(changed,["README.md","collect_custody.py","review_consumer_selectors.json","source_only_boundary.json"].sort()),["README.md","collect_custody.py","review_consumer_selectors.json","source_only_boundary.json"].sort(),changed);
 add("manifest/only_three_added_rows",eq(added,["history/collector_before_integer_elapsed.py","history/integer_elapsed_finding.json","validation/integer_elapsed_delta_result.json"].sort()),["history/collector_before_integer_elapsed.py","history/integer_elapsed_finding.json","validation/integer_elapsed_delta_result.json"].sort(),added);
 add("manifest/no_deleted_rows",oldRows.every(r=>next.has(r.path)),0,oldRows.filter(r=>!next.has(r.path)).length);
 add("manifest/forty_three_total_paths",newRows.length+2===43,43,newRows.length+2);
 for(const r of oldRows)if(!changed.includes(r.path))add("current_binding/unchanged/"+r.path,["bytes","sha256","git_blob"].every(k=>r[k]===next.get(r.path)[k]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},{bytes:next.get(r.path).bytes,sha256:next.get(r.path).sha256,git_blob:next.get(r.path).git_blob});
 for(const path of ["collect_custody.py","review_consumer_selectors.json","source_only_boundary.json","README.md","history/integer_elapsed_finding.json","validation/integer_elapsed_delta_result.json"]){
   const row=next.get(path),pin=cur[path].pin;add("current_binding/raw/"+path,["bytes","sha256","git_blob"].every(k=>pin[k]===row[k]),row,pin);
 }
 const historical=next.get("history/collector_before_integer_elapsed.py");
 add("history/exact_old_collector",["bytes","sha256","git_blob"].every(k=>historical[k]===old["collect_custody.py"].pin[k]),old["collect_custody.py"].pin,historical);
 const req=cur["review_request.json"].value,oldReq=old["review_request.json"].value;
 add("request/current_manifest_descriptor",["bytes","sha256","git_blob"].every(k=>req.source_manifest[k]===cur["source_manifest.json"].pin[k]),cur["source_manifest.json"].pin,req.source_manifest);
 add("request/required_names_and_order_unchanged",eq(req.all_consumed_fields,oldReq.all_consumed_fields),oldReq.all_consumed_fields,req.all_consumed_fields);
 add("request/28_consumed_fields",req.required_field_count===28&&req.all_consumed_fields.length===28,28,req.required_field_count);
 for(const [k,v]of Object.entries(req.required_review_fields)){
   let expected=oldReq.required_review_fields[k];
   if(k==="collector_sha256")expected=cur["collect_custody.py"].pin.sha256;
   if(k==="source_manifest_sha256")expected=cur["source_manifest.json"].pin.sha256;
   add("request/static_field/"+k,typeof v===typeof expected&&eq(v,expected),expected,v);
 }
 for(const r of req.critical_sources){const n=next.get(r.path);add("request/critical_source/"+r.path,n&&["bytes","sha256","git_blob"].every(k=>r[k]===n[k]),n,r);}
 const sel=cur["review_consumer_selectors.json"].value;
 add("selectors/exact_old_span",sel.exact_source_span===old["review_consumer_selectors.json"].value.exact_source_span,old["review_consumer_selectors.json"].value.exact_source_span,sel.exact_source_span);
 add("selectors/span_in_current_collector",after.includes(sel.exact_source_span),true,after.includes(sel.exact_source_span));
 add("selectors/current_collector_descriptor",eq(sel.collector,cur["collect_custody.py"].pin),cur["collect_custody.py"].pin,sel.collector);
 add("selectors/names_match_current_request",eq(sel.consumed_field_names,req.all_consumed_fields),req.all_consumed_fields,sel.consumed_field_names);
 const finding=cur["history/integer_elapsed_finding.json"].value;
 add("finding/before_literal_exact",finding.before===beforeLine,beforeLine,finding.before);
 add("finding/after_literal_exact",finding.after===afterLine,afterLine,finding.after);
 add("finding/old_source_exact",finding.affected_commit===o.oldSubject.commit,o.oldSubject.commit,finding.affected_commit);
 add("finding/old_collector_exact",eq(finding.affected_collector,old["collect_custody.py"].pin),old["collect_custody.py"].pin,finding.affected_collector);
 add("finding/calls_zero",finding.collector_calls===0&&finding.original_archive_requests===0&&finding.compact_parser_calls===0,[0,0,0],[finding.collector_calls,finding.original_archive_requests,finding.compact_parser_calls]);
 const b=cur["source_only_boundary.json"].value;
 for(const k of ["new_original_archive_requests","new_archive_member_inspections","new_workflow_activations","subject_calls","ref_writes"])add("boundary/zero/"+k,b[k]===0,0,b[k]);
 for(const k of ["actual_recovery_source_commit","actual_recovery_run_id","actual_recovery_job_id","actual_held_artifact","actual_member_manifest"])add("boundary/null/"+k,b[k]===null,null,b[k]);
 add("boundary/old_log_closed",b.old_original_log_scope_closed===true&&b.old_original_log_requests===1&&b.old_raw_log_bodies===0&&b.old_stdout_decoder_invocations===0,[true,1,0,0],[b.old_original_log_scope_closed,b.old_original_log_requests,b.old_raw_log_bodies,b.old_stdout_decoder_invocations]);
 add("boundary/source_only",b.source_component_syntax_parsed===false&&b.source_component_executed===false&&b.compiler_acceptance===false&&b.full_kernel_acceptance===false,[false,false,false,false],[b.source_component_syntax_parsed,b.source_component_executed,b.compiler_acceptance,b.full_kernel_acceptance]);
 add("boundary/parent_binding",b.parent===o.currentSubject.parent&&b.parent_tree==="507295ca64affcc3302db53d93c108e59d8e77d2",o.currentSubject.parent,b.parent);
 add("publication/commit_tree_parent",o.commit.sha===o.currentSubject.commit&&o.commit.tree.sha===o.currentSubject.tree&&o.commit.parents.length===1&&o.commit.parents[0].sha===o.currentSubject.parent,o.currentSubject,{commit:o.commit.sha,tree:o.commit.tree.sha,parent:o.commit.parents[0].sha});
 return {schema:"p196-independent-artifact-integer-elapsed-current-delta-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,prior_successes_replayed:0,collector_invocations:0,compact_parser_invocations:0,archive_requests:0,subject_calls:0};
}
return reviewIntegerElapsedRepair;
