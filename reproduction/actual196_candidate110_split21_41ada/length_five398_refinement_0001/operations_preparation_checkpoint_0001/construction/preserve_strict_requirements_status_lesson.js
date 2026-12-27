function preserveLengthFiveStrictStatusLesson(I,H,self){
 const texts={},dump=o=>JSON.stringify(o,null,2)+"\n",rows=new Map(I.manifest.data.entries.map(r=>[r.path,{...r}]));
 const put=(path,v)=>{const raw=typeof v==="string"?v:dump(v);texts[path]=raw;const row={path,mode:"100644",...H.pinText(raw)};rows.set(path,row);return row;};
 const original=I.template.raw,from="requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'",to="requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_INPUTS'";
 if(original.split(from).length-1!==1)throw Error("One exact inherited status discriminator required");
 const offset=original.indexOf(from),updated=original.slice(0,offset)+to+original.slice(offset+from.length);
 if(updated.slice(0,offset)+from+updated.slice(offset+to.length)!==original)throw Error("Exact status inverse required");
 put("templates/restore_inputs.py.template",updated);
 rows.set("history/before_strict_status_lesson/restore_inputs.py.template",{path:"history/before_strict_status_lesson/restore_inputs.py.template",mode:"100644",...I.template.pin});
 rows.set("history/before_strict_status_lesson/manifest.json",{path:"history/before_strict_status_lesson/manifest.json",mode:"100644",...I.manifest.pin});
 const checks=[];
 const check=(id,actual,expected)=>checks.push({id,actual,expected,status:JSON.stringify(actual)===JSON.stringify(expected)?"PASS":"FAIL"});
 check("single.strict.status",(updated.match(/requirements\['status'\] == '([^']+)'/)||[])[1],"BOUND_EXACT_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_INPUTS");
 check("producer.same.status",I.prepare.raw.includes('status:"BOUND_EXACT_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_INPUTS"'),true);
 check("false.pending.conjunct.preserved",updated.includes("requirements['source_api_review_pending'] is False"),true);
 check("receipt.fourteen.preserved",updated.includes("'source_object_import_pairs': 14"),true);
 check("fourteen.fifteen.scope.preserved",updated.includes("requirements['accepted_dependencies'] == 14 and requirements['target_closure'] == 15"),true);
 check("genuine.FULL.still.pending",I.pending.generic_length_FULL,null);
 check("genuine.object.still.pending",I.pending.generic_length_object,null);
 check("actual.tuple.still.pending",I.pending.generic_length_actual_tuple,null);
 check("final.requirements.still.pending",I.pending.final_requirements,null);
 check("final.plan.still.pending",I.pending.final_plan,null);
 check("target.execution.false",I.pending.target_execution_authorized,false);
 check("future.binder.requires.FULL",I.bind.raw.includes('if(!c.generic_length_FULL||!s.extra||!fullGuardText||fullGuardText.includes("BEGIN_UNBOUND_"))throw Error'),true);
 check("future.binder.rejects.unbound",I.bind.raw.includes('throw Error("Unbound final source "+path)'),true);
 if(checks.some(r=>r.status!=="PASS"))throw Error("New status lesson has failed metadata comparison");
 put("construction/preserve_strict_requirements_status_lesson.js",self);
 const lesson={
  schema:"p196.lengthfive398.strict_requirements_status_lesson.v1",
  status:"INERT_TEMPLATE_CORRECTED_FULL_PREREQUISITE_STILL_PENDING",
  origin:{structural32_failed_operations:"d659ba9a70aa0d69ec9dca2183437095388f3ab0",actual_run:52162640725,actual_phase:"EXACT_INPUT_RESTORATION",compile_calls:0,official_calls:0,corrected_source:"12818ba0c63e3421a906ce56f93d9d417183c45b"},
  current_exact_expected_status:"BOUND_EXACT_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_INPUTS",
  strict_single_expected_status:true,source_api_review_pending_must_be_false:true,
  current_template_receipt_import_pairs:14,
  producer_source:{path:"construction/prepare_current_inputs.js",...I.prepare.pin},
  template_before:I.template.pin,template_after:H.pinText(updated),
  additional_dependency:"P196.FoldedDFAMonitor.NativeRefinements.GenericLengthModuloMemory0001",
  historical_6869_source_is_not_an_accepted_object:true,
  repaired_generic_length_source_API_FULL_and_exact_object_required_before_finalization:true,
  prior_GenericLength_first_attempt_closed:true,
  source_dependency_API_and_object_must_be_rebound_to_the_genuine_repaired_FULL:true,
  acceptance_may_not_be_inferred_from_template_or_old_6869_source:true,
  generic_length_FULL:null,generic_length_object:null,final_requirements:null,final_plan:null,
  old_successful_source_comparisons_replayed:0,template_or_constructor_calls:0,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,ref_calls:0,execution_authorized:false,P196:"UNRESOLVED"
 };
 put("strict_requirements_status_lesson.json",lesson);
 put("strict_status_exact_delta.json",{schema:"p196.lengthfive398.strict_status_literal_delta.v1",path:"templates/restore_inputs.py.template",before:I.template.pin,after:H.pinText(updated),operations:[{offset_utf16:offset,remove:from,insert:to,occurrences:1}],inverse_exact:true,other_template_bytes_unchanged:true,requirements_producer_unchanged:true,helper_and_guard_execution:0});
 put("strict_status_current_checks.json",{schema:"p196.lengthfive398.strict_status_current_comparisons.v1",status:"PASS",checks,total:checks.length,prior_checks_replayed:0,subject_calls:0});
 const manifest=JSON.parse(JSON.stringify(I.manifest.data));manifest.entries=Array.from(rows.values()).sort((a,b)=>a.path.localeCompare(b.path));manifest.entry_count=manifest.entries.length;
 manifest.current_strict_status_lesson={path:"strict_requirements_status_lesson.json",...H.pinText(texts["strict_requirements_status_lesson.json"])};
 manifest.status="INERT_REPAIRED_GENERIC_LENGTH_FULL_PENDING_STRICT_STATUS_TEMPLATE_CORRECTED";
 put("manifest.json",manifest);
 return{prefix:I.prefix,parent:I.parent,base_tree:I.base_tree,texts,rows:Array.from(rows.values()).sort((a,b)=>a.path.localeCompare(b.path)),checks,execution_authorized:false};
}
return preserveLengthFiveStrictStatusLesson;