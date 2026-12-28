(function verifySeventhAfterSixth625(I,G){
 const T=k=>I[k].text,P=k=>I[k].pin,J=k=>JSON.parse(T(k)),{declarations,assignment,stable}=eval(T("syntax"));
 const checks=[];const ck=(id,pass,detail=null)=>checks.push({id,pass:!!pass,...(detail===null?{}:{detail})}),eq=(id,a,b)=>ck(id,stable(a)===stable(b));
 const C=J("config"),A=J("seventh_acceptance"),PA=J("actual_sixth625_admission"),outer=J("outer"),rp=J("result_plan"),api=J("api"),inverse=J("inverse"),R=J("runtime"),pub=J("seventh_publication"),SP=J("seventh_source_plan"),target=J("seventh_target"),master=J("seventh_master"),map=J("actual_map"),parentReceipt=J("actual_receipt"),required=J("required105"),contract=J("contract");
 for(const [role,v]of Object.entries(I))eq("complete_ordinary_identity:"+role,G.textPin(v.text),v.pin);
 const generatorInputs={};for(const row of J("generator_input_inventory").inputs){generatorInputs[row.role]=I[row.role];eq("generator_input:"+row.role,P(row.role),row.pin);}
 const generated=eval(T("generator"))(generatorInputs,G);
 for(const [role,value]of Object.entries(generated))eq("generator_complete_output:"+role,value,T(role));
 for(const [name,delta]of Object.entries(inverse.files)){
  const bRole={wrapper:"baseline_outer",workflow:"baseline_workflow",result_reassembler:"baseline_result_parts",parent_reassembler:"baseline_delta_parts",outer:"baseline_plan",result_plan:"baseline_current_result_plan"}[name];
  eq("inverse_baseline_pin:"+name,P(bRole),delta.baseline);eq("inverse_current_pin:"+name,P(name),delta.current);
  if(delta.ordered_groups){let f=T(bRole);for(let n=0;n<delta.ordered_groups.length;n++){const d=delta.ordered_groups[n];eq("inverse_occurrence_count:"+name+":"+n,d.old_offsets_utf16.length,d.new_offsets_utf16.length);for(let i=0;i<d.old_offsets_utf16.length;i++)eq("forward_span:"+name+":"+n+":"+i,f.slice(d.old_offsets_utf16[i],d.old_offsets_utf16[i]+d.old.length),d.old);for(const q of [...d.old_offsets_utf16].reverse())f=f.slice(0,q)+d.new+f.slice(q+d.old.length);}eq("complete_forward:"+name,f,T(name));
   let r=T(name);for(let n=delta.ordered_groups.length-1;n>=0;n--){const d=delta.ordered_groups[n];for(let i=0;i<d.new_offsets_utf16.length;i++)eq("reverse_span:"+name+":"+n+":"+i,r.slice(d.new_offsets_utf16[i],d.new_offsets_utf16[i]+d.new.length),d.new);for(const q of [...d.new_offsets_utf16].reverse())r=r.slice(0,q)+d.old+r.slice(q+d.new.length);}eq("complete_reverse:"+name,r,T(bRole));
  }else{
   let f=J(bRole),r=J(name);for(const d of delta.groups){const key=d.path[0];eq("JSON_before:"+name+":"+key,Object.hasOwn(f,key)?f[key]:null,d.before_present?d.before:null);eq("JSON_after:"+name+":"+key,Object.hasOwn(r,key)?r[key]:null,d.after_present?d.after:null);if(d.after_present)f[key]=d.after;else delete f[key];if(d.before_present)r[key]=d.before;else delete r[key];}
   const ordered=(o,keys)=>Object.fromEntries(keys.map(k=>[k,o[k]]));
   eq("JSON_complete_forward:"+name,JSON.stringify(ordered(f,delta.after_order),null,2)+"\n",T(name));eq("JSON_complete_reverse:"+name,JSON.stringify(ordered(r,delta.before_order),null,2)+"\n",T(bRole));
  }
 }
 let top=0,nested=0;const changed=[];
 for(const family of api.families){const bt=T(family.baseline_role),at=T(family.current_role),bd=declarations(bt),ad=declarations(at);
  eq("API_baseline_file:"+family.name,G.textPin(bt),family.baseline);eq("API_current_file:"+family.name,G.textPin(at),family.current);eq("API_inventory:"+family.name,bd.map(x=>[x.kind,x.name,x.indent]),ad.map(x=>[x.kind,x.name,x.indent]));eq("API_decl_count:"+family.name,ad.length,family.declarations.length);
  eq("API_whole_equal_flag:"+family.name,bt===at,family.unchanged_complete_file);
  for(let n=0;n<ad.length;n++){const d=family.declarations[n];eq("API_header_unchanged:"+family.name+":"+n,bd[n].header===ad[n].header,d.unchanged_header);eq("API_body_unchanged:"+family.name+":"+n,bd[n].definition===ad[n].definition,d.unchanged_complete_definition);
   for(const [side,actual,stated]of family.unchanged_complete_file?[["same",ad[n],d.same]]:[["before",bd[n],d.before],["after",ad[n],d.after]]){
    const base=family.name+":"+n+":"+side;eq("API_full_span:"+base,Object.fromEntries(Object.keys(actual).map(k=>[k,stated[k]])),actual);eq("API_header_pin:"+base,G.textPin(stated.header),stated.header_pin);eq("API_body_pin:"+base,G.textPin(stated.definition),stated.definition_pin);ck("API_half_open_header:"+base,actual.start_utf16<actual.header_end_utf16&&actual.header_end_utf16<=actual.end_utf16&&!actual.header.endsWith("\n"));
   }
   if(family.name==="wrapper"){if(ad[n].indent===0)top++;else nested++;if(!d.unchanged_complete_definition)changed.push(d.name);}
  }
 }
 eq("wrapper_top_count",top,31);eq("wrapper_nested_count",nested,4);eq("wrapper_changed_function_inventory",changed,["common","result_contract","exact_native_bundle","intake_plan","original_recovered","restore","actual_intake","intake","pack"]);
 const W=T("wrapper"),WF=T("workflow"),lit=k=>assignment(W,k),B=J("baseline_plan");
 const constants={BRANCH:C.branch,WORKFLOW:C.workflow,SOURCE:C.source.commit,SOURCE_TREE:C.source.tree,SOURCE_PLAN_PATH:C.source.plan_path,SOURCE_PLAN_SHA:P("seventh_source_plan").sha256,SOURCE_PLAN_BYTES:P("seventh_source_plan").bytes,BUNDLE_SHA:C.source.bundle.sha256,BUNDLE_BYTES:C.source.bundle.bytes,PARENT:C.parent_input,PARENT_ANCESTRY:C.parent_ancestry,HELPERS:outer.helpers,ARTIFACTS:{base:outer.artifacts.base,delta:outer.artifacts.delta},SOURCE_BINDING:outer.source,ORIGINAL_INTAKE:outer.original_intake,APPROVALS:outer.approvals,EXPECTED_RESULT:outer.expected_result,TARGET_COUNTS:SP.target_counts,TARGET_ORDER:SP.target_order,ACCEPTED_TARGET_ORDER:[C.module],DELTA_ARCHIVE_PATH:J("actual_input_parts").original_member_path,DELTA_ZIP:outer.artifacts.delta.archive,DELTA_MANIFEST:J("actual_input_pack_receipt").delta_manifest_sha256};
 for(const [k,v]of Object.entries(constants))eq("literal_control:"+k,lit(k),v);
 eq("runner_full",outer.runner,{path:C.control_prefix+"/hosted_prefix_intake.py",sha256:P("wrapper").sha256,bytes:P("wrapper").bytes});
 eq("outer_keys_preserved",Object.keys(outer).sort(),Object.keys(B).sort());eq("limits_whole",outer.limits,B.limits);eq("fixed_limits",lit("LIMITS"),C.limits);
 const validator=P("baseline_current_validator"),transport=P("baseline_output_transport");
 for(const k of ["PARENT_INTAKE","RESULT_INTAKE","CURRENT_RESULT_INTAKE"])eq("current279f:"+k,lit(k),validator.sha256);
 for(const k of ["INPUT_TRANSPORT","OUTPUT_TRANSPORT"])eq("current39b5:"+k,lit(k),transport.sha256);
 eq("result_controller_size",outer.result_intake.controller_bytes,validator.bytes);eq("result_controller_hash",outer.result_intake.controller_sha256,validator.sha256);
 eq("original_proof_result_controller",SP.required_result_intake,{path:lit("RESULT_INTAKE_PATH"),sha256:validator.sha256,bytes:validator.bytes});
 eq("original_plan_parent_controller",SP.intake_sha256,validator.sha256);eq("current_result_controller",rp.intake_sha256,validator.sha256);
 eq("original_plan_input_pairs",SP.native_input.pairs,625);eq("original_plan_input_receipt",SP.native_input.intake_receipt_sha256,P("actual_receipt").sha256);eq("original_plan_input_map",SP.native_input.modules_sha256,P("actual_map").sha256);eq("original_plan_input_plan",SP.native_input.source_plan_sha256,P("baseline_current_result_plan").sha256);
 eq("result_transport_whole",rp.transport_artifact,J("original_native_transport"));eq("result_plan_only_status_transport",Object.fromEntries(Object.entries(rp).filter(([k])=>!["status","transport_artifact"].includes(k))),Object.fromEntries(Object.entries(J("baseline_current_result_plan")).filter(([k])=>!["status","transport_artifact"].includes(k))));
 eq("plan_historical_base",SP.base_commit,C.source.historical_plan_base);eq("source_local_parent",SP.proposal_parent_commit,C.source.parent);ck("three_source_contexts_distinct",new Set([C.source.historical_plan_base,C.source.parent,C.source.bundle_base]).size===3);
 eq("source_freeze_commit",J("original_source_freeze").source_commit,C.source.commit);eq("source_freeze_tree",J("original_source_freeze").source_tree,C.source.tree);
 eq("single_target",SP.target_order,[C.module]);eq("target_counts",SP.target_counts,C.original_target_counts);eq("target_source",SP.modules[C.module].sha256,C.target.source.sha256);eq("target_endpoints",target.endpoints,C.endpoints);eq("target_module",target.module,C.module);
 eq("accepted_tuple",A.exact_tuple,C.target);eq("accepted_schema",A.schema,C.root_approval_schema);eq("accepted_status",A.status,C.root_approval_status);
 for(const [key,value]of Object.entries({compiled:true,new_accepted_modules:1,new_accepted_endpoints:2,new_accepted_runtime_maps:0,official_same_object_replay:true,imported_axiom_audit:true,imported_full_type_print:false,runtime_successor_map:null,root_passed:33}))eq("accepted_gate:"+key,A[key],value);
 ck("accepted_root33",A.root_bindings.length===33&&A.root_bindings.every(x=>x.pass===true));eq("accepted_producer",A.producer,C.original_producer);
 eq("accepted_input625",A.accepted_input.pairs,625);eq("accepted_required105",A.accepted_input.required_record_count,105);eq("accepted_parent_admission",A.accepted_input.admission,P("actual_sixth625_admission"));
 for(const [role,key]of [["actual_map","map"],["actual_receipt","receipt"],["baseline_current_result_plan","plan"]])eq("accepted_input_pin:"+key,A.accepted_input[key],P(role));
 for(const k of ["all_full_records_equal"])eq("accepted_input_true:"+k,A.accepted_input[k],true);
 for(const k of ["accepted_inputs_recompiled","accepted_inputs_replayed"])eq("accepted_input_false:"+k,A.accepted_input[k],false);
 for(const k of ["all_exit_codes_zero","all_wall_timeouts_false","same_object","source_unchanged"])eq("accepted_proof_receipts:"+k,A.original_proof_receipts[k],true);
 eq("parent_admission_kind",PA.actual_input.kind,"ACTUAL_SIXTH_ON_CARRY625");eq("parent_admission_pairs",PA.actual_input.pairs,625);eq("parent_admission_checks",PA.verification.all_checks_pass,true);eq("parent624_preserved",PA.parent.all624_complete_records_unchanged,true);
 eq("parent_added_sixth",PA.added.module,"P196.NeutralNineCap.EightBulkPhaseNineSixthProfile");eq("parent_proof_reuse",PA.added.proof_reused_without_recompilation,true);eq("parent_new_credit",PA.added.new_mathematical_credit,0);
 eq("parent_receipt_hash",P("actual_receipt").sha256,C.parent_input.intake_receipt_sha256);eq("parent_modules_hash",P("actual_map").sha256,C.parent_input.modules_sha256);eq("parent_plan_hash",P("baseline_current_result_plan").sha256,C.parent_input.source_plan_sha256);
 eq("parent_ancestry",parentReceipt.ancestry,C.parent_ancestry);eq("parent_edges",parentReceipt.ancestry.serial_native_edges,3);eq("parent_depth",parentReceipt.ancestry.maximum_effective_ancestry_depth,19);
 eq("complete625_keys",Object.keys(map).sort(),Object.keys(master.verified_import_bindings).sort());eq("complete625_count",Object.keys(map).length,625);
 for(const [name,record]of Object.entries(map))eq("original_complete_record:"+name,record,master.verified_import_bindings[name]);
 eq("required105_count",required.count,105);eq("required105_records",Object.keys(required.records).length,105);
 for(const [name,record]of Object.entries(required.records))eq("required_complete_record:"+name,record,map[name]);
 ck("no_existing_seventh",!Object.hasOwn(map,C.module));eq("expected626_arithmetic",outer.expected_result.pairs,Object.keys(map).length+1);eq("expected_one_new_pair",outer.expected_result.accepted_target_count,1);eq("expected_reused625",outer.expected_result.reused_existing_pair_count,625);eq("expected_two_endpoints",outer.expected_result.accepted_endpoint_count,2);
 const currentBodies=Object.fromEntries(declarations(W).filter(d=>d.indent===0).map(d=>[d.name,d.definition]));
 for(const [name,fragment]of [
 ["actual_intake",'all(modules[name] == item for name, item in old_modules.items())'],
 ["actual_intake",'set(modules) == set(old_modules) | names and not set(old_modules) & names'],
 ["actual_intake",'rec["compilers_invoked"] == rec["checkers_invoked"] == rec["graph_queries_invoked"] == 0'],
 ["actual_intake",'ancestry["serial_native_edges"] == 4 and ancestry["maximum_effective_ancestry_depth"] == 20'],
 ["actual_intake",'ancestry["root_input"] == parent_receipt["ancestry"]["root_input"]'],
 ["original_recovered",'actual = helper.recovered(accepted, old_plan, utility)'],
 ["pack",'rec["original_receipts_rewritten"] is False and rec["proof_or_intake_invocations"] == 0'],
 ["intake",'\"--parent-intake\", str(c[\"root\"] / \"accepted625/intake\")'],
 ["common",'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'],
 ["common",'seventh_approval["imported_full_type_print"] is False']])ck("consumption_guard:"+name+":"+fragment,currentBodies[name].includes(fragment));
 for(const family of api.families.filter(f=>["validator","transport","c6b","c458","base_parts","base_content"].includes(f.name)))ck("unchanged_entire_helper:"+family.name,family.unchanged_complete_file);
 const V=T("baseline_current_validator");
 ck("full_current_binding_equality",V.includes('parent_modules = parent["modules"]')&&V.includes('assert master["verified_import_bindings"] == parent_modules'));
 ck("full_clone_recovery_preserved",V.includes("before_cloned_parent_recovery")&&V.includes("before_current_binding"));
 ck("c6b_history_required",V.includes(P("baseline_c6b_history").sha256));ck("c458_history_preserved",T("baseline_c6b_history").includes(P("baseline_c458_history").sha256));
 const nativeParts=J("original_native_parts"),parentParts=J("actual_input_parts"),dir=J("directory"),obs=pub.archive_directories.find(x=>x.artifact_id===C.original_archive_id),nativeTransport=J("original_native_transport"),pack=J("actual_input_pack_receipt");
 eq("directory_whole_original_observation",dir.historical_first_collector_directory_observation,obs);eq("directory_complete_member_count",obs.members.length,1924);eq("directory_expanded_bound",obs.expanded_bytes,308278462);
 eq("native_archive28parts",nativeParts.parts.length,28);eq("native_archive_total",nativeParts.parts.reduce((s,x)=>s+x.bytes,0),nativeParts.archive_bytes);eq("native_archive_sha",nativeParts.archive_sha256,obs.archive_sha256);eq("native_archive_size",nativeParts.archive_bytes,obs.archive_bytes);
 eq("parent_archive77parts",parentParts.parts.length,77);eq("parent_archive_total",parentParts.parts.reduce((s,x)=>s+x.bytes,0),parentParts.original_member_bytes);eq("parent_zip_receipt_sha",parentParts.original_member_sha256,pack.delta_archive_sha256);eq("parent_zip_receipt_size",parentParts.original_member_bytes,pack.delta_archive_bytes);eq("parent_packed_input",pack.accepted_input,C.parent_input);eq("parent_pack_producer",pack.producer_sha256,transport.sha256);eq("parent_pack_proof_zero",pack.proof_or_intake_invocations,0);
 const rows=new Map(R.leaves.map(x=>[x.path,x]));
 for(const [kind,parts]of [["native",nativeParts.parts],["parent",parentParts.parts]])for(let i=0;i<parts.length;i++){const r=parts[i];ck("part_safe_path:"+kind+":"+i,!r.path.startsWith("/")&&!r.path.includes("\\")&&!r.path.split("/").includes(".."));ck("part_positive_bound:"+kind+":"+i,Number.isSafeInteger(r.bytes)&&r.bytes>0&&r.bytes<=4194304);eq("part_exact_runtime:"+kind+":"+i,rows.get(r.path)?.pin,{git_blob:r.git_blob_sha,sha256:r.sha256,bytes:r.bytes});eq("part_opaque_metadata_only:"+kind+":"+i,rows.get(r.path)?.opaque,true);}
 const nativeRow=pub.files.find(x=>x.path===C.original_prefix+"/original_output/result_packet/native_result.zip");
 eq("native_result_full_identity",outer.artifacts.original_result.file,{path:nativeRow.path,sha256:nativeRow.sha256,bytes:nativeRow.bytes,git_blob:nativeRow.git_blob_sha});eq("native_result_transport_size",nativeTransport.bytes,nativeRow.bytes);eq("native_result_transport_hash",nativeTransport.sha256,nativeRow.sha256);ck("reconstructed_native_archive_excluded_from_sparse",!rows.has(nativeRow.path));
 eq("parent_virtual_blob_uncreated",parentParts.original_member_git_blob_created,false);ck("reconstructed_parent_archive_excluded_from_sparse",!rows.has(parentParts.original_member_path));
 for(const [key,wanted]of Object.entries({ARCHIVE_SHA:nativeParts.archive_sha256,ARCHIVE_BYTES:nativeParts.archive_bytes,MANIFEST_SHA:P("original_native_parts").sha256,MANIFEST_BYTES:P("original_native_parts").bytes,DIRECTORY_SHA:P("directory").sha256,DIRECTORY_BYTES:P("directory").bytes,MEMBER_SHA:nativeRow.sha256,MEMBER_BYTES:nativeRow.bytes,MEMBER_GIT:nativeRow.git_blob_sha,MEMBER_REL:nativeRow.path}))eq("native_assembler_constant:"+key,assignment(T("result_reassembler"),key),wanted);
 for(const [key,wanted]of Object.entries({ZIP_SHA:parentParts.original_member_sha256,ZIP_BYTES:parentParts.original_member_bytes,ZIP_GIT_BLOB:parentParts.original_member_git_blob_sha,MANIFEST_SHA:P("actual_input_parts").sha256,MANIFEST_BYTES:P("actual_input_parts").bytes,ARCHIVE_REL:parentParts.original_member_path}))eq("parent_assembler_constant:"+key,assignment(T("parent_reassembler"),key),wanted);
 eq("runtime141",R.leaves.length,141);eq("runtime22ordinary",R.leaves.filter(x=>!x.opaque).length,22);eq("runtime119opaque",R.leaves.filter(x=>x.opaque).length,119);eq("runtime_unique",new Set(R.leaves.map(x=>x.path)).size,R.leaves.length);
 const sparse=WF.split("          sparse-checkout: |\n")[1].split("          sparse-checkout-cone-mode:")[0].split("\n").filter(x=>x.trim()).map(x=>x.trim().slice(1));eq("workflow_exact_runtime_paths",sparse,R.leaves.map(x=>x.path));
 for(const r of R.leaves){ck("runtime_safe_path:"+r.path,!r.path.startsWith("/")&&!r.path.includes("\\")&&!r.path.split("/").includes(".."));eq("runtime_mode_type:"+r.path,[r.mode,r.type],["100644","blob"]);ck("runtime_pin_format:"+r.path,/^[a-f0-9]{40}$/.test(r.pin.git_blob)&&/^[a-f0-9]{64}$/.test(r.pin.sha256)&&Number.isSafeInteger(r.pin.bytes)&&r.pin.bytes>0);}
 for(const [key,binding]of Object.entries(outer.helpers))eq("helper_runtime_binding:"+key,rows.get(binding.path)?.pin.sha256,binding.sha256);
 for(const binding of [outer.runner,...Object.values(outer.approvals),outer.original_intake.plan,outer.result_intake.plan])eq("ordinary_runtime_binding:"+binding.path,rows.get(binding.path)?.pin.sha256,binding.sha256);
 eq("workflow_plan_guard_count",WF.split(P("outer").sha256).length-1,1);ck("workflow_branch_guard",WF.includes("github.ref == 'refs/heads/"+C.branch+"'")&&WF.includes("assert os.environ['GITHUB_REF_NAME']=='"+C.branch+"'"));ck("workflow_first_retry_field",WF.includes("original_seventh_native_retried")&&!WF.includes("original_sixth_native_retried"));
 eq("workflow_all_timeouts_unchanged",[...WF.matchAll(/timeout-minutes:[^\n]+|timeout --signal=[^\n]*?python3/g)].map(x=>x[0]),[...T("baseline_workflow").matchAll(/timeout-minutes:[^\n]+|timeout --signal=[^\n]*?python3/g)].map(x=>x[0]));
 ck("no_accidental_historical_path_rewrite",!W.includes("EightSixthAfterSixth625")&&!WF.includes("EightSixthAfterSixth625"));
 eq("contract14_obligations",contract.obligations.length,14);for(const ob of contract.obligations)for(const supplier of ob.suppliers)eq("contract_supplier:"+ob.id+":"+supplier.role,P(supplier.role),supplier.pin);
 eq("actual626_pending",contract.actual626,null);eq("no_reuse_widening",contract.performance.reuse_profile_widened,false);eq("performance_unmeasured",contract.performance.measured_for_current_parent,false);eq("full_recursion_required",contract.performance.full_recursive_validation,true);
 for(const [key,value]of Object.entries(contract.actions))eq("author_action_zero:"+key,value,0);
 eq("all_output_actuals_null",Object.entries(C.output).filter(([k])=>k.startsWith("actual_")||k==="acceptance").map(([,v])=>v),[null,null,null,null]);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.e8.seventh-after-sixth625-intake01.author-static-checks.v1",status:failed.length?"FAIL":"PASS",passed:checks.length-failed.length,failed:failed.length,checks};
})