function VerifySeamIntake02(I,H,G){
 const checks=[];const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));function ck(id,ok,actual=null,expected=null){checks.push({id,pass:!!ok,actual,expected});}
 const text=r=>I[r].text,obj=r=>JSON.parse(text(r)),pin=r=>I[r].pin;
 for(const [r,x]of Object.entries(I))ck("ordinary_identity:"+r,eq(G.textPin(x.text),x.pin),G.textPin(x.text),x.pin);
 const api=obj("api"),rt=obj("runtime"),parent=obj("parent_runtime"),dep=obj("dependencies"),inv=obj("inverse"),baseOuter=obj("baseline_outer"),outer=obj("current_outer"),plan=obj("current_result_plan"),oldPlan=obj("baseline_result_plan");
 const parse=eval("("+text("parser")+")"),generate=eval("("+text("generator")+")");
 const rebuilt=generate({wrapper:text("baseline_wrapper"),workflow:text("baseline_workflow"),outer:text("baseline_outer"),result_plan:text("baseline_result_plan"),transport:text("input_transport"),transport_pin:pin("input_transport"),parts:text("baseline_parts"),old_adapter:pin("prior_df79"),adapter:pin("adapter")},G);
 for(const r of ["wrapper","workflow","outer","result_plan","output_transport","parts"]){ck("complete_derivation:"+r,rebuilt.texts[r]===text("current_"+r));ck("inverse_complete:"+r,eq(rebuilt.inverse[r],inv[r]));}
 function literal(s){let out="",quote=null,esc=false;for(let i=0;i<s.length;){let c=s[i];if(quote){out+=c;if(esc)esc=false;else if(c==="\\")esc=true;else if(c===quote)quote=null;i++;continue;}if(c==='"'){quote=c;out+=c;i++;continue;}let m=s.slice(i).match(/^(True|False|None)\b/);if(m){out+=({True:"true",False:"false",None:"null"})[m[1]];i+=m[1].length;}else{out+=c;i++;}}return JSON.parse(out);}
 function constant(src,n){const m=src.match(new RegExp("^"+n+"\\s*=\\s*(.+)$","m"));if(!m)throw Error("constant "+n);return literal(m[1]);}
 const w=text("current_wrapper"),cp=constant(w,"CONTROL_PREFIX"),oldSHA=pin("prior_df79").sha256,newSHA=pin("adapter").sha256;
 ck("fixed_branch",outer.branch==="research/e8-seam-after-left624-intake02");
 ck("fixed_wrapper_branch",constant(w,"BRANCH")===outer.branch);ck("fixed_workflow",constant(w,"WORKFLOW")===outer.workflow_path);
 ck("original_parent_unchanged",constant(w,"PARENT_INTAKE")===oldSHA&&outer.original_intake.controller_sha256===oldSHA);
 ck("original_result_unchanged",constant(w,"RESULT_INTAKE")===oldSHA);
 ck("current_adapter_selected",constant(w,"CURRENT_RESULT_INTAKE")===newSHA&&outer.result_intake.controller_sha256===newSHA&&plan.intake_sha256===newSHA);
 ck("current_adapter_size",outer.result_intake.controller_bytes===pin("adapter").bytes);
 ck("current_adapter_path",outer.result_intake.controller_path===constant(w,"CURRENT_RESULT_INTAKE_PATH")&&outer.result_intake.controller_path===cp+"/intake_after_scalar_moving622_reuse.py");
 ck("original_self_path",plan.intake_path===oldPlan.intake_path&&constant(w,"RESULT_INTAKE_PATH")===oldPlan.intake_path);
 const backPlan={...plan,intake_sha256:oldPlan.intake_sha256};ck("result_plan_only_one_field",eq(backPlan,oldPlan));
 ck("full_plan_artifact_unchanged",eq(plan.transport_artifact,oldPlan.transport_artifact));
 ck("full_source_tuple_unchanged",eq(outer.source,baseOuter.source));
 ck("full_parent_unchanged",eq(outer.accepted_parent,baseOuter.accepted_parent));
 ck("full_expected_result_unchanged",eq(outer.expected_result,baseOuter.expected_result));
 ck("all_limits_unchanged",eq(outer.limits,baseOuter.limits)&&eq(plan.limits,oldPlan.limits)&&eq(constant(w,"LIMITS"),baseOuter.limits));
 ck("all_storage_unchanged",eq(plan.storage,oldPlan.storage));
 ck("wrapper_helpers_exact",eq(constant(w,"HELPERS"),outer.helpers));
 ck("wrapper_artifacts_exact",eq(constant(w,"ARTIFACTS"),{base:outer.artifacts.base,delta:outer.artifacts.delta}));
 ck("wrapper_original_artifact_exact",eq(constant(w,"RESULT_ARTIFACT"),outer.artifacts.original_result));
 ck("wrapper_original_intake_exact",eq(constant(w,"ORIGINAL_INTAKE"),outer.original_intake));
 ck("wrapper_approval_exact",eq(constant(w,"APPROVALS"),outer.approvals));
 const rc={...outer.result_intake};delete rc.plan;ck("wrapper_result_control_exact",eq(constant(w,"RESULT_CONTROL"),rc));
 const pc={...plan};delete pc.status;delete pc.transport_artifact;ck("wrapper_result_plan_control_exact",eq(constant(w,"RESULT_PLAN_CONTROL"),pc));
 ck("input_transport_old_only",constant(w,"INPUT_TRANSPORT")===pin("input_transport").sha256&&outer.helpers.delta_content.sha256===pin("input_transport").sha256&&constant(text("input_transport"),"INTAKE_SHA")===oldSHA);
 ck("output_transport_new_only",constant(w,"OUTPUT_TRANSPORT")===pin("current_output_transport").sha256&&outer.helpers.result_content.sha256===pin("current_output_transport").sha256&&constant(text("current_output_transport"),"INTAKE_SHA")===newSHA);
 ck("input_output_files_distinct",outer.helpers.delta_content.path!==outer.helpers.result_content.path);
 ck("output_only_guard_diff",rebuilt.inverse.output_transport.groups.length===1&&rebuilt.inverse.output_transport.groups[0].name==="output_intake_guard_only");
 ck("original_reassembler_directory",constant(text("current_parts"),"DIRECTORY_REL")===outer.artifacts.original_result.directory.path);
 ck("original_reassembler_directory_digest",constant(text("current_parts"),"DIRECTORY_SHA")===pin("directory").sha256&&constant(text("current_parts"),"DIRECTORY_BYTES")===pin("directory").bytes);
 ck("original_reassembler_member_identity",constant(text("current_parts"),"MEMBER_SHA")===plan.transport_artifact.sha256&&constant(text("current_parts"),"MEMBER_BYTES")===plan.transport_artifact.bytes);
 ck("original_reassembler_original_path",constant(text("current_parts"),"MEMBER_REL")===outer.artifacts.original_result.file.path);
 ck("original_reassembler_one_constant_diff",rebuilt.inverse.parts.groups.length===1);
 ck("adjacent_prior_df79",outer.helpers.prior_result_intake.path===cp+"/intake_after_scalar_moving622_df79_history.py"&&outer.helpers.prior_result_intake.sha256===oldSHA&&outer.helpers.prior_result_intake.bytes===pin("prior_df79").bytes);
 ck("adjacent_c458",outer.helpers.historical_result_intake.path===cp+"/intake_after_scalar_moving622_c458_history.py"&&outer.helpers.historical_result_intake.sha256===pin("historical_c458").sha256);
 const wf=text("current_workflow"),sparse=wf.match(/          sparse-checkout: \|\n([\s\S]*?)          sparse-checkout-cone-mode:/);
 const paths=sparse[1].split("\n").map(s=>s.trim()).filter(Boolean).map(s=>s.replace(/^\//,""));
 ck("129_exact_runtime_paths",paths.length===129&&eq([...paths].sort(),rt.paths.map(p=>p.path).sort()));
 ck("no_duplicate_sparse_paths",new Set(paths).size===paths.length);
 ck("ordinary_runtime_counts",rt.paths.filter(p=>p.kind.includes("ordinary")).length===22&&rt.paths.filter(p=>p.kind==="new_ordinary_control").length===15);
 ck("opaque_metadata_only",rt.paths.filter(p=>p.kind.includes("opaque")).length===107&&rt.opaque_body_reads===0);
 ck("generated_archives_not_checkout",rt.generated_local_only_paths.every(p=>!paths.includes(p)));
 ck("workflow_outer_digest",wf.includes("PREFIX_PLAN_SHA256: '"+pin("current_outer").sha256+"'"));
 ck("workflow_df79_same_guard",wf.includes("('intake_after_scalar_moving622_df79_history.py',plan['helpers']['prior_result_intake'])"));
 ck("workflow_regular_size_sha_ast_guards",["helper==helper.resolve() and helper.is_file() and not helper.is_symlink()","helper.stat().st_size==binding['bytes']","hashlib.sha256(helper.read_bytes()).hexdigest()==binding['sha256']","ast.parse(helper.read_text(encoding='utf-8'),filename=str(helper))"].every(s=>wf.includes(s)));
 ck("workflow_attempt_one",wf.includes("os.environ['GITHUB_RUN_ATTEMPT']=='1'"));
 ck("workflow_permissions_read",wf.includes("permissions:\n  contents: read\n  actions: read\n"));
 ck("workflow_no_stale_namespace",!wf.includes("seam-after-left624-intake01")&&!wf.includes("e8_seam_after_left624_intake01_v1"));
 const bodiesByHash=Object.fromEntries(Object.values(I).map(x=>[x.pin.git_blob,x]));
 const leafMap=Object.fromEntries(rt.paths.map(p=>[p.path,p]));
 const bind=(id,b)=>{const p=leafMap[b.path];ck("consumer_present:"+id,!!p);if(p)ck("consumer_bytes_sha:"+id,p.bytes===b.bytes&&p.sha256===b.sha256);};
 bind("runner",outer.runner);for(const[k,b]of Object.entries(outer.helpers))bind("helper:"+k,b);
 for(const[k,a]of Object.entries(outer.artifacts)){if(a.parts_manifest)bind("parts:"+k,a.parts_manifest);if(a.outer_manifest)bind("outer_parts:"+k,a.outer_manifest);if(a.directory)bind("directory:"+k,a.directory);}
 bind("original_parent_plan",outer.original_intake.plan);bind("current_result_plan",outer.result_intake.plan);for(const[k,b]of Object.entries(outer.approvals))bind("approval:"+k,b);
 ck("opaque_source_bundle_metadata",leafMap[outer.source.bundle.path]?.bytes===outer.source.bundle.bytes);
 const parentRecords=Object.fromEntries(parent.closure.records.map(p=>[p.path,p]));
 for(const p of rt.paths){if(p.kind==="new_ordinary_control"){const b=bodiesByHash[p.git_blob];ck("new_control_full_body:"+p.path,!!b&&b.pin.sha256===p.sha256&&b.pin.bytes===p.bytes);}else{const a=parentRecords[p.path];ck("inherited_full_tree_identity:"+p.path,!!a&&a.entry.sha===p.git_blob&&a.entry.mode===p.mode&&a.entry.type===p.type&&a.entry.size===p.bytes);}}
 for(const node of parent.closure.nodes)ck("canonical_parent_node:"+node.path,G.treeHash(node.tree)===node.sha);
 ck("original_graft_identity",parentRecords[rt.original_graft.path]?.entry.sha===rt.original_graft.tree);
 let declarations=0;for(const s of api.complete_runtime_python){const b=bodiesByHash[s.pin.git_blob];ck("runtime_python_full_body:"+s.path,!!b&&eq(b.pin,s.pin));const defs=parse(b.text,G);ck("runtime_complete_api:"+s.path,eq(defs,s.declarations));
 for(const d of defs){declarations++;ck("header_containment:"+s.path+":"+d.name,d.definition_start_utf16===d.header_start_utf16&&d.header_start_utf16<d.header_end_utf16&&d.header_end_utf16<=d.definition_end_utf16);
 ck("header_slice:"+s.path+":"+d.name,b.text.slice(d.header_start_utf16,d.header_end_utf16)===d.header);
 ck("definition_slice:"+s.path+":"+d.name,b.text.slice(d.definition_start_utf16,d.definition_end_utf16)===d.definition);
 ck("header_pin:"+s.path+":"+d.name,eq(G.textPin(d.header),d.header_pin));ck("definition_pin:"+s.path+":"+d.name,eq(G.textPin(d.definition),d.definition_pin));}}
 ck("218_complete_runtime_declarations",declarations===218,declarations,218);
 for(const c of api.changed_control_comparison){let same=0;for(const d of c.definitions){ck("derivative_header:"+c.role+":"+d.name,d.before.header===d.after.header);if(d.before.definition===d.after.definition)same++;else ck("only_common_namespace:"+c.role+":"+d.name,c.role==="wrapper"&&d.name==="common"&&d.after.definition.split("e8-seam-after-left624-intake02").join("e8-seam-after-left624-intake01")===d.before.definition);}
 ck("whole_functions:"+c.role,same===(c.role==="wrapper"?30:c.role==="parts"?5:17));}
 const inputMap=obj("input_map"),receipt=obj("input_receipt"),required=obj("required101"),native=obj("native_master"),sourcePlan=obj("source_plan"),target=obj("target_receipt"),failed=obj("failed_target"),accepted=obj("seam_admission"),left=obj("left_admission");
 ck("exact624_parent_count",Object.keys(inputMap).length===624&&receipt.pairs===624&&dep.input.pairs===624);
 ck("parent_module_map_pin",outer.accepted_parent.modules_sha256===pin("input_map").sha256&&receipt.modules_sha256===pin("input_map").sha256);
 ck("parent_receipt_pin",outer.accepted_parent.intake_receipt_sha256===pin("input_receipt").sha256);
 ck("parent_source_plan_pin",outer.accepted_parent.source_plan_sha256===pin("original_parent_plan").sha256&&receipt.source_plan_sha256===pin("original_parent_plan").sha256);
 ck("root_LEFT_admission",left.status==="ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_LEFT"&&left.actual.map.sha256===pin("input_map").sha256);
 ck("native_source_parent",eq(sourcePlan.native_input,outer.accepted_parent));
 ck("native_master_parent",eq(native.native_input_contract,outer.accepted_parent));
 ck("all_required_records_preserved",eq(required.records,dep.required101.records)&&eq(required.topological_order,dep.required101.order));
 ck("required_count101",Object.keys(required.records).length===101&&required.topological_order.length===101&&new Set(required.topological_order).size===101);
 const order=new Map(required.topological_order.map((n,i)=>[n,i]));for(const name of required.topological_order){const r=required.records[name];ck("complete_required_record:"+name,eq(r,inputMap[name]));for(const depName of r.imports||[]){if(depName.startsWith("P196."))ck("required_topological_edge:"+name+":"+depName,order.has(depName)&&order.get(depName)<order.get(name));}}
 ck("source_scope_unchanged",eq(sourcePlan.target_order,dep.original_target_order)&&sourcePlan.target_order.length===2);
 ck("original_failed_master",native.status==="failed"&&outer.expected_result.parent_master_status==="failed");
 const selected=plan.transport_artifact.accepted_target_order[0],excluded=outer.expected_result.excluded_target_order[0];
 ck("one_target_three_endpoints",plan.transport_artifact.accepted_target_order.length===1&&outer.expected_result.accepted_target_count===1&&outer.expected_result.accepted_endpoint_count===3);
 ck("accepted_target_exact",selected==="P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam"&&target.module===selected&&native.targets[selected].status==="passed"&&target.status==="passed");
 ck("failed_Heads_excluded",excluded==="P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"&&failed.status==="failed"&&native.targets[excluded].status==="failed"&&!plan.transport_artifact.accepted_targets[excluded]);
 ck("neither_new_target_in_parent",!Object.hasOwn(inputMap,selected)&&!Object.hasOwn(inputMap,excluded));
 ck("root_Seam_accepted",accepted.status==="ACCEPTED_STRICT_SAME_OBJECT_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_SEAM_ONLY"&&accepted.accepted_module_count===1&&accepted.accepted_endpoint_count===3);
 ck("selected_source_unchanged",plan.transport_artifact.accepted_targets[selected].source_sha256===pin("accepted_source").sha256&&target.source_sha256===pin("accepted_source").sha256);
 ck("selected_object_unchanged",plan.transport_artifact.accepted_targets[selected].object_sha256===accepted.object.sha256&&target.object_sha256===accepted.object.sha256);
 ck("selected_receipt_unchanged",plan.transport_artifact.accepted_targets[selected].receipt_sha256===pin("target_receipt").sha256);
 for(const p of api.original_public_types){ck("accepted_public_header:"+p.name,text("accepted_source").slice(p.start_utf16,p.header_end_utf16)===p.header&&eq(G.textPin(p.header),p.header_pin));}
 ck("original_existing_pairs_not_recompiled",native.existing_pairs_compilation===false);
 ck("original_existing_pairs_not_replayed",native.existing_pairs_replay===false);
 ck("complete624_preservation_check_retained",w.includes('all(modules[name] == item for name, item in old_modules.items())'));
 ck("full_final_result_verification_retained",text("adapter").includes("verify_result(")&&text("adapter").includes("validated_parent="));
 ck("18_obligations_present",api.obligations.length===18);
 for(let i=0;i<18;i++)ck("obligation_bound:"+i,api.obligations[i].id==="O"+String(i+1).padStart(2,"0")&&api.obligations[i].current_control_status==="AUTHOR_STATIC_BINDINGS_DEFINED_FULL_CANDIDATE_REVIEW_PENDING");
 ck("actual_successor_NULL",api.actual_Seam625===null&&dep.qualification.actual_Seam625===null);
 ck("performance_unmeasured",api.performance.unmeasured===true&&api.performance.CPU_cause_inference_only===true);
 ck("no_peer_execution_or_acquisition",api.original_or_opaque_body_reads===0&&api.native_or_proof_execution===0&&api.ref_actions===0);

 const ob=obj("obligations"),diagnostic=obj("diagnostic_receipt");
 ck("fixed_ROOT163",api.fixed_parent.commit==="b677a79c86f2734662d38c3f1e1cc0efcfa520c6"&&api.fixed_parent.tree==="bd841f483e6d6a764fad6451b19c4db77be0cd26");
 ck("executed_Seam01_not_PostSeven_template",api.executed_baseline.candidate==="51d43186f6a28a72ff9108927cab003b6c0a1dc4"&&api.executed_baseline.run===52249857789&&api.executed_baseline.job===161578354982&&api.executed_baseline.conclusion==="failure");
 const atext=text("adapter"),pstart=atext.indexOf("DF79_PARENT_PROFILES = "),brace=atext.indexOf("{",pstart),pend=atext.indexOf("\n}",brace)+2,profiles=JSON.parse(atext.slice(brace,pend)),profile=profiles[pin("original_parent_plan").sha256];
 ck("exact_LEFT_source_profile_selected",profile&&profile.profile==="EXACT_ADMITTED_LEFT_ON_CROP624"&&eq(profile,api.selected_parent_profile.complete_profile));
 ck("two_distinct_source_profiles",Object.keys(profiles).length===2&&api.selected_parent_profile.other_profile_not_selected==="EXACT_ADMITTED_FOUNDATION_ON_CROP624");
 for(const [field,expected]of Object.entries({source_plan_bytes:pin("original_parent_plan").bytes,intake_receipt_sha256:pin("input_receipt").sha256,intake_receipt_bytes:pin("input_receipt").bytes,modules_sha256:pin("input_map").sha256,modules_bytes:pin("input_map").bytes,pairs:624,accepted_target_count:1,reused_existing_pair_count:623,parent_intake_receipt_sha256:receipt.parent_intake_receipt_sha256,ancestry:receipt.ancestry}))ck("actual_LEFT_profile_field:"+field,eq(profile[field],expected),profile[field],expected);
 ck("exact_original_parent_controller_df79",obj("original_parent_plan").intake_sha256===pin("prior_df79").sha256&&constant(w,"PARENT_INTAKE")===pin("prior_df79").sha256);
 ck("source_peer_not_runtime_approval",obj("source_peer").status==="FULL_CLOSED_PASS_SOURCE_ONLY_RUNTIME_BINDINGS_PENDING"&&obj("source_peer").source_check_count===836);
 ck("all18_current_obligations",ob.obligations.length===18&&ob.obligations.map(x=>x.id).join(",")===api.obligations.map(x=>x.id).join(","));
 for(const x of ob.obligations)ck("concrete_current_obligation:"+x.id,!!x.current_binding&&Object.keys(x.current_binding).length>0);
 ck("obligation_LEFT_only",ob.obligations[0].current_binding.selected_parent==="LEFT624"&&ob.obligations[0].current_binding.Foundation_runtime_selected===false);
 ck("obligation_runtime_exact",eq(ob.obligations[12].current_binding.runtime,pin("runtime"))&&eq(ob.obligations[12].current_binding.full_API,pin("api"))&&ob.obligations[12].current_binding.paths===129);
 ck("obligation_no_resource_raise",ob.obligations[16].current_binding.no_resource_raise===true&&eq(ob.obligations[16].current_binding.limits,outer.limits));
 ck("diagnostic_preserves_actual_metadata_failure",diagnostic.status==="FAILED_METADATA_CONTINUATION"&&diagnostic.phase==="intake"&&diagnostic.error==="Metadata command failed: fixed-after622"&&diagnostic.context.context.workflow_source_commit===api.executed_baseline.candidate);
 ck("diagnostic_zero_proof_actions",diagnostic.compiler_invocations===0&&diagnostic.checker_invocations===0&&diagnostic.query_invocations===0);
 ck("diagnostic_resources_unchanged",eq(diagnostic.limits,outer.limits)&&diagnostic.effective_wall_seconds===outer.limits.intake_wall_seconds);
 ck("performance_not_predicted_success",ob.obligations[17].current_binding.performance_unmeasured===true&&ob.obligations[17].current_binding.CPU_cause_inference_only===true&&ob.obligations[17].current_binding.actual_Seam625===null);
 ck("no_Carry_or_Foundation_map_union",dep.qualification.Carry_profile_not_selected&&dep.qualification.Foundation_profile_not_selected&&dep.qualification.actual_map_union===null);

 return{schema:"p196.e8-seam-intake02.author-static-checks.v1",status:checks.every(c=>c.pass)?"PASS":"FAILED",pass:checks.filter(c=>c.pass).length,fail:checks.filter(c=>!c.pass).length,checks,meaning:"Exact ordinary-byte, interface, input and checkout verification only. No native/controller/proof execution.",actual_Seam625:null,runtime_performance_unmeasured:true};
}
