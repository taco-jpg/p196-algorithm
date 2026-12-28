function VerifyPostSevenIntake02(I,H,G){
 const checks=[];const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));function ck(id,ok,actual=null,expected=null){checks.push({id,pass:!!ok,actual,expected});}
 const text=r=>I[r].text,obj=r=>JSON.parse(text(r)),pin=r=>I[r].pin;
 for(const [r,x]of Object.entries(I))ck("ordinary_identity:"+r,eq(G.textPin(x.text),x.pin),G.textPin(x.text),x.pin);
 const api=obj("api"),rt=obj("runtime"),parent=obj("parent_runtime"),dep=obj("dependencies"),inv=obj("inverse"),baseOuter=obj("baseline_outer"),outer=obj("current_outer"),plan=obj("current_result_plan"),oldPlan=obj("baseline_result_plan");
 const parse=eval("("+text("parser")+")"),generate=eval("("+text("generator")+")");
 const rebuilt=generate({wrapper:text("baseline_wrapper"),workflow:text("baseline_workflow"),outer:text("baseline_outer"),result_plan:text("baseline_result_plan"),transport:text("input_transport"),transport_pin:pin("input_transport"),parts:text("baseline_parts"),old_adapter:pin("prior_df79"),adapter:pin("adapter")},G);
 for(const r of ["wrapper","workflow","outer","result_plan","output_transport","parts"]){ck("complete_derivation:"+r,rebuilt.texts[r]===text("current_"+r));ck("inverse_complete:"+r,eq(rebuilt.inverse[r],inv.exact_inverse[r]));}
 function literal(s){let out="",quote=null,esc=false;for(let i=0;i<s.length;){let c=s[i];if(quote){out+=c;if(esc)esc=false;else if(c==="\\")esc=true;else if(c===quote)quote=null;i++;continue;}if(c==='"'){quote=c;out+=c;i++;continue;}let m=s.slice(i).match(/^(True|False|None)\b/);if(m){out+=({True:"true",False:"false",None:"null"})[m[1]];i+=m[1].length;}else{out+=c;i++;}}return JSON.parse(out);}
 function constant(src,n){const m=src.match(new RegExp("^"+n+" = (.+)$","m"));if(!m)throw Error("constant "+n);return literal(m[1]);}
 const w=text("current_wrapper"),cp=constant(w,"CONTROL_PREFIX"),oldSHA=pin("prior_df79").sha256,newSHA=pin("adapter").sha256;
 ck("fixed_branch",outer.branch==="research/e8-postseven-after-foundation624-intake02");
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
 ck("131_exact_runtime_paths",paths.length===131&&eq([...paths].sort(),rt.paths.map(p=>p.path).sort()));
 ck("no_duplicate_sparse_paths",new Set(paths).size===paths.length);
 ck("ordinary_runtime_counts",rt.paths.filter(p=>p.kind.includes("ordinary")).length===23&&rt.paths.filter(p=>p.kind==="new_ordinary_control").length===16);
 ck("opaque_metadata_only",rt.paths.filter(p=>p.kind.includes("opaque")).length===108&&rt.opaque_body_reads===0);
 ck("generated_archives_not_checkout",rt.generated_local_only_paths.every(p=>!paths.includes(p)));
 ck("workflow_outer_digest",wf.includes("PREFIX_PLAN_SHA256: '"+pin("current_outer").sha256+"'"));
 ck("workflow_df79_same_guard",wf.includes("('intake_after_scalar_moving622_df79_history.py',plan['helpers']['prior_result_intake'])"));
 ck("workflow_regular_size_sha_ast_guards",["helper==helper.resolve() and helper.is_file() and not helper.is_symlink()","helper.stat().st_size==binding['bytes']","hashlib.sha256(helper.read_bytes()).hexdigest()==binding['sha256']","ast.parse(helper.read_text(encoding='utf-8'),filename=str(helper))"].every(s=>wf.includes(s)));
 ck("workflow_attempt_one",wf.includes("os.environ['GITHUB_RUN_ATTEMPT']=='1'"));
 ck("workflow_permissions_read",wf.includes("permissions:\n  contents: read\n  actions: read\n"));
 ck("workflow_no_stale_namespace",!wf.includes("postseven-after-foundation624-intake01")&&!wf.includes("e8_postseven_after_foundation624_intake01_v1"));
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
 for(const c of api.changed_control_comparison){let same=0;for(const d of c.definitions){ck("derivative_header:"+c.role+":"+d.name,d.before.header===d.after.header);if(d.before.definition===d.after.definition)same++;else ck("only_common_namespace:"+c.role+":"+d.name,c.role==="wrapper"&&d.name==="common"&&d.after.definition.split("e8-postseven-after-foundation624-intake02").join("e8-postseven-after-foundation624-intake01")===d.before.definition);}
 ck("whole_functions:"+c.role,same===(c.role==="wrapper"?30:c.role==="parts"?5:17));}
 const inputMap=obj("input_map"),receipt=obj("input_receipt"),required=obj("required102"),native=obj("native_master"),sourcePlan=obj("source_plan"),target=obj("target_receipt"),failed=obj("failed_target"),accepted=obj("postseven_admission"),foundation=obj("foundation_admission");
 ck("exact624_parent_count",Object.keys(inputMap).length===624&&receipt.pairs===624&&dep.input.pairs===624);
 ck("parent_module_map_pin",outer.accepted_parent.modules_sha256===pin("input_map").sha256&&receipt.modules_sha256===pin("input_map").sha256);
 ck("parent_receipt_pin",outer.accepted_parent.intake_receipt_sha256===pin("input_receipt").sha256);
 ck("parent_source_plan_pin",outer.accepted_parent.source_plan_sha256===pin("original_parent_plan").sha256&&receipt.source_plan_sha256===pin("original_parent_plan").sha256);
 ck("root_foundation_admission",foundation.status==="ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_FOUNDATION"&&foundation.actual.map.sha256===pin("input_map").sha256);
 ck("native_source_parent",eq(sourcePlan.native_input,outer.accepted_parent));
 ck("native_master_parent",eq(native.native_input_contract,outer.accepted_parent));
 ck("all_required_records_preserved",eq(required.records,dep.required102.records)&&eq(required.topological_order,dep.required102.order));
 ck("required_count102",Object.keys(required.records).length===102&&required.topological_order.length===102&&new Set(required.topological_order).size===102);
 const order=new Map(required.topological_order.map((n,i)=>[n,i]));for(const name of required.topological_order){const r=required.records[name];ck("complete_required_record:"+name,eq(r,inputMap[name]));for(const depName of r.imports||[]){if(depName.startsWith("P196."))ck("required_topological_edge:"+name+":"+depName,order.has(depName)&&order.get(depName)<order.get(name));}}
 ck("source_scope_unchanged",eq(sourcePlan.target_order,dep.original_target_order)&&sourcePlan.target_order.length===2);
 ck("original_failed_master",native.status==="failed"&&outer.expected_result.parent_master_status==="failed");
 const selected=plan.transport_artifact.accepted_target_order[0],excluded=outer.expected_result.excluded_target_order[0];
 ck("one_target_two_endpoints",plan.transport_artifact.accepted_target_order.length===1&&outer.expected_result.accepted_target_count===1&&outer.expected_result.accepted_endpoint_count===2);
 ck("accepted_target_exact",selected==="P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions"&&target.module===selected&&native.targets[selected].status==="passed"&&target.status==="passed");
 ck("failed_Late_excluded",excluded==="P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"&&failed.status==="failed"&&native.targets[excluded].status==="failed"&&!plan.transport_artifact.accepted_targets[excluded]);
 ck("neither_new_target_in_parent",!Object.hasOwn(inputMap,selected)&&!Object.hasOwn(inputMap,excluded));
 ck("root_PostSeven_accepted",accepted.status==="LEAN_VERIFIED_ORIGINAL_PASSED_PREFIX_ACCEPTED"&&accepted.accepted_module_count===1&&accepted.accepted_endpoint_count===2);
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
 ck("actual_successor_NULL",api.actual_PostSeven625===null&&dep.qualification.actual_PostSeven625===null);
 ck("performance_unmeasured",api.performance.unmeasured===true&&api.performance.CPU_cause_inference_only===true);
 ck("no_peer_execution_or_acquisition",api.original_or_opaque_body_reads===0&&api.native_or_proof_execution===0&&api.ref_actions===0);
 return{schema:"p196.e8-postseven-intake02.author-static-checks.v1",status:checks.every(c=>c.pass)?"PASS":"FAILED",pass:checks.filter(c=>c.pass).length,fail:checks.filter(c=>!c.pass).length,checks,meaning:"Exact ordinary-byte, interface, input and checkout verification only. No native/controller/proof execution.",actual_PostSeven625:null,runtime_performance_unmeasured:true};
}
