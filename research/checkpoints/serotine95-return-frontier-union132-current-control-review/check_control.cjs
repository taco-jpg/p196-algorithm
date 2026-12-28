"use strict";
function checkControl(T,E,V,H){
 const checks=[],put=(name,pass,detail)=>{const r={name,pass:pass===true};if(detail!==undefined)r.detail=detail;checks.push(r);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=k=>JSON.parse(T[k]);
 const C=J("contract"),D=J("programDelta"),F=J("functionBindings"),M=J("coreManifest"),B=J("binding"),S=J("scope"),O=J("baselineControl"),P=J("project_closure"),U=J("complete_provider_union"),A=J("origin_cache_binding");
 for(const r of E){const p=H(T[r.id]);put("whole_input_pin:"+r.id,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob);}
 put("actual_core_parent",V.core.sha==="b6f003fd882dafd709f38e792815b65e7bc9beeb"&&V.core.parents.length===1&&V.core.parents[0].sha==="9c4e39a152cf073417f08a90afca929fec4e43ab");
 put("actual_binding_parent",V.binding.sha==="c20a3f0b054eef2dd9168bdfdb38f1ece4747f19"&&V.binding.parents.length===1&&V.binding.parents[0].sha===V.core.sha);
 put("contract_exact_core",C.reviewed_commit===V.core.sha&&C.actual_installer_core===V.core.sha&&!C.source_identity_binding_pending);
 put("bound_exact_core",B.source_commit===V.core.sha&&B.source_tree===V.core.tree.sha&&B.role_count===85&&B.input_count===82);
 put("all85_roles_exact",Object.keys(C.roles).length===85&&eq(C.roles,B.roles)&&eq(C.roles,M.roles));
 put("current_report_schema",C.required_report_schema==="p196-next-eight-return-frontier-control-review-v1"&&C.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 for(const [role,pin]of Object.entries(C.roles)){
  put("role_complete_body:"+role,eq(H(T[role]),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));
  const p=V.rolePaths[role];put("actual_role_path:"+role,p&&p.leaf.type==="blob"&&p.leaf.mode==="100644"&&p.leaf.sha===pin.git_blob&&p.leaf.size===pin.bytes&&p.chain[0].tree===V.core.tree.sha&&p.chain.map(x=>x.path).join("/")===pin.path);
 }
 put("core_only19_prefix_changes",V.coreDiff.length===19&&V.coreDiff.every(x=>x.path.startsWith(D.current_prefix+"/")&&x.after?.type==="blob"));
 put("binding_only6_prefix_changes",V.bindingDiff.length===6&&V.bindingDiff.every(x=>x.path.startsWith(D.current_prefix+"/")&&x.after?.type==="blob"));
 put("no_active_workflow_delta",V.coreDiff.every(x=>!x.path.startsWith(".github/"))&&V.bindingDiff.every(x=>!x.path.startsWith(".github/")));
 put("runtime_author_distinct",C.excluded_runtime_author_agent==="/root/verification_access");
 let current=T.baselineController;
 for(const [i,f]of D.controller.frames.entries()){put("forward_frame_count:"+i,current.split(f.before).length-1===f.count);current=current.split(f.before).join(f.after);}
 put("controller46_forward_exact",D.controller.frames.length===46&&current===T.controller);
 for(let i=D.controller.frames.length-1;i>=0;i--){const f=D.controller.frames[i];put("inverse_frame_count:"+i,current.split(f.after).length-1===f.count);current=current.split(f.after).join(f.before);}
 put("controller46_inverse_exact",current===T.baselineController);
 const helperFiles={"git_origin_cache.py":["baselineCacheAdapter","origin_cache_adapter"],"source_review_contract.py":["baselineSourceContract","source_review_contract"],"research-serotine95-next-history.yml.txt":["baselineWorkflow","workflow"]};
 put("exact_helper_frame_count",D.helper_frames.length===10);
 for(const[file,[before,after]]of Object.entries(helperFiles)){
  let text=T[before],frames=D.helper_frames.filter(f=>f.file===file);
  for(const f of frames){put("helper_forward_count:"+f.id,text.split(f.before).length-1===f.count);text=text.split(f.before).join(f.after);}
  put("helper_forward_exact:"+file,text===T[after]);
  for(const f of [...frames].reverse()){put("helper_inverse_count:"+f.id,text.split(f.after).length-1===f.count);text=text.split(f.after).join(f.before);}
  put("helper_inverse_exact:"+file,text===T[before]);
 }
 function block(src,name,indent){
  const pad=" ".repeat(indent),startRe=new RegExp("^"+pad+"(?:def|class) "+name+"(?=\\(|:)","m"),m=startRe.exec(src);if(!m)throw Error("missing block "+name);
  const scan=new RegExp("^(?: {0,"+indent+"}(?:def|class) )","gm");scan.lastIndex=m.index+m[0].length;const next=scan.exec(src);let end=next?next.index:src.length;if(indent===4&&next&&/^(def|class) /.test(next[0])&&src[end-1]==="\n")end--;return src.slice(m.index,end);
 }
 let literals=0,methods=0;
 for(const r of F.controller_blocks){const b=block(T.baselineController,r.name,0),a=block(T.controller,r.name,0);put("baseline_block_pin:"+r.name,eq(H(b),r.before));put("current_block_pin:"+r.name,eq(H(a),r.after));put("block_literal_flag:"+r.name,(b===a)===r.literal);if(b===a)literals++;}
 for(const r of F.native_methods){const b=block(T.baselineController,r.name,4),a=block(T.controller,r.name,4);put("baseline_method_pin:"+r.name,eq(H(b),r.before));put("current_method_pin:"+r.name,eq(H(a),r.after));put("method_literal_flag:"+r.name,(b===a)===r.literal);if(b===a)methods++;}
 put("literal_block_totals",literals===23&&F.controller_blocks.length===28);
 put("literal_method_totals",methods===5&&F.native_methods.length===7);
 const stage=block(T.controller,"stage",4);put("strict_stage5290_literal",H(stage).bytes===5290&&H(stage).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 const list=name=>{const m=new RegExp("^"+name+"=(\\[[\\s\\S]*?\\n\\])","m").exec(T.controller);if(!m)throw Error(name);return JSON.parse(m[1]);};
 put("module_order_literal",eq(list("EXPECTED_MODULES"),S.targets.map(t=>t.module)));
 put("endpoint_order_literal",eq(list("EXPECTED_ENDPOINTS"),S.targets.flatMap(t=>t.endpoints)));
 function canonical(v){if(Array.isArray(v))return v.map(canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;}
 const targetHash=H(JSON.stringify(canonical(S.targets))).sha256;
 put("current_descriptor_hash",targetHash===C.target_descriptor_sha256&&T.controller.includes('TARGET_DESCRIPTOR_SHA="'+targetHash+'"'));
 put("fixed_counts_scope",S.targets.length===8&&S.new_module_count===8&&S.new_endpoint_count===21&&S.new_native_stages===24&&S.old_module_count===132&&S.provider_union_count===132);
 put("scope_unarmed",S.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S[k]===null));
 put("preserved_zero_rebuild_contract",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>S[k]===0));
 put("current_data_bound",S.actual_data_snapshot===V.core.parents[0].sha&&S.actual_data_binding===V.core.parents[0].sha&&S.restoration_source_core===V.core.parents[0].sha&&S.origin_cache_snapshot_binding_pending===false);
 const dataScope=J("dataScope"),scopeDelta=[...new Set([...Object.keys(dataScope),...Object.keys(S)])].filter(k=>!eq(dataScope[k],S[k])).sort();
 put("only_four_data_binding_fields_changed",eq(scopeDelta,["actual_data_binding","actual_data_snapshot","origin_cache_snapshot_binding_pending","restoration_source_core"]));
 put("data_target_API_unchanged",eq(S.targets,dataScope.targets));
 const data=J("dataReview");put("current_data_preparation_355_pass",data.reviewed_data_commit===V.core.parents[0].sha&&data.checks_passed===355&&data.checks_failed===0&&data.current_executable_control_approval===false);
 put("provider_pool132",U.providers.length===132&&U.provider_count===132&&U.ready_provider_count===132&&U.source_object_files===264);
 put("literal_prior129",eq(U.providers.slice(0,129),J("base129_provider_union").providers));
 put("project140",P.project_order.length===140&&P.old_module_count===132&&P.new_module_count===8&&P.new_endpoint_count===21&&P.new_native_stages===24&&P.native_reexecution_of_old===0);
 put("project274_edges",Object.values(P.project_edges).reduce((n,e)=>n+e.length,0)===274);
 put("schema_allowlist_current",J("source_review_schema_allowlist").schema==="p196-next-eight-source-review-schema-allowlist-v1");
 put("cache_binding_current",A.status==="ACTUAL_DATA_SNAPSHOT_BOUND");
 const unchanged=[];for(const[k,p]of Object.entries(C.roles)){if(O[k]&&O[k].git_blob===p.git_blob){unchanged.push(k);put("inherited_role_pin:"+k,O[k].sha256===p.sha256&&O[k].bytes===p.bytes);}}
 put("71_literal_role_pins",unchanged.length===71);
 const funcs=["compile","replay","audit"];put("three_stage_kinds_preserved",funcs.every(k=>stage.includes('kind=="'+k+'"')));
 put("limits_preserved",block(T.controller,"native_limits",0)===block(T.baselineController,"native_limits",0)&&block(T.controller,"child_limits",0)===block(T.baselineController,"child_limits",0));
 put("workflow_branch",T.workflow.includes("branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]"));
 put("workflow_read_only_permissions",T.workflow.includes("permissions:\n  contents: read\n  actions: read\n"));
 put("workflow_limits",T.workflow.includes("timeout-minutes: 40")&&T.workflow.includes("ulimit -v 8388608")&&T.workflow.includes("ulimit -t 1200")&&T.workflow.includes("timeout --signal=TERM --kill-after=10s 1200"));
 put("workflow_no_cancel",T.workflow.includes("cancel-in-progress: false"));
 put("new_upper_restorer_pycompile",T.workflow.includes(D.current_prefix+"/restore_received_upper_fourth_three.py"));
 put("source_genuine_inputs_preserved",S.targets.every(t=>t.original_source_review&&t.source_or_audit_edited===false&&t.native_status==="SOURCE_REVIEWED_UNCOMPILED"));
 put("current_control_required",T.controller.includes('review["reviewed_commit"]==scope["source_commit"]')&&T.controller.includes('scope["status"]=="FROZEN"'));
 put("new_restorer_importonly",T.controller.includes('uf_result["original_artifact_requests"]==uf_result["accepted_proof_processes"]==uf_result["native_processes"]==uf_result["ref_mutations"]==0'));
 return{schema:"p196-root95-current-eight-control-checks-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,current_candidate_executions:0,old_suites_replayed:0};
}
module.exports={checkControl};
