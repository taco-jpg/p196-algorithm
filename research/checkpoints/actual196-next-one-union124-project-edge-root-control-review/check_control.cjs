function checkProjectEdgeRepair(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const old=JSON.parse(I.old_project),now=JSON.parse(I.project),D=I.delta;
 ck("actual_repair_core",I.actual_core.sha==="61ca8711436764f3a547111ef92cff96b2f1cb18"&&I.actual_core.tree.sha==="f12f919c5de9e013f50aa8f5a7bb897f7a4cba22");
 ck("sole_retired_parent",eq(I.actual_core.parents.map(x=>x.sha),["6ffbfb0aa41895438fbdc6275e0c5e96289510c6"]));
 ck("old_project_pin",eq(H(I.old_project),D.project_before));
 ck("new_project_pin",eq(H(I.project),D.project_after));
 ck("old_controller_pin",eq(H(I.old_controller),D.controller_before));
 ck("new_controller_pin",eq(H(I.controller),D.controller_after));
 let p=I.old_project;
 ck("exact_three_project_frames",D.project_frames.length===3);
 for(const [i,f]of D.project_frames.entries()){ck("unique_project_frame_"+i,p.split(f.before).length===2);p=p.replace(f.before,f.after);}
 ck("whole_project_forward_repair",p===I.project);
 let inverse=I.project;for(const f of [...D.project_frames].reverse())inverse=inverse.replace(f.after,f.before);ck("whole_project_inverse_repair",inverse===I.old_project);
 const frame=D.controller_frame;
 ck("unique_controller_pin_frame",I.old_controller.split(frame.before).length===2&&I.controller.split(frame.after).length===2);
 ck("whole_controller_only_project_pin",I.old_controller.replace(frame.before,frame.after)===I.controller&&I.controller.replace(frame.after,frame.before)===I.old_controller);
 const block=(s,n)=>{const a=s.indexOf("def "+n+"("),b=s.indexOf("\ndef ",a+4);return s.slice(a,b<0?s.length:b);};
 ck("entire_preflight_guard_literal",block(I.controller,"preflight")===block(I.old_controller,"preflight"));
 ck("literal_filtered_edge_definition",block(I.controller,"preflight").includes('deps=[n for n in node["imports"] if n.startswith("P196.")]')&&block(I.controller,"preflight").includes('assert project["project_edges"][node["module"]]==deps'));
 const stage=s=>s.slice(s.indexOf("    def stage("),s.indexOf("    def execute("));
 ck("strict_stage_literal",stage(I.controller)===stage(I.old_controller)&&eq(H(stage(I.controller)),D.strict_stage));
 ck("all_other_project_fields_literal",eq({...now,project_edges:old.project_edges},old));
 ck("all124_complete_rows_literal",now.old_modules.length===124&&eq(now.old_modules,old.old_modules));
 ck("new_target_and_order_literal",eq(now.new_modules,old.new_modules)&&eq(now.project_order,old.project_order)&&now.project_order.length===125);
 const rows=[...now.old_modules,...now.new_modules],oldRows=[...old.old_modules,...old.new_modules],order=new Map(now.project_order.map((x,i)=>[x,i]));
 let edges=0;const badOld=[],changed=[];
 for(let i=0;i<rows.length;i++){const node=rows[i],wanted=node.imports.filter(x=>x.startsWith("P196."));
  ck("literal_node_imports:"+node.module,eq(node.imports,oldRows[i].imports));
  ck("exact_executed_adjacency:"+node.module,eq(now.project_edges[node.module],wanted));
  if(!eq(old.project_edges[node.module],wanted))badOld.push(node.module);
  if(!eq(old.project_edges[node.module],now.project_edges[node.module]))changed.push(node.module);
  for(const d of wanted){edges++;ck("ordered_internal_edge:"+node.module+"->"+d,order.has(d)&&order.get(d)<order.get(node.module));}
 }
 const expected=["P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Foundations.LychrelDigitSums"];
 ck("exact_measured_three_old_mismatches",eq(badOld,expected));
 ck("only_three_adjacencies_changed",eq(changed,expected));
 ck("all240_internal_edges",edges===240);
 ck("no_standard_adjacency",Object.values(now.project_edges).every(xs=>xs.every(x=>x.startsWith("P196."))));
 const normalized=JSON.parse(I.frozen_scope);for(const f of I.normalization.frames){ck("normalization_before:"+f.key,eq(normalized[f.key],f.before));normalized[f.key]=f.after;}
 ck("only_five_scope_fields_normalized",I.normalization.frames.length===5&&eq(normalized,JSON.parse(I.prepared_scope)));
 ck("prepared_scope_literal_failed_core_template",I.prepared_scope===I.old_prepared_scope);
 ck("frozen_fields_cleared",normalized.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&normalized.source_commit===null&&normalized.activation_base===null&&normalized.root_control_review===null&&normalized.independent_control_review===null);
 ck("prior_control_omission_preserved",I.supersession.status==="SUPERSEDED_FOR_FUTURE_ACTIVATION_BY_MEASURED_PROJECT_GRAPH_FAILURE"&&I.supersession.root_review==="517fd6961345bb74218b83e62e579aed5a77f2d4"&&I.supersession.independent_review==="46ab62ebdbfcc0d6e0b51582f4fa6aa036e56d21");
 const expectedFiles=["CHECKPOINT.md","CONTROL_REVIEW_CONTRACT.json","PROJECT_CLOSURE.json","READINESS.json","binding/ACTUAL_SOURCE_BINDING.json","prepare_next_history_gate.py","project-edge-retry/ACTUAL_PARENT_NORMALIZATION.json","project-edge-retry/CONTROL_SUPERSESSION.json","project-edge-retry/REPAIR_DELTA.json","scope.json"];
 ck("exact_ten_current_changed_paths",eq(I.core_delta.map(x=>x.path).sort(),expectedFiles.sort()));
 ck("no_mathematical_or_cache_edit",I.core_delta.every(x=>!x.path.startsWith("sources/")&&!x.path.startsWith("source-reviews/")&&!x.path.startsWith("origin-cache/")));
 return C;
}
function checkRepairBindings(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const B=I.binding,K=I.contract,O=I.old_binding,core=I.actual_core;
 ck("binding_current_core",B.source_commit===core.sha&&B.source_tree===core.tree.sha);
 ck("binding_current_subtree",B.source_subtree===I.core_path.leaf.sha);
 ck("actual_core_metadata",eq(B.source_actual_metadata,core));
 ck("actual_source_prefix",B.source_prefix===O.source_prefix);
 ck("current_data_core",B.data_core==="4e291a582281e62515b3cb32d39ab093c9a8bef8");
 ck("entire_data_binding_literal",eq(B.data_cache_binding,O.data_cache_binding));
 ck("actual481_cache_tree_literal",I.cache_path.leaf.sha===O.data_cache_binding.snapshot_cache_tree);
 ck("source_genuine_literal",eq(B.source_api_authority,O.source_api_authority));
 ck("Task32_descriptor_literal",eq(B.task32_descriptor,O.task32_descriptor));
 ck("fixed_counts_literal",eq(B.fixed_counts,O.fixed_counts));
 ck("strict_stage_literal_binding",eq(B.strict_stage,O.strict_stage));
 ck("normalized_scope_pin",eq(B.scope_pin,H(I.prepared_scope)));
 ck("binding_controller",eq(B.controller,I.roles.controller));
 ck("binding_workflow",eq(B.workflow,I.roles.workflow));
 ck("all72_roles",Object.keys(I.roles).length===72&&eq(B.roles,I.roles)&&eq(K.roles,I.roles));
 for(const r of I.actual_roles){const pin=I.roles[r.role];ck("actual_current_leaf:"+r.role,r.current.leaf.type==="blob"&&r.current.leaf.mode==="100644"&&r.current.leaf.sha===pin.git_blob&&r.current.leaf.size===pin.bytes);}
 ck("exact_two_changed_roles",eq(I.actual_roles.filter(r=>r.old.sha!==r.current.leaf.sha).map(r=>r.role),["controller","project_closure"]));
 const expectedPins={...O.input_pins,"PROJECT_CLOSURE.json":H(I.project)};
 ck("all69_current_input_pins",Object.keys(expectedPins).length===69&&eq(B.input_pins,expectedPins));
 ck("contract_current_core",K.reviewed_commit===core.sha&&K.actual_installer_core===core.sha&&K.source_identity_binding_pending===false);
 ck("contract_data_core",K.actual_data_core===B.data_core);
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256","required_report_schema","required_status","required_positive_fields","required_nonempty_fields","freeze_fields","controls_required","distinct_reviewer_strings_required","source_intake_baseline","current_source_genuine_finals","current_source_genuine_reports","restoration_runtime_baseline"]){ck("contract_literal:"+k,eq(K[k],I.old_contract[k]));}
 for(const [k,v]of Object.entries(I.old_contract.required_literals)){ck("contract_retained_literal:"+k,eq(K.required_literals[k],v));}
 ck("controls_distinct",eq(K.controls_required,["root","independent"])&&K.distinct_reviewer_strings_required===true);
 ck("current_author_excluded",K.author_disclosure.includes("v1_minimal_review"));
 ck("no_author_native_acceptance",B.current_native_acceptance===false);
 ck("author_snapshot_actual",I.actual_author.sha===I.author_snapshot);
 ck("author_snapshot_current_roles_literal",I.author_role_delta.length===0);
 ck("core_runtime_proofs_unchanged",I.core_delta.every(x=>!x.path.startsWith("sources/")&&!x.path.startsWith("source-reviews/")&&!x.path.startsWith("origin-cache/")));
 return C;
}
module.exports={checkProjectEdgeRepair,checkRepairBindings};
