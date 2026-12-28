function checkRootNative(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const F=I.files,s=F["prepare_next_history_gate.py"],B=I.baseline_controller,D=I.delta;
 const hashes={};for(const [f,t]of Object.entries(F))hashes[f]=H(t);
 ck("actual_core",I.actual_core.sha==="549d16c6e3aa80c066ee9dddf926cd9277bf301e"&&I.actual_core.tree.sha===I.binding.source_tree);
 ck("actual_author_seal",I.actual_author.sha==="6a2e2861f1d48a4c1d492fb1cbb599241223dae5"&&I.actual_author.tree.sha==="989ed89554527fe65ef3c19a171626dc5e73b42b");
 ck("actual_core_subtree",I.core_path.leaf.sha===I.binding.source_subtree);
 ck("actual_source_metadata",eq(I.actual_core,I.binding.source_actual_metadata));
 ck("baseline_controller",eq(H(B),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,D.baseline[k]]))));
 ck("current_controller",eq(hashes["prepare_next_history_gate.py"],D.current));
 ck("fifteen_program_frames",D.frames.length===15);
 let forward=B;for(const [i,f]of D.frames.entries()){ck("unique_forward_frame_"+i,forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}
 ck("complete_forward_controller",forward===s);
 let inverse=s;for(const [i,f]of [...D.frames].reverse().entries()){ck("unique_inverse_frame_"+i,inverse.split(f.after).length===2);inverse=inverse.replace(f.after,f.before);}
 ck("complete_inverse_controller",inverse===B);
 const stage=x=>x.slice(x.indexOf("    def stage("),x.indexOf("    def execute("));
 ck("strict_stage_literal",stage(s)===stage(B));
 ck("strict_stage_pin",eq(H(stage(s)),I.binding.strict_stage));
 const bp=JSON.parse(D.frames.find(f=>f.label==="constant INPUT_PINS").before.slice("INPUT_PINS=".length));
 const cp=JSON.parse(D.frames.find(f=>f.label==="constant INPUT_PINS").after.slice("INPUT_PINS=".length));
 ck("sixtynine_current_inputs",Object.keys(cp).length===69&&eq(cp,I.binding.input_pins));
 for(const [name,pin]of Object.entries(cp))ck("complete_input_pin:"+name,eq(hashes[name],pin));
 ck("seventytwo_current_roles",Object.keys(I.contract.roles).length===72&&I.role_leaves.length===72);
 for(const leaf of I.role_leaves){
   const name=leaf.pin.path.slice(I.prefix.length+1),actual=leaf.actual.leaf;
   ck("role_complete_text:"+leaf.role,eq(hashes[name],Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,leaf.pin[k]]))));
   ck("role_actual_leaf:"+leaf.role,actual.type==="blob"&&actual.mode==="100644"&&actual.sha===leaf.pin.git_blob&&actual.size===leaf.pin.bytes);
   ck("role_binding_current:"+leaf.role,eq(leaf.pin,I.binding.roles[leaf.role])&&leaf.pin.path===I.prefix+"/"+name);
 }
 const changed=new Set(["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]);
 for(const [name,pin]of Object.entries(bp))if(!changed.has(name))ck("inherited_input_literal:"+name,eq(hashes[name],pin));
 const scope=JSON.parse(I.scope_text),T=scope.targets;
 ck("one_current_target",T.length===1&&T[0].module==="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction");
 ck("exact_scope_counts",scope.new_module_count===1&&scope.new_endpoint_count===4&&scope.new_native_stages===3&&scope.old_module_count===124&&scope.provider_union_count===124&&scope.portable_provider_ready_count===124);
 ck("scope_not_activated",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 ck("scope_no_pending_providers",eq(scope.pending124_dependencies,[])&&scope.received_task32_restoration_binding_pending===false);
 ck("canonical_target_descriptor",H(JSON.stringify(norm(T))).sha256===I.contract.target_descriptor_sha256);
 ck("source_core_and_contract",I.contract.reviewed_commit===I.actual_core.sha&&I.contract.source_identity_binding_pending===false&&I.contract.new_module_count===1&&I.contract.new_endpoint_count===4&&I.contract.old_module_count===124&&I.contract.new_native_stages===3);
 ck("five_freeze_fields",eq(I.contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ck("strict_scope_old_operations_zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0));

 const U=JSON.parse(F["PROVIDER_UNION124.json"]),U0=JSON.parse(F["PROVIDER_UNION123.json"]),P=JSON.parse(F["PROJECT_CLOSURE.json"]),plan=JSON.parse(F["EXTRA_RECEIVED_TASK32_PLAN.json"]),case32=JSON.parse(F["received-task32-groups/run-52250630316/CASE.json"]);
 ck("provider_counts",U.provider_count===124&&U.providers.length===124&&U.source_object_files===248&&U0.providers.length===123&&U0.source_object_files===246);
 ck("all_123_prior_rows_literal",eq(U.providers.slice(0,123),U0.providers));
 ck("unique_124_provider_order",new Set(U.order).size===124&&eq(U.order,U.providers.map(x=>x.module))&&eq(U.order.slice(0,123),U0.order));
 const projection=r=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,r[k]]));
 ck("full_project_counts",P.old_modules.length===124&&P.new_modules.length===1&&P.project_order.length===125&&P.old_module_count===124&&P.new_endpoint_count===4&&P.new_native_stages===3);
 const pm=new Map(P.old_modules.map(x=>[x.module,x]));
 for(const r of U.providers)ck("complete_seven_field_projection:"+r.module,eq(pm.get(r.module),projection(r)));
 ck("new_project_target",eq(P.new_modules,[{module:T[0].module,imports:T[0].imports,endpoints:T[0].endpoints}]));
 const rows=[...P.old_modules,...P.new_modules],rowMap=new Map(rows.map(x=>[x.module,x])),orderMap=new Map(P.project_order.map((x,i)=>[x,i])),standard=new Set(P.standard_modules);
 ck("project_unique_complete_membership",rowMap.size===125&&orderMap.size===125&&P.project_order.every(x=>rowMap.has(x)));
 ck("project_edge_membership",Object.keys(P.project_edges).length===125&&Object.keys(P.project_edges).every(x=>rowMap.has(x)));
 let edgeCount=0;for(const r of rows){ck("exact_direct_edges:"+r.module,eq(P.project_edges[r.module],r.imports));for(const dep of r.imports){if(!standard.has(dep))edgeCount++;ck("ordered_project_edge:"+r.module+"->"+dep,standard.has(dep)||(orderMap.has(dep)&&orderMap.get(dep)<orderMap.get(r.module)));}}
 ck("all_240_edges",edgeCount===240);
 ck("no_unselected_imports",eq(P.unselected_dependencies,[])&&P.native_reexecution_of_old===0);
 ck("Task32_case_same_original",eq(case32,I.custody.case));
 ck("Task32_original123_context",case32.original_old_module_count===123&&Object.keys(case32.expected_old_objects).length===123&&case32.selected_member_count===10);
 ck("Task32_descriptor_same_custody",eq(scope.received_task32_descriptor,I.custody.descriptor_origin));
 ck("Task32_plan_counts",plan.provider_count_before===123&&plan.provider_count_after===124&&plan.source_object_files_before===246&&plan.source_object_files_added===2&&plan.source_object_files_after===248&&plan.extra_provider_count===1);
 ck("Task32_plan_exact_pins",eq(plan.base_union_pin,hashes["PROVIDER_UNION123.json"])&&eq(plan.complete_union_pin,hashes["PROVIDER_UNION124.json"])&&eq(plan.validator_pin,hashes["validate_received_originals.py"]));
 ck("Task32_one_group",plan.groups.length===1&&plan.groups[0].selected_member_count===10&&plan.groups[0].case_id==="run-52250630316");
 ck("Task32_plan_no_native",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>plan[k]===0));
 const last=U.providers[123],desc=I.custody.descriptor;
 ck("Task32_import_only",last.module==="P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming"&&last.accepted_proof_replay_allowed===false&&last.restoration==="received_task32"&&last.accepted_key===null);
 ck("Task32_object_identity",last.object.bytes===1272328&&last.object.sha256==="22682eb6196f3795741e08105ecae81860281810eeb8bc5dd23dd83e5dc034bb"&&last.object.git_blob==="2a0833e0aa3b2502356efbc4e7fd216f15bbe18a");
 ck("Task32_three_original_pass_receipts",last.acceptance.record.stage_receipts.length===3&&last.acceptance.record.stage_receipts.every(x=>x.status==="PASS")&&case32.original_accepted_records.length===1&&eq(last.acceptance.record,case32.original_accepted_records[0]));
 const mask=x=>x.replace(/^(PLAN_PIN|BASE_UNION_PIN|COMPLETE_UNION_PIN|CASE_PINS|CASE_PURPOSES) = .*$/gm,(_,n)=>n+" = PIN");
 let adapted=mask(F["restore_received_task16.py"]).replace(/123/g,"__AFTER__").replace(/122/g,"__BEFORE__").replace(/246/g,"__FILES_AFTER__").replace(/244/g,"__FILES_BEFORE__").replace(/__AFTER__/g,"124").replace(/__BEFORE__/g,"123").replace(/__FILES_AFTER__/g,"248").replace(/__FILES_BEFORE__/g,"246").replace(/Task16/g,"Task32").replace(/task16/g,"task32").replace(/TASK16/g,"TASK32").replace(/52229843513/g,"52250630316").replace(/OneSixHighThirdIncomingBound/g,"OneSixFourteenEightIncoming").replace(/p196-next2-received-task32/g,"p196-next1-received-task32");
 ck("whole_Task32_restorer_adaptation",adapted===mask(F["restore_received_task32.py"]));
 const rx=(key)=>JSON.parse(F["restore_received_task32.py"].split("\n").find(x=>x.startsWith(key+" = ")).slice((key+" = ").length));
 for(const [key,name]of [["PLAN_PIN","EXTRA_RECEIVED_TASK32_PLAN.json"],["BASE_UNION_PIN","PROVIDER_UNION123.json"],["COMPLETE_UNION_PIN","PROVIDER_UNION124.json"]])ck("restorer_actual_constant:"+key,eq(rx(key),hashes[name]));
 ck("restorer_case_constant",eq(rx("CASE_PINS"),{"run-52250630316":hashes["received-task32-groups/run-52250630316/CASE.json"]}));
 ck("intermediate_restoration246",s.includes('restoration123={"status":"VERIFIED","provider_count":123,"source_object_files":246,')&&!s.includes('restoration123={"status":"VERIFIED","provider_count":123,"source_object_files":248,'));
 ck("final_restoration248",s.includes('assert len(old)==124 and len(old)*2==248')&&s.includes('assert len(old)==123 and len(old)*2==246'));

 const M=JSON.parse(F["GIT_ORIGIN_CACHE_MANIFEST.json"]),M0=JSON.parse(I.baseline_cache_manifest),CB=JSON.parse(F["ORIGIN_CACHE_BINDING.json"]);
 const oldEntries=new Map(M0.entries.map(e=>[e.original_commit+":"+e.original_path,e]));
 ck("481_unique_cache_addresses",M.entries.length===481&&new Set(M.entries.map(e=>e.original_commit+":"+e.original_path)).size===481);
 const extra=M.entries.filter(e=>!oldEntries.has(e.original_commit+":"+e.original_path));
 ck("fourteen_cache_appends",extra.length===14&&M0.entries.length===467);
 for(const e of M.entries){const old=oldEntries.get(e.original_commit+":"+e.original_path);if(old)ck("inherited_cache_entry:"+e.original_commit+":"+e.original_path,eq({...e,cache_path:old.cache_path},old));ck("coupled_cache_path:"+e.original_commit+":"+e.original_path,e.cache_path===I.prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path);}
 ck("actual_data_core",I.actual_data.sha===CB.snapshot_commit&&I.actual_data.tree.sha===CB.snapshot_tree&&I.actual_data.sha==="4e291a582281e62515b3cb32d39ab093c9a8bef8");
 ck("actual_cache_subtree",I.data_cache_path.leaf.sha===CB.snapshot_cache_tree&&I.data_cache_path.leaf.sha===I.current_cache_directory.sha);
 ck("data_manifest_complete_pin",eq(hashes["GIT_ORIGIN_CACHE_MANIFEST.json"],Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,CB.manifest_origin[k]]))));
 const oldDirs=I.baseline_cache_directory.tree,newDirs=I.current_cache_directory.tree,nm=new Map(newDirs.map(e=>[e.path,e]));
 ck("cache_97_to101_origins",oldDirs.length===97&&newDirs.length===101);
 for(const old of oldDirs)ck("inherited_cache_Merkle_subtree:"+old.path,eq(old,nm.get(old.path)));
 ck("fourteen_actual_added_leaves",I.append_actual_leaves.length===14);
 for(const {entry:e,actual:a}of I.append_actual_leaves){const l=a.leaf;ck("actual_appended_cache_leaf:"+e.original_commit+":"+e.original_path,l.type==="blob"&&l.mode==="100644"&&l.size===e.expected.bytes&&l.sha===e.expected.git_blob_sha1);}
 ck("cache_adapter_only_prefix_and_counts",F["git_origin_cache.py"]===I.baseline_cache_adapter.replace("actual196-next-two-one-six-return-cut-union123-native-preparation","actual196-next-one-one-six-return-cut-union124-native-preparation").replace("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 467, 97, 45","ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 481, 101, 46"));
 ck("no_new_original_fetches",CB.original_endpoint_requests===0&&CB.opaque_payloads_read_during_preparation===0&&CB.original_log_body_reads===0&&CB.historical_git_fetches===0);
 const src=I.target.source,audit=I.target.audit,R=JSON.parse(I.target.review),FT=JSON.parse(F["FULL_TYPE_INVENTORY.json"]).modules[0],t=T[0];
 ck("exact_repaired_source",eq(H(src),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&t.source_origin_commit==="945e5025f6cafffe41df2937b1894415dec7ef9a");
 ck("exact_original_audit",eq(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob})&&t.audit_origin_commit==="e655c30867c3139a776cac8c593e91aa14cd0bb2");
 ck("exact_current_genuine",eq(H(I.target.review),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,t.original_source_review[k]])))&&t.original_source_review.commit==="6ba9ea65160b73493a65ce4f5419c78a00c67684");
 ck("genuine_status_and_origins",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.source_origin_commit===t.source_origin_commit&&R.audit_origin_commit===t.audit_origin_commit);
 ck("four_endpoints",t.endpoints.length===4&&eq(R.endpoints,t.endpoints)&&eq(FT.endpoints,t.endpoints)&&t.explicit_imported_types===4);
 for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete_current_target_API:"+field,eq(FT[field],R[field]));
 for(const field of ["argument_order","explicit_argument_counts"])ck("scope_API:"+field,eq(t[field],R[field]));
 ck("current_direct_imports",eq(src.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),t.imports));
 const ds=[...src.matchAll(/^theorem (\w+)/gm)].map(m=>{const at=m.index+m[0].length;return{ep:t.module+"."+m[1],raw:src.slice(at,src.indexOf(":= by",at))};});
 const as=[...audit.matchAll(/^example/gm)].map(m=>{const at=m.index+m[0].length;return audit.slice(at,audit.indexOf(":= by",at));});
 ck("four_source_and_imported_declarations",ds.length===4&&as.length===4);
 for(let i=0;i<ds.length;i++){const d=ds[i];ck("actual_raw_current_type:"+d.ep,FT.raw_public_types[d.ep]===d.raw&&FT.raw_expanded_types[d.ep]===as[i]&&d.raw===as[i]);}

 const W=F["research-serotine95-next-history.yml.txt"],WD=I.workflow_delta;
 ck("whole_workflow_before_after",WD.before===I.baseline_workflow&&WD.after===W);
 ck("current_workflow_pin",eq(H(W),WD.current));
 ck("workflow_current_packet_only",!W.includes("actual196-next-two-one-six-return-cut-union123-native-preparation")&&W.includes(I.prefix+"/prepare_next_history_gate.py"));
 for(const action of ["preflight","prepare","execute","collect"])ck("workflow_exact_current_action:"+action,W.split(I.prefix+"/prepare_next_history_gate.py "+action).length===2);
 ck("workflow_three_python_stage_commands",W.includes('ulimit -v 8388608')&&W.includes('ulimit -t 1200')&&W.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200')&&W.includes('LEAN_NUM_THREADS: "1"'));
 ck("workflow_branch_and_permissions",W.includes("branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]")&&W.includes("contents: read")&&W.includes("actions: read")&&!W.includes("contents: write"));
 ck("workflow_single_job",W.includes("  standalone:")&&!W.includes("workflow_dispatch:")&&!W.includes("schedule:"));
 ck("prepared_source_ready",/^RECOVERY_INPUTS_READY\s*=\s*True\s*$/m.test(s));
 ck("Task32_absent_from_new_module_list",D.frames.find(f=>f.label==="constant EXPECTED_MODULES").after==='EXPECTED_MODULES=[\n "P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"\n]');
 ck("controller_three_stages",s.includes('assert len(self.receipts)==3 and len(self.accepted)==1')&&s.includes('"strict_compilations":1,"official_same_object_replays":1,"native_processes":3'));
 ck("stage_real_compile_replay_audit",stage(s).includes("compile")&&stage(s).includes("replay")&&stage(s).includes("audit"));
 ck("all_controls_are_current_core",I.contract.actual_installer_core===I.actual_core.sha&&I.binding.source_commit===I.actual_core.sha);
 ck("controls_distinct_and_author_excluded",eq(I.contract.controls_required,["root","independent"])&&I.contract.distinct_reviewer_strings_required===true&&I.contract.author_disclosure.includes("v1_minimal_review"));
 ck("retained_Task32_custody_already_closed",I.custody.native_original_requests===1&&I.custody.native_parser_invocations===1&&I.custody.original_archive_requests===1&&I.custody.opaque_body_requests===0);
 return C;
}
module.exports={checkRootNative};
