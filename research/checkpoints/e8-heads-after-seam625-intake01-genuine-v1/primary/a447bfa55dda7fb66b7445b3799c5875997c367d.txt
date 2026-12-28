(function verifyHeadsSeamIntake(B,G,H){
 const checks=[];const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),j=r=>JSON.parse(B[r]),pin=t=>G.textPin(t);
 function ck(id,ok,detail){checks.push({id,status:ok?"PASS":"FAIL",...(ok?{}:{detail})});}
 function same(id,a,b){ck(id,eq(a,b),{actual:a,expected:b});}
 const C=j("HI_config"),A=j("HI_API"),X=j("HI_checkout"),K=j("HI_contract"),E=j("HI_expectedRequired103"),IV=j("HI_current_inverse");
 const M=j("HI_Heads_master"),S=j("HI_Heads_plan"),T=j("HX_heads_target"),P=j("HX_actual_map"),Q=j("HX_required"),HR=j("HX_heads_root"),SR=j("HI_Seam_root"),R=j("HI_Seam_receipt");
 const O=j("HI_current_outer"),RP=j("HI_current_result_plan"),W=B.HI_current_wrapper,Y=B.HI_current_workflow,N=C.accepted_heads.module,NS=N.replaceAll(".","/");
 const parser=eval(B.HI_python_parser);
 const textBySha={};for(const [r,t]of Object.entries(B))textBySha[pin(t).git_blob]=t;
 ck("parent.fixed-root181",C.fixed_parent.commit==="239e398699dae151000312a86137ad2187ff72de"&&C.fixed_parent.tree==="a896dac282bb9f3feb75553cf52e5c8810487ad6");
 ck("scope.original-only",C.qualification.proof_rebuilds===0&&C.qualification.proof_replays===0&&C.qualification.new_proof_credit===0&&C.qualification.originals_and_both_logs==="CONSUMED_FOREVER");
 ck("scope.no-success-invention",C.qualification.actual626===null&&C.qualification.compatible_required103===null&&K.actual626===null&&K.actual_required103===null&&K.first_ref===null&&K.runtime===null);
 same("baseline.actual-success",C.baseline.status,"SUCCESS");same("baseline.actual-run",C.baseline.run,52274167039);same("baseline.actual-job",C.baseline.job,161658245036);
 same("baseline.original-candidate",C.baseline.candidate,"90c4d6d16ebd69cf9b3421355db4126ec4662ffe");
 const GI={baseline_wrapper:B.HI_baseline_wrapper,baseline_workflow:B.HI_baseline_workflow,baseline_parts:B.HI_baseline_parts,baseline_delta_parts:B.HI_baseline_delta_parts,baseline_outer:B.HI_baseline_outer,baseline_result_plan:B.HI_Seam_plan,delta_parts_manifest:B.HI_Seam_parts,original_parts_manifest:B.HI_Heads_archive_parts,config:B.HI_config,directory:B.HI_current_directory};
 const fresh=eval(B.HI_generator)(GI,G),curKeys=["wrapper","workflow","parts","delta_parts","outer","result_plan","directory"];
 for(const key of curKeys)same("generator.complete."+key,fresh[key],B["HI_current_"+key]);
 same("generator.complete-inverse",fresh.inverse,IV);
 for(const [file,f]of Object.entries(IV.files)){
  let s=GI["baseline_"+file],current=B["HI_current_"+file];
  same("inverse."+file+".baseline-pin",pin(s),f.baseline);same("inverse."+file+".current-pin",pin(current),f.current);
  for(let i=0;i<f.groups.length;i++){const g=f.groups[i];ck("inverse."+file+"."+i+".bounds",Number.isInteger(g.start_utf16)&&g.start_utf16>=0&&g.before_end_utf16===g.start_utf16+g.before.length&&g.after_end_utf16===g.start_utf16+g.after.length);same("inverse."+file+"."+i+".before-file",pin(s),(g.before_file||f.baseline));same("inverse."+file+"."+i+".selected-before",s.slice(g.start_utf16,g.before_end_utf16),g.before);s=s.slice(0,g.start_utf16)+g.after+s.slice(g.before_end_utf16);same("inverse."+file+"."+i+".after-file",pin(s),(g.after_file||f.current));}
  same("inverse."+file+".forward",s,current);
  for(let i=f.groups.length-1;i>=0;i--){const g=f.groups[i];same("inverse."+file+"."+i+".selected-after",s.slice(g.start_utf16,g.after_end_utf16),g.after);s=s.slice(0,g.start_utf16)+g.before+s.slice(g.after_end_utf16);}
  same("inverse."+file+".reverse",s,GI["baseline_"+file]);
 }
 let top=0,nested=0,whole=0,headers=0;const changed=[];
 for(const m of A.complete_runtime_python){
  const t=textBySha[m.pin.git_blob];ck("api."+m.role+".body-present",typeof t==="string");if(typeof t!=="string")continue;
  same("api."+m.role+".file-pin",pin(t),m.pin);const parsed=parser(t,G);
  same("api."+m.role+".complete-declarations",parsed.top_level,m.declarations);same("api."+m.role+".complete-nested",parsed.nested,m.nested_declarations);same("api."+m.role+".header",parsed.module_header,m.module_header);same("api."+m.role+".header-pin",pin(m.module_header),m.module_header_pin);
  const base=A.baseline_changed_control_python.find(x=>x.role===m.role)||m,bt=textBySha[base.pin.git_blob],bp=parser(bt,G);
  same("api."+m.role+".baseline-file",pin(bt),base.pin);same("api."+m.role+".declaration-order",parsed.top_level.map(x=>x.name),bp.top_level.map(x=>x.name));
  for(const d of m.declarations){const old=bp.top_level.find(x=>x.name===d.name),prefix="api."+m.role+"."+d.name;top++;same(prefix+".exact-header",d.header,old.header);headers++;same(prefix+".header-slice",t.slice(d.header_start_utf16,d.header_end_utf16),d.header);same(prefix+".body-slice",t.slice(d.definition_start_utf16,d.definition_end_utf16),d.definition);same(prefix+".header-pin",pin(d.header),d.header_pin);same(prefix+".body-pin",pin(d.definition),d.definition_pin);if(d.definition===old.definition)whole++;else changed.push(m.role+"."+d.name);}
  for(const d of m.nested_declarations){nested++;const old=bp.nested.find(x=>x.name===d.name&&x.parent===d.parent);ck("nested."+m.role+"."+d.parent+"."+d.name+".old",!!old);if(old)same("nested."+m.role+"."+d.parent+"."+d.name+".full-body",d.definition,old.definition);same("nested."+m.role+"."+d.parent+"."+d.name+".header",t.slice(d.header_start_utf16,d.header_end_utf16),d.header);same("nested."+m.role+"."+d.parent+"."+d.name+".pin",pin(d.definition),d.definition_pin);}
 }
 same("api.counts",{top_level:top,nested,headers_unchanged:headers,whole_definitions_unchanged:whole,changed_functions:changed},A.function_counts);
 same("api.counts.fixed",{top,nested,whole,headers},{top:218,nested:16,whole:207,headers:218});
 const modules=Object.keys(P);same("parent.full-count",modules.length,625);same("parent.master-count",Object.keys(M.verified_import_bindings).length,625);
 same("parent.full-membership",Object.keys(M.verified_import_bindings).sort(),modules.slice().sort());
 for(const name of modules)same("parent.complete-record."+name,M.verified_import_bindings[name],P[name]);
 same("parent.native-input",S.native_input,M.native_input_contract);
 for(const [k,v]of Object.entries(C.approved_input.parent))same("parent.original-native."+k,S.native_input[k],v);
 same("parent.receipt-full-ancestry",R.ancestry,C.approved_input.ancestry);same("parent.receipt-pairs",R.pairs,625);
 same("parent.seam-root-map",SR.actual.map,C.approved_input.map);same("parent.seam-root-receipt",SR.actual.receipt,C.approved_input.receipt);same("parent.seam-root-plan",SR.actual.plan,C.approved_input.plan);
 same("root.native-input-map",HR.accepted_input_map,C.approved_input.map);same("root.native-required102",HR.required102,C.approved_input.required102);
 for(const [name,rec]of Object.entries(Q.records))same("required.complete-record."+name,rec,P[name]);
 same("required.count",Object.keys(Q.records).length,102);same("required.topological-members",Q.topological_order.slice().sort(),Object.keys(Q.records).sort());
 const seen=new Set();for(const name of Q.topological_order){ck("required.topological."+name,Q.records[name].imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(name);}
 ck("target.not-yet-parent",!Object.hasOwn(P,N));same("target.only",[N],S.target_order);same("target.master-order",Object.keys(M.targets),[N]);same("target.completed",M.completed_targets,[N]);same("target.master-passed",M.status,"passed");same("target.gate-passed",M.proof_gate_status,"passed");same("target.receipt-passed",T.status,"passed");
 same("target.full-original-receipt",M.targets[N],T);same("target.source-binding",M.new_source_bindings[N],S.modules[N]);
 same("target.source-pin",pin(B.HX_supplier_Heads),C.accepted_heads.source);same("target.source-sha",T.source_sha256,C.accepted_heads.source.sha256);same("target.object-sha",T.object_sha256,C.accepted_heads.object.sha256);
 same("target.exact-endpoints",S.modules[N].endpoints,C.accepted_heads.endpoints);same("target.receipt-endpoints",T.endpoints,C.accepted_heads.endpoints);same("target.exact-types",A.original_public_types,HR.exact_public_types);
 for(const d of HR.exact_public_types){same("public-type."+d.name+".text",B.HX_supplier_Heads.slice(d.start_utf16,d.type_end_utf16),d.type);same("public-type."+d.name+".pin",pin(d.type),d.type_pin);same("public-declaration."+d.name+".pin",pin(B.HX_supplier_Heads.slice(d.start_utf16,d.end_utf16)),d.definition_pin);}
 same("accepted.no-recompile",HR.accepted_inputs_recompiled,false);same("accepted.no-replay",HR.accepted_inputs_replayed,false);same("accepted.module-count",HR.accepted_modules,1);same("accepted.endpoint-count",HR.accepted_endpoints,3);same("accepted.actual-successor-null",HR.runtime_successor_map,null);
 const targetRecord={source:"sources/"+NS+".lean",object:"lib/"+NS+".olean",source_sha256:S.modules[N].sha256,object_sha256:T.object_sha256,imports:S.modules[N].imports,endpoints:S.modules[N].endpoints,provenance:{kind:"INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH",source_commit:M.source_commit,master_sha256:pin(B.HI_Heads_master).sha256,target_receipt_sha256:pin(B.HX_heads_target).sha256,original_input_map_sha256:pin(B.HX_actual_map).sha256,classification:S.modules[N].classification,definition_only:false,new_mathematical_credit_in_original_batch:S.modules[N].new_mathematical_credit,original_source_binding:S.modules[N],native_run_id:M.native_run_id,source_tree:M.source_tree,native_context_sha256:M.native_context_sha256,native_source_binding:{base_commit:j("HI_Heads_source_manifest").base_commit,packet_manifest_sha256:pin(B.HI_Heads_source_manifest).sha256,bundle_sha256:j("HI_Heads_source_manifest").bundle.sha256,delta_sha256:j("HI_Heads_source_manifest").delta.sha256},publication_commit:null,native_source_commit_is_not_publication_identity:true}};
 same("target.expected-complete-record",targetRecord,A.expected_complete_added_record);same("target.expected-required-record",targetRecord,E.accepted_original_Heads_record_to_require);
 same("target.expected-native-base",targetRecord.provenance.native_source_binding.base_commit,"d788998ed6ac44d7ec5c3549ab48990e47ec417d");
 ck("target.source-plan-base-distinct",S.base_commit!==M.source_commit&&S.base_commit!==targetRecord.provenance.native_source_binding.base_commit);
 same("logic.existing102",E.current_accepted_102_records,Q.records);same("logic.future103-order",E.topological_order_if_verified,[...Q.topological_order,N]);same("logic.future103-count",E.required_count_if_append_is_verified,103);
 ck("logic.actual-null",E.actual_successor_map===null&&E.actual_successor_receipt===null&&E.actual_required103===null&&E.new_native_compilation_required===false);
 ck("logic.pending-not-providers",K.informational_pending_consumers.every(x=>x.prerequisite===false)&&K.informational_pending_consumers.map(x=>x.source).includes("578ab6c0d421bf03aaa73035e55688724929c562")&&K.informational_pending_consumers.map(x=>x.source).includes("15819daa7015fa0ede6045fa9ccc0c623974460b"));
 same("control.validator-pin",pin(B.HI_validator),C.controls.validator);same("control.transport-pin",pin(B.HI_transport),C.controls.transport);
 same("control.native-required-result",S.required_result_intake.sha256,C.controls.validator.sha256);same("control.native-required-result-bytes",S.required_result_intake.bytes,100759);
 const val=parser(B.HI_validator,G),vd=Object.fromEntries(val.top_level.map(x=>[x.name,x.definition]));
 ck("validator.original-parent-equality",vd.bind_recursive.includes('master["verified_import_bindings"] == parent_modules')&&vd.bind_recursive.includes('read_json(evidence / "accepted_input_modules.json") == parent_modules'));
 ck("validator.original-receipt-verifier",vd.bind_recursive.includes("verifier.verify_target(evidence, index, name, entry, actual, previous, manifest, util)"));
 ck("validator.full-copy-membership",vd.bind_recursive.includes("modules = dict(parent_modules)")&&vd.bind_recursive.includes('assert len(modules) == len(parent_modules) + len(accepted_order) == artifact["accepted_pair_count"]'));
 ck("validator.original-parent-source",vd.parent_recovered.includes('plan["intake_sha256"]')||vd.parent_recovered.includes('old_plan["intake_sha256"]'));
 ck("validator.reuse-not-widened",vd._parent_reuse_profile.includes('old_plan["intake_sha256"] == PRIOR_DF79_SHA')&&vd._parent_reuse_profile.includes('old_plan["intake_sha256"] != HISTORICAL_AFTER622_SHA')&&vd._parent_reuse_profile.includes("return None"));
 ck("validator.current-not-in-optimized",C.controls.validator.sha256!==C.controls.historical_df79.sha256&&C.controls.validator.sha256!==C.controls.historical_c458.sha256&&C.qualification.current_Seam625_not_in_optimized_profile_table===true&&C.qualification.performance_unmeasured===true);
 for(const k of ["original_intake","helpers","accepted_parent","source","approvals","expected_result"])same("outer.generated."+k,O[k],fresh.control_values[k]||({accepted_parent:C.approved_input.parent,source:C.source,expected_result:C.expected_result})[k]);
 same("outer.result-controller",O.result_intake.controller_sha256,C.controls.validator.sha256);same("outer.result-controller-bytes",O.result_intake.controller_bytes,100759);same("outer.original-controller",O.original_intake.controller_sha256,C.controls.validator.sha256);
 same("outer.helper-input",O.helpers.delta_content.sha256,C.controls.transport.sha256);same("outer.helper-output",O.helpers.result_content.sha256,C.controls.transport.sha256);
 same("outer.limits-preserved",O.limits,j("HI_baseline_outer").limits);same("plan.runtime-preserved",RP.runtime,j("HI_Seam_plan").runtime);same("plan.limits-preserved",RP.limits,j("HI_Seam_plan").limits);same("plan.storage-preserved",RP.storage,j("HI_Seam_plan").storage);
 same("plan.current-intake",RP.intake_sha256,C.controls.validator.sha256);same("plan.parent625",RP.transport_artifact.baseline_pair_count,625);same("plan.successor626",RP.transport_artifact.accepted_pair_count,626);same("plan.one-target",RP.transport_artifact.accepted_target_order,[N]);same("plan.master-passed",RP.transport_artifact.master_status,"passed");
 same("plan.original-native-context",RP.transport_artifact.native_context_sha256,pin(B.HI_Heads_context).sha256);
 same("plan.original-input-map",RP.transport_artifact.baseline_modules_sha256,pin(B.HX_actual_map).sha256);same("plan.original-input-receipt",RP.transport_artifact.baseline_intake_receipt_sha256,pin(B.HI_Seam_receipt).sha256);same("plan.original-input-plan",RP.transport_artifact.baseline_source_plan_sha256,pin(B.HI_Seam_plan).sha256);
 same("plan.source-packet-manifest",RP.transport_artifact.native_source_packet.manifest_sha256,pin(B.HI_Heads_source_manifest).sha256);same("plan.source-packet-bytes",RP.transport_artifact.native_source_packet.manifest_bytes,pin(B.HI_Heads_source_manifest).bytes);
 const defs=Object.fromEntries(parser(W,G).top_level.map(x=>[x.name,x.definition])),baseDefs=Object.fromEntries(parser(B.HI_baseline_wrapper,G).top_level.map(x=>[x.name,x.definition]));
 for(const n of ["resource_limits","command","first_attempt","result_archive","main","check_source","prior_phase"])same("wrapper.unchanged."+n,defs[n],baseDefs[n]);
 ck("wrapper.complete-added-record",defs.actual_intake.includes('need(core == EXPECTED_ADDED_RECORD, "Complete original Heads source/object/provenance record changed")'));
 ck("wrapper.preserve-all-old-records",defs.actual_intake.includes("need(all(modules[name] == item for name, item in old_modules.items())"));
 ck("wrapper.strict-original-context",defs.common.includes('heads_approval["runtime_successor_map"] is None')&&defs.common.includes('heads_approval["accepted_input_map"] == seam_approval["actual"]["map"]'));
 ck("wrapper.expected-ancestry",defs.actual_intake.includes('ancestry["serial_native_edges"] == 4')&&defs.actual_intake.includes('ancestry["maximum_effective_ancestry_depth"] == 20')&&defs.original_recovered.includes('["serial_native_edges"] == 3')&&defs.original_recovered.includes('["maximum_effective_ancestry_depth"] == 19'));
 ck("wrapper.no-failed-target-carried",!defs.actual_intake.includes('target-1.json')&&RP.transport_artifact.accepted_target_order.length===1&&C.expected_result.excluded_target_order.length===0);
 const wfLimits=s=>s.split("\n").filter(l=>/timeout-minutes:|timeout --signal=TERM/.test(l)).map(l=>l.trim().replace(/python3.*$/,"python3 <fixed-command>"));
 same("workflow.timeouts-preserved",wfLimits(Y),wfLimits(B.HI_baseline_workflow));
 same("workflow.permissions-preserved",Y.match(/permissions:\n(?:[ \t].*\n)+/)?.[0],B.HI_baseline_workflow.match(/permissions:\n(?:[ \t].*\n)+/)?.[0]);
 ck("workflow.original-first-attempt",Y.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&Y.includes("assert os.environ['GITHUB_EVENT_NAME']=='push'"));
 ck("workflow.no-proof-action",Y.includes("proof_actions=0,runtime_downloads=0,original_heads_native_retried=False")&&!Y.includes("/actions/artifacts/")&&!Y.includes("workflow_dispatch:"));
 ck("workflow.outer-digest",Y.includes(pin(B.HI_current_outer).sha256));ck("workflow.literal-wrapper-hash-byte",O.runner.sha256===pin(W).sha256&&O.runner.bytes===pin(W).bytes&&Y.includes("source.stat().st_size==runner['bytes']")&&Y.includes("hashlib.sha256(source.read_bytes()).hexdigest()==runner['sha256']"));
 const sparse=Y.split("sparse-checkout: |")[1].split("sparse-checkout-cone-mode:")[0].split("\n").map(l=>l.trim().replace(/^\//,"")).filter(Boolean);
 same("runtime.selector-list",sparse,X.paths.map(r=>r.path));same("runtime.selector-count",X.paths.length,139);same("runtime.selector-unique",new Set(sparse).size,139);
 same("runtime.ordinary-count",X.paths.filter(r=>r.kind.includes("ORDINARY")).length,22);same("runtime.opaque-count",X.paths.filter(r=>r.kind==="INHERITED_OPAQUE_METADATA_ONLY").length,117);
 for(const row of X.paths){ck("runtime.path-safe."+row.path,!row.path.startsWith("/")&&!row.path.split("/").some(p=>["","..","."].includes(p))&&row.type==="blob"&&row.mode==="100644");if(row.kind.includes("ORDINARY")){const t=textBySha[row.git_blob];ck("runtime.full-body."+row.path,typeof t==="string");if(typeof t==="string")same("runtime.full-pin."+row.path,pin(t),{git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes});}else ck("runtime.opaque-not-read."+row.path,textBySha[row.git_blob]===undefined&&row.body_read===false);}
 for(const p of X.generated_paths_not_sparse_checkout)ck("runtime.generated-not-selected."+p,!sparse.includes(typeof p==="string"?p:p.path));
 const physical=j("HI_parentPhysical");same("physical.parent",physical.parent,C.fixed_parent);same("physical.inherited-count",physical.rows.length,124);
 for(const [sha,node]of Object.entries(physical.complete_nodes)){ck("physical.node."+sha,node.sha===sha&&!node.truncated&&G.treeHash(node.tree)===sha);}
 for(const {row,entry,route}of physical.rows){same("physical.leaf."+row.path,{sha:entry.sha,size:entry.size,mode:entry.mode,type:entry.type},{sha:row.git_blob,size:row.bytes,mode:"100644",type:"blob"});let expected=C.fixed_parent.tree;for(const r of route){ck("physical.route."+row.path+"."+r.name,r.tree===expected&&eq(physical.complete_nodes[r.tree].tree.find(e=>e.path===r.name),r.entry));expected=r.entry.sha;}}
 const OP=j("HI_Heads_archive_parts"),DP=j("HI_Seam_parts"),PUB=j("HI_Heads_publication"),D=j("HI_current_directory");
 function parts(p,list,bytes,id,prefix){same(prefix+".count",list.length,p);same(prefix+".artifact",id,p===27?18077907827:18042703440);let off=0;for(let i=0;i<list.length;i++){const r=list[i];ck(prefix+".offset."+i,r.offset===off&&r.bytes>0&&r.bytes<=4194304);off+=r.bytes;const row=X.paths.find(x=>x.path===r.path);ck(prefix+".selector."+i,!!row&&row.git_blob===r.git_blob_sha&&row.sha256===r.sha256&&row.bytes===r.bytes);}same(prefix+".total",off,bytes);}
 parts(27,OP.parts,111402323,OP.artifact_id,"heads-parts");parts(76,DP.parts,316655631,DP.artifact_id,"seam-parts");
 ck("heads-original.zero-actions",PUB.proof_calls===0&&PUB.intake_calls===0&&PUB.ref_writes===0);
 same("heads-original.producer",PUB.original_head,"34172ac614d36a39701df0bc246277a5ae1a8886");same("heads-original.run",Number(PUB.original_run),52359174997);
 same("heads-directory.whole-observation",D.historical_first_collector_directory_observation,PUB.archive_directories.find(x=>x.artifact_id===18077907827));
 same("heads-directory.selected-member",Object.fromEntries(Object.keys(C.original_directory_shape.member).map(k=>[k,D.selected_member[k]])),C.original_directory_shape.member);same("heads-directory.selected-publication",D.selected_member.published_path,C.original_file.path);same("heads-directory.selected-hash",D.selected_member.sha256,C.original_file.sha256);same("heads-directory.selected-git",D.selected_member.git_blob,C.original_file.git_blob);
 const members=D.historical_first_collector_directory_observation.members;ck("heads-directory.unique-members",new Set(members.map(x=>x.name)).size===members.length);same("heads-directory.member-count",members.length,1924);same("heads-directory.expanded",members.reduce((n,x)=>n+(x.directory?0:x.bytes),0),298056470);
 ck("heads-directory.limits",members.every(x=>x.directory||x.bytes<=64*1024*1024)&&members.length<=10000&&298056470<=512*1024*1024);
 same("heads-directory.outer-pin",D.archive_manifest,pin(B.HI_Heads_archive_parts));same("heads-directory.publication-pin",D.publication_receipt,pin(B.HI_Heads_publication));
 const failed=checks.filter(x=>x.status==="FAIL");
 return {schema:"p196.e8.heads-after-seam625-intake01-static-checks.v1",status:failed.length?"FAIL":"PASS",passed:checks.length-failed.length,failed:failed.length,checks,scope:"Pure JavaScript checks of exact ordinary source, source/API/inverse identities, original metadata compatibility and complete parent metadata. No Python, Lean, checker, original endpoint or runtime execution."};
})