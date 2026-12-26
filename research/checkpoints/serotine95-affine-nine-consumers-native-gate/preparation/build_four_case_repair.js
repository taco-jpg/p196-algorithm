function buildFourCaseRepair(I,U,G){
 const C=I.config,B=I.baseline_files,O={},checks=[],clone=x=>JSON.parse(JSON.stringify(x)),J=x=>JSON.stringify(x,null,2)+"\n";
 const P=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const Q=(id,pass)=>{checks.push({id,pass:!!pass});if(!pass)throw Error(id);};
 const S=x=>Array.isArray(x)?x.map(S):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,S(x[k])])):x;
 const canonical=x=>JSON.stringify(S(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const oldScope=JSON.parse(B["scope.json"]),scope=clone(oldScope),oldContract=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"]),contract=clone(oldContract),peer=JSON.parse(I.new_source_peer),bp=JSON.parse(I.baseline_control_peer);
 const source=P(I.new_source),audit=P(I.new_audit),rp=P(I.new_source_peer),oldDescriptor=U.sha256(U.utf8encode(canonical(oldScope.targets)));
 Q("baseline_descriptor",oldDescriptor===oldContract.target_descriptor_sha256);
 Q("baseline_genuine_control",bp.schema==="p196-r95-affine-nine-consumers-control-review-v1"&&bp.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&bp.reviewed_commit===C.baseline_core&&bp.target_descriptor_sha256===oldDescriptor);
 Q("current_source_peer",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===C.source_pair&&peer.checks_failed===0&&peer.blockers.length===0&&peer.native_acceptance===false);
 for(const [role,p]of[["source",source],["audit",audit]]){Q(role+"_paired_origin",peer[role].commit===C.source_pair);for(const f of["bytes","sha256","git_blob"])Q(role+"_"+f,p[f]===peer[role][f]);}
 Q("audit_byte_exact",I.old_audit===I.new_audit);
 const d=peer.repair_delta;
 Q("source_whole_forward",I.old_source.split(d.before).length===2&&I.old_source.replace(d.before,d.after)===I.new_source);
 Q("source_whole_inverse",I.new_source.split(d.after).length===2&&I.new_source.replace(d.after,d.before)===I.old_source);
 const declarations=new Function(I.declaration_extractor+"\nreturn declarations;")(),od=declarations(I.old_source),nd=declarations(I.new_source);
 Q("all_headers_unchanged",od.length===nd.length&&od.every((x,i)=>x.name===nd[i].name&&x.raw_type===nd[i].raw_type));
 Q("sole_private_body_changed",od.filter((x,i)=>x.text!==nd[i].text).map(x=>x.name).join(",")==="growing_five_after_affine_six");
 const t=scope.targets[0],reviewPin={commit:C.source_peer_commit,path:C.source_peer_path,...rp,local_file:t.original_source_review.local_file};
 for(const role of["source","audit"]){const p=role==="source"?source:audit;t[role+"_origin_commit"]=C.source_pair;t[role+"_origin_path"]=peer[role].path;for(const f of["bytes","sha256","git_blob"])t[role+"_"+f]=p[f];}
 t.original_source_review=reviewPin;
 for(const k of["source_commit","activation_base","root_control_review","independent_control_review"])scope[k]=null;
 scope.status="UNFROZEN";
 Q("other_three_targets_exact",JSON.stringify(scope.targets.slice(1))===JSON.stringify(oldScope.targets.slice(1)));
 Q("order_endpoints_exact",JSON.stringify(scope.targets.map(x=>[x.module,x.endpoints]))===JSON.stringify(oldScope.targets.map(x=>[x.module,x.endpoints])));
 Q("fixed_counts",scope.new_module_count===4&&scope.new_endpoint_count===8&&scope.new_native_stages===12&&scope.old_module_count===5);
 Q("reserved_branch_unchanged",scope.activation_branch===C.activation_branch);
 Q("no_old_work",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0);
 const descriptor=U.sha256(U.utf8encode(canonical(scope.targets))),before='TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"',after='TARGET_DESCRIPTOR_SHA="'+descriptor+'"',oldCode=B["prepare_affine_nine_consumers_gate.py"];
 Q("descriptor_unique",oldCode.split(before).length===2);
 const code=oldCode.replace(before,after),cp=P(code);
 Q("controller_inverse",code.replace(after,before)===oldCode);
 const regions=new Function(I.region_helper+"\nreturn pythonRegions;")(),a=regions(oldCode),b=regions(code);
 Q("35_regions",a.length===35&&b.length===35);
 for(let i=0;i<a.length;i++)Q("region_"+a[i].name,a[i].name===b[i].name&&a[i].body===b[i].body);
 const fb={schema:"p196-affine-four-case-repair-function-bindings-v1",baseline_commit:C.baseline_core,total_regions:35,non_nested_callables:32,unchanged_non_nested_callables:32,exact_nested_closures:2,changed_non_nested_callables:[],regions:a.map((x,i)=>({name:x.name,kind:x.kind,before:P(x.body),after:P(b[i].body),byte_identical:true}))};
 const directory=Object.fromEntries(I.base_directory.map(x=>[x.name,x]));
 for(const [role,p]of Object.entries(oldContract.roles)){const f=directory[p.path.slice(C.prefix.length+1)];Q("base_role_"+role,f&&f.sha===p.git_blob&&f.size===p.bytes);}
 for(const n of["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","research-serotine95-affine-nine-consumers.yml.txt"]){const p=P(B[n]);Q("base_file_"+n,directory[n].sha===p.git_blob&&directory[n].size===p.bytes);}
 const roles=clone(oldContract.roles);roles.controller={path:C.prefix+"/prepare_affine_nine_consumers_gate.py",...cp};
 contract.reviewed_commit=null;contract.source_snapshot=null;contract.roles=roles;contract.target_descriptor_sha256=descriptor;
 Q("other_seven_roles_exact",Object.keys(roles).filter(k=>JSON.stringify(roles[k])!==JSON.stringify(oldContract.roles[k])).join(",")==="controller");
 const fqn=t.endpoints[0],pub=nd.filter(x=>!x.private)[0];
 Q("peer_full_type_exact",peer.full_public_types[fqn]===pub.raw_type.trim()&&peer.full_expanded_types[fqn]===pub.raw_type.trim());
 const api=JSON.parse(B["SOURCE_API_BINDINGS.json"]);api.schema="p196-affine-four-case-repair-source-api-bindings-v1";
 api.targets[0].source={commit:C.source_pair,path:peer.source.path,...source};api.targets[0].audit={commit:C.source_pair,path:peer.audit.path,...audit};api.targets[0].genuine_source_review=reviewPin;api.targets[0].native_status="PRIVATE_CASE_PROOF_REPAIRED_NATIVE_PENDING";
 const ready=JSON.parse(B["READINESS.json"]);ready.schema="p196-affine-four-case-repair-readiness-v1";ready.source_snapshot=null;ready.root_control_review=null;ready.independent_control_review=null;
 const bpPin={commit:"1de4db09511119a9d305b1b9ab888c5acd1b8213",path:"research/checkpoints/serotine134-four-remaining-independent-control-review/COMBINED_REVIEW.json",...P(I.baseline_control_peer)};

 const lineage={schema:"p196-affine-four-case-repair-native-lineage-v1",earlier_history:JSON.parse(B["NATIVE_ATTEMPT_LINEAGE.json"]),latest_original:{...peer.actual_original_failure,run_id:51946220340,job_id:160607703403,attempt:1,evidence_commit:C.inactive_native_head,conclusion:"FAILURE",original_terminal_status:"CLOSED1_BY_ROOT",accepted_module_count:0,failed_module:t.module,failed_source_commit:oldScope.targets[0].source_origin_commit,unattempted_modules:scope.targets.slice(1).map(x=>x.module),recovery_axioms_are_not_acceptance:true},successor:{target_order:scope.targets.map(x=>x.module),counts:C.counts,other_three_sources_and_audits_exact:true,original_import_restoration:"UNCHANGED_IMPORT_ONLY",accepted_module_reexecution:0,original_endpoint_requests:0,native_actions:0,reserved_branch:C.activation_branch,ref_operations:0}};
 Q("actual_failure_partition",lineage.latest_original.accepted_modules===0&&lineage.latest_original.run===51946220340);
 const delta={schema:"p196-affine-four-case-repair-control-delta-v1",baseline_core:C.baseline_core,baseline_complete:C.baseline_final,inactive_original_evidence:C.inactive_native_head,controller:{path:C.prefix+"/prepare_affine_nine_consumers_gate.py",before:P(oldCode),after:cp,substitutions:[{before,after,occurrences:1}],whole_forward_exact:true,whole_inverse_exact:true},workflow:{path:C.prefix+"/research-serotine95-affine-nine-consumers.yml.txt",before:P(B["research-serotine95-affine-nine-consumers.yml.txt"]),after:P(B["research-serotine95-affine-nine-consumers.yml.txt"]),substitutions:[],byte_identical:true},change_scope:"One TARGET_DESCRIPTOR_SHA literal. All35 runtime regions,32 callables,two closures,parsers,original restorers,resource caps,target order,endpoints and workflow remain exact.",source_change:{module:t.module,origin_before:oldScope.targets[0].source_origin_commit,origin_after:C.source_pair,genuine_current_peer:reviewPin}};
 O["sources/NineFourteenTenTwoIncomingProfile.lean.txt"]=I.new_source;
 O[reviewPin.local_file]=I.new_source_peer;
 O["prepare_affine_nine_consumers_gate.py"]=code;
 O["scope.json"]=J(scope);O["CONTROL_REVIEW_CONTRACT.json"]=J(contract);
 O["SOURCE_API_BINDINGS.json"]=J(api);O["READINESS.json"]=J(ready);
 O["CONTROL_DELTA.json"]=J(delta);O["FUNCTION_BINDINGS.json"]=J(fb);
 O["NATIVE_ATTEMPT_LINEAGE.json"]=J(lineage);
 O["CASE_REPAIR_SOURCE_DELTA.json"]=J({schema:"p196-source-proof-repair-binding-v1",paired_origin:C.source_pair,genuine_source_peer:reviewPin,source_before:P(I.old_source),source_after:source,audit_unchanged:audit,complete_replacement:d,public_headers_unchanged:true,source_author:"R134",genuine_source_reviewer:"Root95",preparer:"Incoming; exact copies only",native_acceptance:false});
 O["BASELINE_BINDINGS.json"]=J({schema:"p196-affine-four-case-repair-baseline-v1",base_commit:C.base,base_tree:C.base_tree,inactive_native_head:C.inactive_native_head,branch_status:"TEMPORARY_RESERVATION_RETAINED_BY_ROOT_WORKFLOW_INACTIVE",reviewed_engine:C.baseline_core,complete_baseline:C.baseline_final,genuine_control_baseline:bpPin,baseline_roles:oldContract.roles,current_roles:roles,whole35regions_unchanged:true,original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",original_member_bytes_retrieved:0,original_receipts_reexecuted:0,new_native_actions:0});
 O["case-repair-baseline/COMBINED_CONTROL_REVIEW.json"]=I.baseline_control_peer;
 O["CHECKPOINT.md"]="# Four-module private-case repair successor\n\nStatus: inactive; current control reviews pending.\n\nThe first target alone selects paired3990 and Root95's genuine99aee source/API review. Actual original51946220340 failed its first compile and accepted no module; the other three were unattempted. Prior accepted obstructions and NineTwo remain excluded.\n\nOne controller descriptor literal changes. All35 regions,32 callables,two closures,the workflow,project closure,full8 type inventory,and five original import-only restorations remain exact. No original endpoint,native,ref or activation action occurred in this preparation.\n\nThe existing r1 branch remains reserved to Root95. Both source and audit origins bind3990; audit bytes are unchanged. Current control reviews must bind the new executable core and the existing eight-role contract.\n";
 const frames=[];
 for(const n of["scope.json","CONTROL_REVIEW_CONTRACT.json","SOURCE_API_BINDINGS.json","READINESS.json"]){frames.push({path:C.prefix+"/"+n,before:B[n],after:O[n],before_pin:P(B[n]),after_pin:P(O[n]),whole_forward_and_inverse:"Exact whole-file replacement; exchange before and after to invert."});}
 O["METADATA_DELTA.json"]=J({schema:"p196-affine-four-case-repair-metadata-delta-v1",frames,scope_counts_unchanged:true,workflow_unchanged:true,full_type_inventory_unchanged:P(B["FULL_TYPE_INVENTORY.json"]),project_unchanged:P(B["PROJECT_CLOSURE.json"])});
 O["AUTHOR_CHECKS.json"]=J({schema:"p196-affine-four-case-repair-author-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source_math_reproved:false,native_actions:0,original_endpoint_requests:0});
 const manifest=JSON.parse(B["PREPARATION_MANIFEST.json"]);
 Object.assign(manifest,{schema:"p196-affine-four-case-repair-preparation-manifest-v1",source_snapshot:null,reviewed_commit:null,parent_commit:C.base,parent_tree:C.base_tree,additional_parent_commits:C.additional_parents,reviewed_engine:C.baseline_core,baseline_control_review:bpPin,target_descriptor_sha256:descriptor,controller_patches:1,workflow_patches:0,complete_callable_regions:32,unchanged_callable_regions:32,exact_nested_closures:2,changed_callable_regions:[],source_api_reviews:scope.targets.map(x=>x.original_source_review),roles,genuine_current_control_reviews:null,active_workflow_written:false,selected_preparation_builder:"preparation/build_four_case_repair.js"});
 manifest.historical_unselected_preparation_inputs=[...new Set([...(manifest.historical_unselected_preparation_inputs||[]),"preparation/build_four_remaining.js","preparation/FOUR_REMAINING_INPUTS.json"])];
 manifest.files={...manifest.files,...Object.fromEntries(Object.entries(O).map(([n,t])=>[n,P(t)]))};
 O["PREPARATION_MANIFEST.json"]=J(manifest);
 return{config:C,files:O,checks,scope,contract,roles,targets:scope.targets,descriptor,controllerPatches:delta.controller.substitutions,workflowPatches:[],functionBindings:fb,manifest,metadataFrames:frames,sourcePin:source,auditPin:audit,sourcePeerPin:reviewPin,baselinePeer:bpPin};
}

function finalizeFourCaseRepair(O,I,builderSource,U,G){
 const P=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const files={...O.files,"preparation/build_four_case_repair.js":builderSource,"preparation/FOUR_CASE_REPAIR_INPUTS.json":JSON.stringify(I,null,2)+"\n"};
 const m=JSON.parse(files["PREPARATION_MANIFEST.json"]);
 for(const k of["METADATA_DELTA.json","PREPARATION_MANIFEST.json","PUBLICATION_READBACK.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"])delete m.files[k];
 for(const n of["preparation/build_four_case_repair.js","preparation/FOUR_CASE_REPAIR_INPUTS.json"])m.files[n]=P(files[n]);
 m.dependency_invariant={old_import_count:5,new_original_grafts:0,new_original_payload_reads:0,all_original_role_pins_unchanged:true};
 files["PREPARATION_MANIFEST.json"]=JSON.stringify(m,null,2)+"\n";
 const meta=JSON.parse(files["METADATA_DELTA.json"]);
 meta.frames.push({path:O.config.prefix+"/PREPARATION_MANIFEST.json",before:I.baseline_files["PREPARATION_MANIFEST.json"],after:files["PREPARATION_MANIFEST.json"],before_pin:P(I.baseline_files["PREPARATION_MANIFEST.json"]),after_pin:P(files["PREPARATION_MANIFEST.json"]),whole_forward_and_inverse:"Exact whole-file replacement; exchange before and after to invert."});
 files["METADATA_DELTA.json"]=JSON.stringify(meta,null,2)+"\n";
 return files;
}
