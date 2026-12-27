function bindNineBinderCore(I,H) {
 const C=[],need=(id,ok)=>{C.push({id,pass:!!ok});if(!ok)throw Error(id);},json=x=>JSON.stringify(x,null,2)+"\n",same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const core=I.core_metadata,request=I.core_request,contract=JSON.parse(I.before_contract),readiness=JSON.parse(I.before_readiness),scope=JSON.parse(I.core_scope);
 need("actual source core SHA",core.sha===I.core_sha&&/^[0-9a-f]{40}$/.test(core.sha));
 need("actual sole DATA parent",core.parents.length===1&&core.parents[0].sha===I.data_metadata.sha);
 need("actual requested core parent",request.parent_sha===I.data_metadata.sha);
 need("actual requested core tree",request.tree_sha===core.tree.sha);
 need("actual DATA same binding",JSON.parse(I.core_cache_binding).snapshot_commit===I.data_metadata.sha);
 need("core readbacks120",I.core_readback.current_files.length===120);
 need("core readback paths unique",new Set(I.core_readback.current_files.map(f=>f.path)).size===120);
 need("complete current core readback",I.core_readback.current_files.every(f=>f.complete_text_checked===true&&f.commit===core.sha&&f.binding.entry.sha===f.git_blob&&f.binding.entry.size===f.bytes));
 need("exact84 core deltas",I.core_delta.length===84&&I.core_delta.every(d=>d.path.startsWith(I.prefix+"/")&&d.status!=="removed"));
 need("returned287 checks",I.core_reproduction.checks_passed===287&&I.core_reproduction.checks_failed===0);
 need("returned90 DATA checks",I.core_reproduction.data_checks_passed===90&&I.core_reproduction.data_checks_failed===0);
 need("returned22 files",I.core_reproduction.generated_files===22);
 need("fresh control not present",contract.reviewed_commit===null&&contract.source_identity_binding_pending===true&&contract.current_approval===null);
 need("current20 roles",Object.keys(contract.roles).length===20);
 need("fixed9 modules",contract.new_module_count===9&&scope.new_module_count===9);
 need("fixed9 endpoints",contract.new_endpoint_count===9&&scope.new_endpoint_count===9);
 need("fixed91 providers",contract.old_module_count===91&&scope.old_module_count===91);
 need("fixed27 stages",contract.new_native_stages===27&&scope.new_native_stages===27);
 need("fixed6 legacy providers",contract.legacy_module_count===6&&scope.legacy_module_count===6);
 need("fixed111 grafts",contract.legacy_graft_count===111&&scope.legacy_graft_count===111);
 need("exact descriptor",contract.target_descriptor_sha256==="61eac624aacdf10ca0cc84fcd8b91093402ff8d0b6e21423e4a6745d6b549aa4");
 need("scope remains inactive",scope.status==="PREPARED_INACTIVE");
 for(const k of ["source_commit","activation_base","root_control_review","independent_control_review"])need("scope null "+k,scope[k]===null);
 for(const [role,name]of [["controller","prepare_nine_union91_gate.py"],["origin_cache_adapter","git_origin_cache.py"],["origin_cache_binding","ORIGIN_CACHE_BINDING.json"],["origin_cache_manifest","GIT_ORIGIN_CACHE_MANIFEST.json"]]){
  const f=I.core_readback.current_files.find(v=>v.path===I.prefix+"/"+name),r=contract.roles[role];
  need("actual role leaf "+role,!!f&&r.bytes===f.bytes&&r.sha256===f.sha256&&r.git_blob===f.git_blob);
 }
 contract.reviewed_commit=core.sha;contract.source_identity_binding_pending=false;
 readiness.source_core=core.sha;readiness.source_identity_binding_pending=false;
 const contractAfter=json(contract),readinessAfter=json(readiness);
 const inverse=JSON.parse(contractAfter);inverse.reviewed_commit=null;inverse.source_identity_binding_pending=true;
 need("complete contract inverse",json(inverse)===I.before_contract);
 const inverseReady=JSON.parse(readinessAfter);inverseReady.source_core=null;inverseReady.source_identity_binding_pending=true;
 need("complete readiness inverse",json(inverseReady)===I.before_readiness);
 const frames=[{path:"CONTROL_REVIEW_CONTRACT.json",before:I.before_contract,after:contractAfter},{path:"READINESS.json",before:I.before_readiness,after:readinessAfter}];
 const delta={schema:"p196-nine-four-binder-core-binding-delta-v1",actual_core:core.sha,planned_parent:core.sha,whole_frames:frames,changed_runtime_files:[],changed_sources:[],changed_audits:[],changed_cache_entries:[],source_scope_freeze_fields_unchanged:true,standalone_binding_commit:null};
 const binding={schema:"p196-nine-four-binder-core-binding-v1",source_core:core.sha,actual_core_metadata:core,actual_data_metadata:I.data_metadata,actual_source_review_final:I.source_review_final,actual_retirement:I.retirement,request,raw_response:I.core_response,exact_core_delta_count:I.core_delta.length,current_contract_pin:H(contractAfter),current_readiness_pin:H(readinessAfter),current_root_approval:null,current_independent_approval:null,scope_status:"PREPARED_INACTIVE",qualification:"Immutable core documents retain null self-identities; this actual binding supplies them externally. Only the two documented core identity pairs change. Runtime, source, audit, cache and workflow bytes remain those of the actual core."};
 const result={schema:"p196-nine-four-binder-binding-checks-v1",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C,original_requests:0,opaque_payload_reads:0,native:0,ref_actions:0};
 return {files:{"CONTROL_REVIEW_CONTRACT.json":contractAfter,"READINESS.json":readinessAfter,"binder_revision/BINDING_DELTA.json":json(delta),"binder_revision/CORE_BINDING.json":json(binding),"binder_revision/CORE_READBACK_RECEIPT.json":json(I.core_readback),"binder_revision/BINDING_CHECKS.json":json(result)},checks:result};
}
