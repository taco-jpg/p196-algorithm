function buildDataLongGraphMetadata(donor,cfg,programPins,binding,describe){
 const clone=x=>JSON.parse(JSON.stringify(x)),enc=x=>JSON.stringify(x,null,2)+"\n";
 const norm=x=>{if(typeof x==="string"){for(const[a,b]of binding.scope_replacements)x=x.split(a).join(b);return x;}if(Array.isArray(x))return x.map(norm);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,norm(v)]));return x;};
 if(!binding.finite)throw Error("Genuine finite Root FULL binding required");
 const f=binding.finite,oldFinite=donor["stage_manifest.json"].stages[0],oldData=donor["stage_manifest.json"].stages[1];
 if(oldFinite.module!=="P196.FoldedDFAMonitor.Original196FiniteDepthCertificate0001"||oldData.module!=="P196.FoldedDFAMonitor.Original196SavedTrial3FiniteData0001")throw Error("Exact donor targets");
 if(JSON.stringify(oldFinite.source)!==JSON.stringify(f.source))throw Error("Finite source mismatch");
 const external=norm(donor["external_inputs.json"]);
 const finiteRow={module:oldFinite.module,declared_direct_imports:clone(oldFinite.all_direct_imports),status:"GENUINE_ROOT_FULL_ACCEPTED_CURRENT_SOURCE_OBJECT_PAIR",source:clone(f.source),object:clone(f.object),authority_kind:"ROOT_FULL",acceptance_record:{path:"reference/Root_finite27_FULL.json",...f.record},acceptance_selectors:clone(f.selectors),source_binding:clone(f.source_binding),object_binding:clone(f.object_binding),FULL_acceptance_assertion:clone(f.FULL_acceptance_assertion),source_payload:{kind:"git_blob",repository:cfg.repository,blob:f.source.git_blob,bytes:f.source.bytes,sha256:f.source.sha256,authority_commit:f.commit},object_payload:{kind:"git_blob",repository:cfg.repository,blob:f.object.git_blob,bytes:f.object.bytes,sha256:f.object.sha256,authority_commit:f.commit},source_API_or_proof_checks_replayed:0};
 external.modules.push(finiteRow);external.external_count=27;external.accepted_evidence_modules=27;external.pending=[];external.status="BOUND_EXACT_EXTERNAL_ROOT_ACCEPTED_INPUTS";
 external.current_dependency_overrides.push({module:oldFinite.module,Root_FULL_commit:f.commit,source:clone(f.source),object:clone(f.object)});external.current_new_objects_not_external_imports=true;
 const externalNames=external.modules.map(x=>x.module),exBy=new Map(external.modules.map(x=>[x.module,x]));if(exBy.size!==27)throw Error("Exactly 27 external modules");
 const s=norm(oldData),rel=s.module.replaceAll(".","/"),vr=cfg.work+"/stage_work/01/lean",cr=cfg.work+"/custody/stages/01";
 Object.assign(s,{cohort:1,cohort_id:cfg.scope,ordinal:1,external_imports:clone(s.project_import_closure),same_cohort_imports:[],local_import_status:"NO_SAME_COHORT_IMPORTS_ALL_27_ARE_GENUINE_EXTERNAL_FULL",source_verification_path:vr+"/"+rel+".lean",object_verification_path:vr+"/"+rel+".olean",custody_root:cr});
 s.fresh_audit_template.path="queries/data_long_compile_01/stage_01.lean";s.import_overlay.ordinal=1;s.import_overlay.copy_receipt=cr+"/import_overlay.json";
 if(s.project_import_closure.length!==27||s.project_import_closure.some(m=>!exBy.has(m)))throw Error("Target closure");
 const sm=norm(donor["stage_manifest.json"]);Object.assign(sm,{stage_count:1,external_modules:externalNames,stages:[s],project_union:28,final_certificate_closure:28,final_concrete_certificate_module_included:false,current_data_module_only:true});
 const overlay=norm(donor["import_overlay_contract.json"]),oldOverlay=donor["import_overlay_contract.json"].ordered_stages[1],o=norm(oldOverlay);
 Object.assign(overlay,{stage_count:1,accepted_external_modules:27,source_program:clone(programPins["programs/run_cohort.py"]),process_program:clone(programPins["programs/process_once.py"])});
 overlay.per_stage_limits.compiler_seconds=600;overlay.per_stage_limits.kernel_seconds=600;
 Object.assign(o,{ordinal:1,verification_root:vr,source:clone(s.source),target_source_path:s.source_verification_path,target_object_path:s.object_verification_path,project_search_roots:[vr],copy_receipt:s.import_overlay.copy_receipt});
 o.rows=s.project_import_closure.map(module=>{const prior=oldOverlay.rows.find(x=>x.module===module),ext=exBy.get(module);if(!prior||!ext)throw Error("Missing overlay import");const z=norm(prior),mr=module.replaceAll(".","/");return Object.assign(z,{source:clone(ext.source),object:clone(ext.object),origin_kind:"PRIOR_GENUINE_EXTERNAL_ACCEPTANCE",accepted_external_authority:{kind:ext.authority_kind,record:clone(ext.acceptance_record)},local_stage:null,local_object_binding:null,overlay_source:vr+"/"+mr+".lean",overlay_object:vr+"/"+mr+".olean"});});
 o.project_compile_path_count=110;o.project_official_path_count=112;overlay.ordered_stages=[o];overlay.per_stage_overlay_paths=[54];
 overlay.snapshot_accounting.external_pair_bytes_per_stage=[external.modules.reduce((n,m)=>n+m.source.bytes+m.object.bytes,0)];overlay.snapshot_accounting.source_bytes_per_overlay=[o.rows.reduce((n,r)=>n+r.source.bytes,0)];overlay.snapshot_accounting.local_object_bytes_per_overlay=[0];
 const physical=norm(donor["physical_protection_maps.json"]),p=norm(donor["physical_protection_maps.json"].stages[1]);
 Object.assign(p,{cohort:1,ordinal:1,module:s.module,immutable_external_modules:clone(externalNames),immutable_earlier_local_modules:[]});
 const origin=externalNames.flatMap(m=>[".lean",".olean"].map(ext=>cfg.base+"/"+m.replaceAll(".","/")+ext)),overlayPaths=o.rows.flatMap(r=>[r.overlay_source,r.overlay_object]);
 p.project_paths_before_compile=[...origin,...overlayPaths,s.source_verification_path,cr+"/source.lean"];p.project_paths_before_official=[...p.project_paths_before_compile,s.object_verification_path,cr+"/object.olean"];
 p.project_compile_path_count=p.project_paths_before_compile.length;p.project_official_path_count=p.project_paths_before_official.length;p.immutable_stage_import_overlay_paths=overlayPaths;p.overlay_receipt=s.import_overlay.copy_receipt;p.import_overlay_contract=describe(enc(overlay));
 if(p.project_compile_path_count!==110||p.project_official_path_count!==112||new Set(p.project_paths_before_official).size!==112)throw Error("Protection map");physical.stages=[p];
 const sa=norm(donor["source_authority_contract.json"]),g=clone(sa.groups.find(x=>x.group_id==="generated"));if(!g)throw Error("Missing generated group");g.modules=g.modules.filter(x=>x.module===s.module);if(g.modules.length!==1)throw Error("One target source");
 Object.assign(sa,{groups:[g],source_modules:1,status:"BOUND_ONE_CURRENT_SOURCE_API_GROUP",pending:[],ordered_targets:[s.module]});
 return{external_inputs:external,stage_manifest:sm,import_overlay_contract:overlay,physical_protection_maps:physical,source_authority_contract:sa};
}

