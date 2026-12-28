(() => {
 const H=eval(load("H_code")),old=load("native644_predecessor_files"),S=load("native644_scope_map").files,A=load("native644_audit_files"),C=load("copy340_files"),D=load("copy161_files"),j=x=>JSON.stringify(x,null,2)+"\n";
 const f={...old},p=JSON.parse(load("native644_plan_pre_reset_text")),names={...JSON.parse(S["ROOT_FIXED_SCOPE.json"]).native_control_names,provider161_directory:"research/checkpoints/ffba-left-tail-verified52/original38-accepted161-one-pair-byte-provider-20261223",provider161_work_directory:"p196_native644_original38_copy161",runtime_work_directory:"p196_native644_runtime36_restore",preflight_work_directory:"p196_native644_preflight"};
 const recs=JSON.parse(A["CORRECTED_TARGET_RECORDS.json"]),keep=new Set(recs.map(r=>r.source_file));
 for(const path of Object.keys(f))if(path.startsWith("source/")&&!keep.has(path))delete f[path];
 for(const [path,t] of Object.entries(S))if(path.startsWith("source/")||path.startsWith("adopted_peers/"))f[path]=t;
 f["core674.json"]=S["core674.json"];delete f["core673.json"];
 f["accepted341_closure.json"]=load("current_closure_text");delete f["accepted339_closure.json"];
 f["root_authority/ROOT_SCOPE.json"]=S["ROOT_FIXED_SCOPE.json"];
 f["root_authority/ROOT_SCOPE_AUDIT_CORRECTION.json"]=A["REPORT.json"];
 f["root_authority/ROOT_CORRECTED_TARGET_RECORDS.json"]=A["CORRECTED_TARGET_RECORDS.json"];
 f["root_authority/ROOT_ORIGINAL_TARGET_RECORDS.json"]=A["history/ORIGINAL_TARGET_RECORDS.json"];
 f["root_authority/ROOT_SCOPE_TRANSPORT.json"]=load("scope644_index_text");
 f["root_authority/ROOT_ORIGINAL_ACCEPTED_CLOSURE.json"]=S["accepted341_closure.json"];
 f["audits/native644_qualification_table.json"]=A["AUDIT_NAME_TABLE.json"];
 f["adopted_peers/native644_audit_qualification_report.json"]=A["REPORT.json"];
 f["adopted_peers/native644_audit_qualification_binding.json"]=A["BINDING.json"];
 f["adopted_authority/current_native_acceptance.json"]=S["original643/ROOT_INTAKE.json"];
 f["root_authority/original643_root_intake.json"]=S["original643/ROOT_INTAKE.json"];
 f["root_authority/original643_batch_projection.json"]=S["original643/console_batch_projection.json"];
 f["root_authority/original643_failed_compile.log"]=S["original643/failed_compile.log"];
 f["adopted_peers/zero_lower_tail150_review.json"]=S["repair/Tail150_FULL_REPORT.json"];
 f["adopted_peers/zero_lower_tail150_binding.json"]=S["repair/Tail150_BINDING.json"];
 f["adopted_peers/copy161_cap501_transport.json"]=S["accepted161/Cap501_TRANSPORT_INDEX.json"];
 f["adopted_peers/copy161_cap501_review.json"]=S["accepted161/Cap501_FULL_REPORT.json"];
 f["adopted_peers/copy161_cap501_binding.json"]=S["accepted161/Cap501_BINDING.json"];
 f["adopted_peers/copy161_root_full_adoption.json"]=S["accepted161/ROOT_FULL_ADOPTION.json"];
 f["adopted_peers/native643_cap7781_review.json"]=C["adopted_peers/native643_cap7781_review.json"];
 f["adopted_peers/native643_cap7781_binding.json"]=C["adopted_peers/native643_cap7781_binding.json"];
 for(const key of ["report","binding","index"])f["adopted_peers/copy340_cap11596_"+({report:"review",binding:"binding",index:"transport"}[key])+".json"]=load("native644_peer340_"+key+"_text");
 for(const key of ["author_report.json","AUTHOR_BINDING.json"])f["adopted_peers/copy340_"+key]=C[key];
 f["adopted_peers/copy340_author_transport.json"]=load("copy340_author_index_text");

 function inputManifest(files,script,spec){
   const M=JSON.parse(files["INPUT_MANIFEST.json"]),paths=new Set(M.files.map(r=>r.path));
   const extra=[script,spec,"consumer_contract.json","INPUT_MANIFEST.json"].filter(x=>!paths.has(x));
   return {schema:"p196-native644-provider-input-manifest/v1",files:[...M.files,...extra.map(path=>({path,...H.id(files[path])}))],python_asts:[script,"historical_inventory_downloader.py"],sealed_provider_input_manifest:{file:"INPUT_MANIFEST.json",...H.id(files["INPUT_MANIFEST.json"])},sealed_rows:M.files.length,additional_exact_control_rows:extra.length,provider_source_unchanged:true};
 }
 f["provider_inputs/original643.json"]=j(inputManifest(C,"copy_original643_selected340.py","copy643_spec.json"));
 f["provider_inputs/original38.json"]=j(inputManifest(D,"copy_original38_accepted161.py","copy161_spec.json"));delete f["provider_inputs/original642.json"];
 const cs=JSON.parse(D["consumer_contract.json"]),row={...p.providers[1].selected_tuple,original_location:"new_proof_gate/lean",provenance:"ORIGINAL38_ACCEPTED161_ONE_PAIR",source:cs.member_manifest.kinds.source,object:cs.member_manifest.kinds.object};
 const catalog={schema:"p196-native644-two-provider-selected341/v1",historical_provider_authorities:{original643:674,original38:673},current_tuple_authority:674,union_pairs:341,selected_pairs:341,excluded_superset_modules:[],providers:{original643:JSON.parse(C["selected340_pairs.json"]),original38:[row]}};
 f["provider_catalog.json"]=j(catalog);
 const rows=load("native644_base_workflow_read").map(x=>({path:x.path,sha:x.sha,size:x.size,type:x.type}));
 const prior=JSON.parse(old["inherited_workflow_inventory.json"]).files;
 const normal=a=>a.map(x=>[x.path,x.sha||x.git_blob,x.size??x.bytes]).sort((a,b)=>a[0].localeCompare(b[0]));
 if(JSON.stringify(normal(rows))!==JSON.stringify(normal(prior)))throw Error("Actual frozen71 ancestry differs");
 f["inherited_workflow_inventory.json"]=j({schema:"p196-native644-actual-frozen71-workflows/v1",base_commit:p.base_authority.commit,base_tree:p.base_authority.tree,source_url:"https://api.github.com/repos/taco-jpg/p196-algorithm/contents/.github/workflows?ref="+p.base_authority.commit,observed_count:71,files:rows,claim:"The complete immutable-base contents read supplies these71 exact identities. No executed640/641/642/643 workflow is inferred into this research tree.",observation:"Fresh ordinary read after shared V8 reset; no ref mutation."});
 f["root_authority/base_workflow_contents_response.json"]=load("native644_base_workflow_read_text");
 for(const x of p.providers)x.input_manifest_sha256=H.id(f[x.input_manifest_file]).sha256;
 const catalogPin=H.id(f["provider_catalog.json"]);p.provider_catalog.sha256=catalogPin.sha256;p.provider_catalog.git_blob=catalogPin.git_blob;
 p.base_authority.inventory_sha256=H.id(f["inherited_workflow_inventory.json"]).sha256;
 if(H.id(f["root_authority/ROOT_SCOPE.json"]).sha256!==p.scope_revision.root_scope_sha256)throw Error("Root originalscope differs");
 if(H.id(f["core674.json"]).sha256!==p.authority.core_sha256)throw Error("core differs");
 f["target_plan.json"]=j(p);const planPin=H.id(f["target_plan.json"]);
 for(const [path,key] of [["run_new_targets.py","current_harness"],["restore_runtime36.py","current_runtime"],["validate_static.py","current_preflight"]]){
   const saved=load(key+"_text");f["history/native644_pre_reset/"+path]=saved;
   f[path]=path==="validate_static.py"?saved:saved.replace('PLAN_SHA = "620212d9c38a806130a47be653f908d820afb3231a1d85b8439d1fdda372e054"','PLAN_SHA = "'+planPin.sha256+'"');
   if(path!=="validate_static.py"&&f[path]===saved)throw Error("plan hash replacement absent");
 }
 f["history/native644_pre_reset/target_plan.json"]=load("native644_plan_pre_reset_text");
 f["history/native644_pre_reset/PRIMARY_SAVED_PINS.json"]=j(load("native644_primary_actuals"));
 f["author_evidence/history/shared_runtime_reset.json"]=j({schema:"p196-native644-shared-runtime-reset-custody/v1",preserved_primary_plan:H.id(load("native644_plan_pre_reset_text")),preserved_primary_controls:load("native644_primary_actuals"),lost_unsealed_strings:["two provider-input manifests","provider catalog serialization","workflow inventory wrapper","author-only delta/check arrays and drafts"],recovery:"All source/receipt/catalog authorities and complete prior scope/provider packets were recovered by exact immutable text reads. The metadata wrappers were newly serialized from exact inputs; the saved primary plan and controls are retained unchanged in history. Only necessary current manifest/catalog/inventory hashes and PLAN_SHA constants change. No claim of exact old wrapper/check-array recovery.",scope_source_logic_provider_guards_unchanged:true,pre_reset_python_delta_summary:{stages:41,sites:82,individual_array_unrecovered:true},pre_reset_scope_checks:586,prior_full_audit_checks:766,prior_full_provider_reviews_read_and_bound_before_reset:true,executor:0,provider:0,native:0,original_endpoint:0,ref:0});
 store("native644_files",f);store("native644_plan",p);store("native644_plan_pin",planPin);store("native644_names",names);store("copy340_selected",JSON.parse(C["selected340_pairs.json"]));
 return {files:Object.keys(f).length,current_plan:planPin,old_plan_preserved:true,provider_inputs:p.providers.map(x=>({id:x.id,sha:x.input_manifest_sha256,rows:JSON.parse(f[x.input_manifest_file]).files.length})),catalog:catalogPin,workflow_count:rows.length};
})
