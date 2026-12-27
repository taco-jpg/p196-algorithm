function initializeCanonicalRepair(D,C,source,root,sourceFiles,H){
  const clone=x=>JSON.parse(JSON.stringify(x));
  const oldPlan=D["plan.json"].value;
  const renames=[
    [C.donor_package,C.package],
    ["saved_table_canonical_path_0001/first_compile",C.runtime_relative],
    ["/tmp/p196_saved_table_canonical_path_0001_first_compile_staging",C.staging],
    ["saved-table-canonical-path-0001","saved-table-canonical-path-0001-elaboration-repair1"],
    ["SAVED_TABLE_CANONICAL_PATH_0001","SAVED_TABLE_CANONICAL_PATH_0001_ELABORATION_REPAIR1"],
    ["decodeSavedTableCanonicalPath0001OwnedCompileAndOfficialDiagnostics","decodeSavedTableCanonicalPath0001ElaborationRepair1OwnedCompileAndOfficialDiagnostics"],
    ["saved-table-canonical-path-0001-elaboration-repair1-first-compile","saved-table-canonical-path-0001-elaboration-repair1-compile"]
  ];
  const rename=s=>renames.reduce((v,[a,b])=>v.split(a).join(b),s);
  const S={schema:"p196-canonical-repair1-constructed-state-v1",config:C,renames,raws:{},aliases:{},derivations:{},checks:[],history:[]};
  const putRaw=(p,raw,origin="NEW_CURRENT_METADATA")=>{delete S.aliases[p];S.raws[p]={raw,pin:H.pinText(raw),origin};};
  const put=(p,v)=>putRaw(p,JSON.stringify(v,null,2)+"\n");
  const alias=(p,row)=>{if(row.raw!==undefined)S.raws[p]={raw:row.raw,pin:row.pin,origin:"EXACT_EXISTING_RAW_ALIAS"};else S.aliases[p]=clone(row.pin);};
  for(const [p,row]of Object.entries(D)){
    alias("history/accepted_operations_ff4dbdba/"+p,row);
    if(!p.startsWith("metadata/")&&!p.startsWith("history/")&&!["source_manifest.json","review_request.json","README.md"].includes(p))alias(p,row);
  }
  for(const[p,row]of Object.entries(sourceFiles))alias("history/current_repair_source/"+p,row);
  alias("compile_source/SavedTableCanonicalPath0001.lean.txt",source);
  alias("compile_source/independent_source_API_review.json",root);
  alias("reference/current_Root_source_API_review.json",root);
  alias("history/Root_original_source_API_review.json",D["reference/current_Root_source_API_review.json"]);
  const api=root.value;
  const inv=clone(D["reference/accepted_source_inventory.json"].value);
  Object.assign(inv,{module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes,
    source_review_commit:C.source_commit,Root_source_API_commit:C.Root_source_API_commit,
    origin:"Same fourteen genuinely accepted source/object pairs; target-only three-site elaboration repair.",
    historical_original_source_inventory:D["reference/accepted_source_inventory.json"].pin,
    actual_declaration_count:21,all_21_declaration_headers_unchanged:true});
  put("reference/accepted_source_inventory.json",inv);
  const exactPinMap=new Map(Object.keys(S.raws).filter(p=>D[p]).map(p=>[D[p].pin.sha256,S.raws[p].pin]));
  const req=clone(D["requirements.json"].value);
  for(const row of req.destinations){
    row.path=rename(row.path);
    const p=exactPinMap.get(row.sha256);
    if(p){row.sha256=p.sha256;row.bytes=p.bytes;row.content_key=p.sha256;}
  }
  const contents={};
  for(const [key,old]of Object.entries(req.contents)){
    const x=clone(old),p=exactPinMap.get(key);
    if(p){x.sha256=p.sha256;x.bytes=p.bytes;if(x.kind==="git_blob")x.blob=p.git_blob;}
    if(x.package_path)x.package_path=rename(x.package_path);
    if(p&&p.sha256!==key)x.commit=p.git_blob===root.pin.git_blob?C.Root_source_API_commit:C.source_commit;
    contents[x.sha256]=x;
  }
  contents[S.raws["reference/accepted_source_inventory.json"].pin.sha256].commit="960452dbfdffe2aef903b95aa3ab4d305e2478d9";
  contents[S.raws["reference/accepted_source_inventory.json"].pin.sha256].published_path="reproduction/actual196_saved_table_residue_potential_41ada/canonical_table_bridge/elaboration_repair_0001/operations_preparation_checkpoint_0001/prepared_data/reference/accepted_source_inventory.json";
  contents[root.pin.sha256].published_path="reproduction/actual196_saved_table_residue_potential_41ada/canonical_table_bridge/elaboration_repair_0001/reviews/Root_source_API/Root_source_API_review.json";
  contents[source.pin.sha256].published_path=C.source_prefix+"/SavedTableCanonicalPath0001.lean";
  req.contents=contents;
  req.schema=rename(req.schema);
  req.module=C.module;req.compile_preparation_commit=C.source_commit;
  req.source_api_review_pending=false;
  req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(contents).length;
  req.required_bytes=req.destinations.reduce((n,x)=>n+x.bytes,0);
  req.unique_bytes=Object.values(contents).reduce((n,x)=>n+x.bytes,0);
  req.current_source_API_roles_alias_one_exact_Root_record=true;
  req.prior_operations_commit=C.donor_commit;
  req.prior_failed_original=C.old_failed_original;
  put("requirements.json",req);
  const modules=clone(D["compile_source/harness/import_inventory.json"].value.modules);
  const inventory=clone(D["compile_source/harness/import_inventory.json"].value);
  inventory.schema=rename(inventory.schema);
  Object.assign(inventory,{source_sha256:C.source.sha256,source_bytes:C.source.bytes,
    source_inventory_sha256:S.raws["reference/accepted_source_inventory.json"].pin.sha256,modules});
  put("compile_source/harness/import_inventory.json",inventory);
  const execution=clone(D["compile_source/harness/execution_inputs.json"].value);
  execution.schema=rename(execution.schema);
  Object.assign(execution,{source_sha256:C.source.sha256,source_bytes:C.source.bytes,
    import_inventory_sha256:S.raws["compile_source/harness/import_inventory.json"].pin.sha256,
    requirements_sha256:S.raws["requirements.json"].pin.sha256,
    protected_files:req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))});
  put("compile_source/harness/execution_inputs.json",execution);
  const endpoints=clone(D["compile_source/harness/endpoint_plan.json"].value);
  endpoints.schema=rename(endpoints.schema);endpoints.source=clone(C.source);
  put("compile_source/harness/endpoint_plan.json",endpoints);
  const parentFiles=Object.entries(sourceFiles).map(([path,row])=>({path,...row.pin})).sort((a,b)=>a.path.localeCompare(b.path));
  put("history/parent_source_inventory.json",{schema:"p196-current-parent-source-inventory-v1",commit:C.source_commit,
    prefix:C.source_prefix,files:parentFiles,file_count:parentFiles.length,owned_tree:"ac194d028738187aca481f62f4bf3616ea156652",source_snapshot_only:true});
  const shape=JSON.parse(rename(JSON.stringify(D["expected_official_protection_shape.json"].value)));
  shape.original_fixed_files=clone(execution.protected_files);
  shape.original_fixed_paths=clone(execution.protected_files);
  shape.original_fixed_count=req.required_paths;shape.expected_complete_count=req.required_paths+shape.newly_bound_paths.length;
  put("expected_official_protection_shape.json",shape);
  const entries=Object.values(contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
  const bytes=[];
  for(const row of entries){bytes.push(...H.utf8Bytes("100644 "+row.sha256+"\0"));for(let j=0;j<40;j+=2)bytes.push(parseInt(row.git_blob.slice(j,j+2),16));}
  const head=H.utf8Bytes("tree "+bytes.length+"\0");S.checkout_tree=H.sha1Bytes([...head,...bytes]);
  S.counts={imports:modules.length,closure:modules.length+1,restore:req.required_paths,locators:req.distinct_payloads,
    compile:req.required_paths+1,official:shape.expected_complete_count,checkout:entries.length,
    checkout_bytes:entries.reduce((n,x)=>n+x.bytes,0),checkout_max:Math.max(...entries.map(x=>x.bytes)),parent_source_files:parentFiles.length};
  for(const p of Object.keys(S.aliases))if(p.startsWith("checkout_payloads/"))delete S.aliases[p];
  for(const p of Object.keys(S.raws))if(p.startsWith("checkout_payloads/"))delete S.raws[p];
  for(const row of entries)S.aliases["checkout_payloads/"+row.sha256]=row;
  const index=clone(D["checkout_payload_index.json"].value);
  Object.assign(index,{schema:rename(index.schema),git_tree:S.checkout_tree,
    origin_requirements:{path:"requirements.json",bytes:S.raws["requirements.json"].pin.bytes,sha256:S.raws["requirements.json"].pin.sha256},
    entries,entry_count:entries.length,total_payload_bytes:S.counts.checkout_bytes,maximum_payload_bytes:S.counts.checkout_max,
    direct_content_rows:entries.length,direct_content_bytes:S.counts.checkout_bytes,requirements_sha256:S.raws["requirements.json"].pin.sha256});
  put("checkout_payload_index.json",index);
  S.source_requirements_map=Object.fromEntries(req.destinations.map(x=>[x.path,{sha256:x.sha256,bytes:x.bytes}]));
  S.sparse_checkout_expected=[C.package,C.source_prefix,".github/workflows"];
  S.source_API_required_fields=Object.fromEntries(["schema","status","module","canonical_module","source","source_commit","reviewed_commit","ordered_endpoints","endpoint_count","source_status","material_source_edit_count","exact_inverse","all_definitions_unchanged","sole_import_unchanged","accepted_dependency_modules","complete_target_closure","new_global_declarations","new_assumptions","original_failure_verification_commit","original_failure_status","original_source_unchanged_retry_authorized","actual_declaration_count","all_21_declaration_headers_unchanged","resource_proposal","actual","actual_object","full_kernel_acceptance","execution_authorized"].map(k=>{if(!(k in api))throw Error("Missing current Root field "+k);return[k,clone(api[k])];}));
  return S;
}
