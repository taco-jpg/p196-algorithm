
function checkCacheBindings(F, origins, actual, authorMeta, binding, contract, H, B, program) {
 const checks=[]; const ck=(name,ok)=>{checks.push({name,ok:!!ok});if(!ok)throw Error(name);};
 const current=JSON.parse(F["GIT_ORIGIN_CACHE_MANIFEST.json"]), prior=JSON.parse(origins["baseline-cache"].content), cb=JSON.parse(F["ORIGIN_CACHE_BINDING.json"]),scope=JSON.parse(F["scope.json"]);
 const coreTree=actual["core-recursive"],cacheTree=actual["cache-recursive"];
 ck("actual source commit/tree/parent",actual[B.source].tree.sha===B.tree&&same(actual[B.source].parents.map(x=>x.sha),[B.data]));
 ck("actual binding child/tree",actual[B.binding].tree.sha===B.binding_tree&&same(actual[B.binding].parents.map(x=>x.sha),[B.source]));
 ck("actual DATA parents/tree",actual[B.data].tree.sha===B.data_tree&&same(actual[B.data].parents.map(x=>x.sha),[current.parent_commit,B.baseline]));
 ck("actual source prefix tree",actual["core-prefix"].leaf.sha===binding.source_subtree&&coreTree.sha===binding.source_subtree&&coreTree.truncated===false);
 ck("actual DATA cache tree",actual["data-cache"].leaf.sha===B.cache&&cacheTree.sha===B.cache&&cacheTree.truncated===false);
 ck("author actual source metadata independently equal",same(authorMeta.core,actual[B.source])&&same(authorMeta.core_recursive_tree,coreTree));
 ck("author DATA metadata independently equal",same(authorMeta.data,actual[B.data]));
 ck("cache binding actual schema/status",cb.schema==="p196-git-origin-cache-binding-v1"&&cb.status==="ACTUAL_DATA_SNAPSHOT_BOUND");
 ck("cache binding actual identities",cb.snapshot_commit===B.data&&cb.snapshot_tree===B.data_tree&&cb.snapshot_cache_tree===B.cache&&cb.cache_prefix===B.prefix+"/origin-cache"&&same(cb.snapshot_actual_metadata,actual[B.data]));
 ck("cache manifest actual body pin",same(H(F["GIT_ORIGIN_CACHE_MANIFEST.json"]),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,cb.manifest_origin[k]])))&&cb.manifest_origin.commit===B.data&&cb.manifest_origin.path===B.prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json");
 const cacheLeaves=Object.fromEntries(cacheTree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const coreLeaves=Object.fromEntries(coreTree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ck("complete actual cache leaf cardinality",Object.keys(cacheLeaves).length===490&&current.entries.length===490&&prior.entries.length===481);
 const oldMap=Object.fromEntries(prior.entries.map(e=>[e.original_commit+":"+e.original_path,e])),newEntries=[];
 const ids=new Set();
 for(const e of current.entries){
  const id=e.original_commit+":"+e.original_path,rel=e.original_commit+"/"+e.original_path,leaf=cacheLeaves[rel],coreLeaf=coreLeaves["origin-cache/"+rel],ex=e.expected;
  ck("cache leaf "+id,!ids.has(id)&&e.cache_path===B.prefix+"/origin-cache/"+rel&&leaf&&coreLeaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===ex.git_blob_sha1&&leaf.size===ex.bytes&&coreLeaf.sha===leaf.sha&&coreLeaf.size===leaf.size);
  ids.add(id);
  let tree=e.original_root_tree;const path=[];let valid=current.original_api_commits[e.original_commit]?.sha===e.original_commit&&current.original_api_commits[e.original_commit]?.tree.sha===tree;
  for(const p of e.original_path_chain){valid=valid&&p.parent_tree_sha===tree;tree=p.sha;path.push(p.path);}
  const last=e.original_path_chain.at(-1);
  ck("original path continuity "+id,valid&&path.join("/")===e.original_path&&same(Object.fromEntries(Object.entries(last).filter(([k])=>k!=="parent_tree_sha")),e.original_leaf)&&last.type==="blob"&&last.mode==="100644"&&last.sha===ex.git_blob_sha1&&last.size===ex.bytes);
  if(oldMap[id]){
   const expected=structuredClonePortable(oldMap[id]);expected.cache_path=e.cache_path;
   ck("literal inherited cache mapping "+id,same(e,expected));
  }else newEntries.push(e);
  if(e.content_kind==="opaque_binary")ck("opaque metadata-only preservation "+id,e.snapshot_author_payload_reads===0&&oldMap[id]!==undefined);
 }
 ck("exact481 inherited plus9 current ordinary inputs",newEntries.length===9&&newEntries.every(e=>e.content_kind==="utf8")&&new Set(newEntries.map(e=>e.original_commit)).size===8);
 const expectedNew=[];
 for(const t of scope.targets){
  for(const role of ["source","audit"])expectedNew.push([t.module+":"+role,t[role+"_origin_commit"],t[role+"_origin_path"]]);
  expectedNew.push([t.module+":genuine",t.original_source_review.commit,t.original_source_review.path]);
 }
 ck("exact added cache address set",same(newEntries.map(e=>e.original_commit+":"+e.original_path).sort(),expectedNew.map(x=>x[1]+":"+x[2]).sort()));
 for(const [id,ref,path]of expectedNew){const e=newEntries.find(x=>x.original_commit===ref&&x.original_path===path),q=origins[id];ck("current added cache full original body "+id,q.ref===ref&&q.path===path&&q.hash.bytes===e.expected.bytes&&q.hash.sha256===e.expected.sha256&&q.hash.git_blob===e.expected.git_blob_sha1);}
 for(const [ref,value]of Object.entries(prior.original_api_commits))ck("literal inherited original commit "+ref,same(current.original_api_commits[ref],value));
 ck("exact original commit cardinality",Object.keys(current.original_api_commits).length===109&&Object.keys(prior.original_api_commits).length===101);
 ck("exact490/109/46 counts",current.scope.addresses===490&&current.scope.original_commits===109&&current.scope.opaque_binary_entries===46&&current.entries.filter(x=>x.content_kind==="opaque_binary").length===46&&current.entries.reduce((s,e)=>s+e.expected.bytes,0)===current.scope.total_bytes);
 ck("cache reader constants coupled",F["git_origin_cache.py"].includes('CACHE_PREFIX = "'+B.prefix+'/origin-cache"')&&F["git_origin_cache.py"].includes('ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 490, 109, 46'));

 ck("binding actual source counts",binding.source_commit===B.source&&binding.source_tree===B.tree&&binding.prefix===B.prefix&&binding.new_module_count===3&&binding.new_endpoint_count===14&&binding.new_native_stages===9&&binding.selected_retained_provider_count===124&&binding.prospective_selected_module_count===127);
 ck("binding unarmed and unchanged mathematical source",binding.activation_ready===false&&binding.source_or_audit_changed===false&&binding.all124_provider_rows_literal===true&&binding.task33_excluded===true);
 ck("binding cache identity/counts",binding.cache.snapshot===B.data&&binding.cache.tree===B.cache&&binding.cache.addresses===490&&binding.cache.original_commits===109&&binding.cache.opaque_members===46);
 const pin=(name)=>({path:B.prefix+"/"+name,...H(F[name])});
 ck("all72 reader roles represented",Object.keys(program.roles).length===72&&same(Object.keys(binding.roles).sort(),Object.keys(program.roles).sort())&&same(Object.keys(contract.roles).sort(),Object.keys(program.roles).sort()));
 for(const [role,name]of Object.entries(program.roles)){
  const q=pin(name),leaf=coreLeaves[name];
  ck("current bound reader role "+role,same(contract.roles[role],q)&&same(binding.roles[role],{commit:B.source,...q})&&leaf&&leaf.sha===q.git_blob&&leaf.size===q.bytes&&leaf.mode==="100644");
 }
 ck("all69 actual INPUT_PINS represented",Object.keys(program.inputs).length===69&&same(Object.keys(binding.inputs).sort(),Object.keys(program.inputs).sort()));
 for(const [name,input]of Object.entries(program.inputs)){const q=pin(name),leaf=coreLeaves[name];ck("current executable input "+name,same(H(F[name]),input)&&same(binding.inputs[name],{commit:B.source,...q})&&leaf&&leaf.sha===q.git_blob&&leaf.size===q.bytes);}
 ck("scope binding complete",same(binding.scope,{commit:B.source,...pin("scope.json")}));
 ck("nine exact selected source/audit/genuine bindings",Object.keys(binding.selected_files).length===9);
 for(const t of scope.targets){for(const role of ["source","audit","genuine"]){const n=role==="genuine"?t.original_source_review.local_file:t[role+"_path"].slice(B.prefix.length+1);const q=pin(n),leaf=coreLeaves[n];ck("current selected binding "+t.module+"/"+role,same(binding.selected_files[t.module+"/"+role],{commit:B.source,...q})&&leaf&&leaf.sha===q.git_blob&&leaf.size===q.bytes);}}
 ck("current contract exact schema/source/counts",contract.required_report_schema==="p196-next-three-nongrowing-return-chain-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.reviewed_commit===B.source&&contract.new_module_count===3&&contract.new_endpoint_count===14&&contract.old_module_count===124&&contract.new_native_stages===9&&contract.legacy_module_count===6&&contract.legacy_graft_count===111&&contract.source_identity_binding_pending===false);
 ck("current descriptor hash binding",contract.target_descriptor_sha256===binding.current_target_descriptor_sha256&&contract.target_descriptor_sha256===H(canonical(scope.targets)).sha256);
 ck("five-field freeze authority",same(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&same(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true&&contract.current_approval===null);
 return {schema:"p196-v1-independent-next3-cache-binding-checks-v1",checks_passed:checks.length,checks_failed:0,checks,cache_addresses:490,origin_commits:109,opaque_metadata_only:46,role_count:72,input_count:69,new_cache_origins:expectedNew};
}
