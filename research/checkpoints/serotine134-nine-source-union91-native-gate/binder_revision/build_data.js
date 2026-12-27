function buildNineBinderData(I,H) {
 const clone=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 const need=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail:detail??null});if(!ok)throw Error(id);};
 const key=e=>e.original_commit+":"+e.original_path;
 function bound(r) {
  const p=H(r.text),c=r.binding.chain;
  return p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob&&r.metadata.sha===r.commit&&
   c.length===r.path.split("/").length&&c[0].tree===r.metadata.tree.sha&&c.every((e,j)=>e.path===r.path.split("/")[j]&&(j===0||e.tree===c[j-1].sha))&&
   r.binding.entry.sha===p.git_blob&&r.binding.entry.size===p.bytes&&r.binding.entry.mode==="100644"&&r.binding.entry.type==="blob";
 }
 need("four exact selected indexes",same(I.selected_indexes,[0,1,3,4]));
 need("actual repair source origin",I.repair_core.sha==="76e79ecc604e8840d96f008494f4134e441524f9");
 need("actual retirement source parent",I.repair_core.parents.length===1&&I.repair_core.parents[0].sha===I.retirement.sha);
 need("actual retirement pinned",I.retirement.sha==="0d724d7e12f4392b3dda857f62ff9c981d0064b8");
 need("source review final exists",/^[0-9a-f]{40}$/.test(I.review_final.sha)&&I.review_final.tree&&I.review_final.parents.length===1);
 const baseline=JSON.parse(I.baseline_manifest.text),scope=JSON.parse(I.baseline_scope.text),manifest=clone(baseline);
 need("baseline nine fixed targets",scope.targets.length===9&&scope.new_endpoint_count===9&&scope.old_module_count===91&&scope.new_native_stages===27);
 need("baseline source scope inactive",scope.status==="PREPARED_INACTIVE"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 need("baseline cache cardinality",baseline.entries.length===153&&Object.keys(baseline.original_api_commits).length===28);
 const replacement=new Map(),frames=[],sources={};
 for(const r of I.repairs){
  const index=r.index,t=scope.targets[index],name=t.module.split(".").pop();
  need("selected target "+name,I.selected_indexes.includes(index)&&r.source.commit===I.repair_core.sha);
  need("current source complete binding "+name,bound(r.source));
  need("current review complete binding "+name,bound(r.review));
  need("baseline source complete binding "+name,bound(r.before_source));
  need("baseline audit complete binding "+name,bound(r.audit));
  const at=r.repair.change.offset_utf16;
  need("single underscore whole inverse "+name,r.before_source.text.slice(at,at+2)==="ha"&&r.source.text===r.before_source.text.slice(0,at)+"_"+r.before_source.text.slice(at));
  need("source byte plus one "+name,r.source.bytes===r.before_source.bytes+1);
  need("source prior pin "+name,r.before_source.git_blob===t.source_git_blob&&r.before_source.sha256===t.source_sha256&&r.before_source.bytes===t.source_bytes);
  need("literal old audit authority "+name,r.repair.audit_origin.commit===t.audit_origin_commit&&r.repair.audit_origin.path===t.audit_origin_path&&r.audit.git_blob===t.audit_git_blob&&r.audit.sha256===t.audit_sha256&&r.audit.bytes===t.audit_bytes);
  const report=JSON.parse(r.review.text);
  need("current genuine schema "+name,report.schema==="p196-independent-source-api-review-v1");
  need("current genuine status "+name,report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false&&report.checks_failed===0&&report.checks_passed>0&&same(report.blockers,[]));
  need("current genuine identity "+name,report.reviewed_commit===r.source.commit&&report.module===t.module&&same(report.endpoints,t.endpoints));
  need("full imported type flag "+name,report.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const [role,origin,path,p]of [["source",r.source.commit,r.source.path,H(r.source.text)],["audit",t.audit_origin_commit,t.audit_origin_path,H(r.audit.text)]]){
   const v=report[role];need("current report "+role+" "+name,v.commit===origin&&v.path===path&&v.bytes===p.bytes&&v.sha256===p.sha256&&v.git_blob_sha1===p.git_blob);
  }
  const types=I.full_types.modules[index];
  need("literal full public type "+name,same(report.full_public_types,types.full_public_types));
  need("literal full imported type "+name,same(report.full_expanded_types,types.full_expanded_types));
  for(const [role,oldCommit,oldPath,newRecord] of [["source",t.source_origin_commit,t.source_origin_path,r.source],["review",t.original_source_review.commit,t.original_source_review.path,r.review]]){
   const oldKey=oldCommit+":"+oldPath,old=baseline.entries.find(e=>key(e)===oldKey);need("one baseline mapped "+role+" "+name,!!old&&baseline.entries.filter(e=>key(e)===oldKey).length===1);
   const e=clone(old),p=H(newRecord.text);e.original_commit=newRecord.commit;e.original_path=newRecord.path;e.original_root_tree=newRecord.metadata.tree.sha;
   e.original_path_chain=newRecord.binding.chain.map(({tree,...node})=>({parent_tree_sha:tree,...node}));
   e.original_leaf=clone(newRecord.binding.entry);e.expected={bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob,mode:"100644",type:"blob"};
   e.cache_path=baseline.cache_prefix+"/"+newRecord.commit+"/"+newRecord.path;
   e.read_roles=e.read_roles.map(v=>({...v,maximum_bytes:p.bytes}));
   e.publication_method="exact authenticated existing UTF-8 blob link";
   e.verification_method="complete UTF-8 body, SHA256 and Git blob matched to actual original commit/root/path/leaf";
   e.snapshot_author_payload_reads=0;
   replacement.set(oldKey,e);frames.push({module:t.module,role,before:old,after:e});
   manifest.original_api_commits[newRecord.commit]=clone(newRecord.metadata);
  }
  sources[t.source_path]=r.source.text;sources[I.gate_prefix+"/"+t.original_source_review.local_file]=r.review.text;
 }
 need("actual common report is genuine final parent",I.review_final.parents[0].sha===I.repairs[0].review.commit&&I.repairs.every(r=>r.review.commit===I.repairs[0].review.commit));
 need("actual report is author-final child",I.repairs[0].review.metadata.parents.length===1&&I.repairs[0].review.metadata.parents[0].sha==="956af3e3dab399900e9b9406bf2fd8b11c94fce2");
 need("exactly eight address replacements",replacement.size===8&&frames.length===8);
 manifest.entries=baseline.entries.map(e=>replacement.get(key(e))??clone(e));
 const actualOrigins=new Set(manifest.entries.map(e=>e.original_commit));
 manifest.original_api_commits=Object.fromEntries(Object.entries(manifest.original_api_commits).filter(([k])=>actualOrigins.has(k)));
 need("address cardinality preserved",manifest.entries.length===153&&new Set(manifest.entries.map(key)).size===153);
 need("opaque member cardinality preserved",manifest.entries.filter(e=>e.content_kind==="opaque_binary").length===14);
 const unchanged=manifest.entries.filter(e=>!frames.some(f=>key(f.after)===key(e)));
 need("145 exact unchanged mappings",unchanged.length===145&&unchanged.every(e=>same(e,baseline.entries.find(b=>key(b)===key(e)))));
 manifest.parent_commit=I.review_final.sha;manifest.parent_tree=I.review_final.tree.sha;
 manifest.snapshot_commit=null;manifest.snapshot_commit_binding="Bound externally after this actual DATA publication";
 manifest.status="PREPARED_EXACT_CURRENT_NINE_BINDER_REPAIR_DATA";
 manifest.scope={...manifest.scope,original_commits:actualOrigins.size,total_bytes:manifest.entries.reduce((n,e)=>n+e.expected.bytes,0)};
 manifest.original_metadata_source={historical:clone(baseline.original_metadata_source),current_sources:I.repairs.map(r=>({commit:r.source.commit,path:r.source.path,git_blob:r.source.git_blob})),current_reviews:I.repairs.map(r=>({commit:r.review.commit,path:r.review.path,git_blob:r.review.git_blob})),authority:"Whole actual API commit/root/path/leaf records retained for every exact read address."};
 manifest.address_list_source={historical:clone(baseline.address_list_source),current_delta_path:I.data_prefix+"/REPAIR_CACHE_DELTA.json"};
 manifest.preservation={...manifest.preservation,native_source_changes:4,source_revision:"Four approved private binder spellings gain one underscore; every mathematical proof and public type is unchanged.",provider_identity_changes:0,unchanged_original_mappings:145,changed_source_mappings:4,changed_genuine_review_mappings:4,original_audit_origins_retained:true};
 const text=JSON.stringify(manifest,null,2)+"\n";
 const delta={schema:"p196-nine-binder-cache-delta-v1",baseline_manifest:{commit:I.baseline_manifest.commit,path:I.baseline_manifest.path,...H(I.baseline_manifest.text)},new_manifest_pin:H(text),baseline_counts:{addresses:153,origins:28,opaque:14},current_counts:{addresses:153,origins:actualOrigins.size,opaque:14},exact_eight_frames:frames,whole_unmodified_mappings:145,all_provider_mappings_unchanged:true,all_audit_mappings_unchanged:true,removed_cache_paths:frames.map(f=>f.before.cache_path),added_cache_paths:frames.map(f=>f.after.cache_path),source_revision_author:"Root",source_genuine_reviewer:"R134",preparation_author:"Incoming",native:false,original_requests:0,payload_reads:0,ref_actions:0};
 return {manifest,manifest_text:text,delta,delta_text:JSON.stringify(delta,null,2)+"\n",frames,source_and_review_copies:sources,cache_links:frames.map(f=>({path:f.after.cache_path,mode:"100644",type:"blob",sha:f.after.expected.git_blob_sha1})),cache_removals:frames.map(f=>({path:f.before.cache_path,mode:"100644",type:"blob",sha:null})),checks:{schema:"p196-nine-binder-data-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,lean:0,python:0,native:0,original_requests:0,payload_reads:0,ref_actions:0}};
}
