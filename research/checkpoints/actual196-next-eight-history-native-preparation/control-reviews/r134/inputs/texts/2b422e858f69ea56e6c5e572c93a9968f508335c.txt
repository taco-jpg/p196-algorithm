function buildNextEightCache(input,H){
 const req=(x,m)=>{if(!x)throw Error(m);},canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const base=JSON.parse(input.baseline_manifest.text),prefix=input.cache_prefix,entries=base.entries.map(e=>({...e,cache_path:prefix+"/"+e.original_commit+"/"+e.original_path,read_roles:[...e.read_roles]}));
 const by=new Map(entries.map(e=>[e.original_commit+":"+e.original_path,e])),commits={...base.original_api_commits};
 const newChecks=[];
 for(const r of input.records){
  const o=r.origin,leaf=r.binding.entry;
  req(r.metadata.sha===o.commit&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===o.git_blob&&leaf.size===o.bytes,"actual original leaf "+o.path);
  req(r.binding.chain.length===o.path.split("/").length,"complete original path");
  if(!r.opaque)req(typeof r.text==="string"&&eq(H(r.text),pin(o)),"full ordinary original bytes");
  else req(r.text===null&&r.complete_text_read===false,"opaque body not read");
  const key=o.commit+":"+o.path,role={role:r.read_role,maximum_bytes:o.bytes};
  if(by.has(key)){
   const e=by.get(key);req(e.expected.git_blob_sha1===o.git_blob&&e.expected.bytes===o.bytes&&e.expected.sha256===o.sha256,"no address pin conflict");
   if(!e.read_roles.some(x=>eq(x,role)))e.read_roles.push(role);
  }else{
   const e={original_commit:o.commit,original_path:o.path,original_root_tree:r.metadata.tree.sha,
    original_path_chain:r.binding.chain.map(({tree,...rest})=>({parent_tree_sha:tree,...rest})),original_leaf:leaf,
    expected:{bytes:o.bytes,sha256:o.sha256,git_blob_sha1:o.git_blob,mode:"100644",type:"blob"},
    content_kind:r.opaque?"opaque_binary":"utf8",read_roles:[role],cache_path:prefix+"/"+o.commit+"/"+o.path,
    publication_method:"link_existing_git_blob_without_reencoding",
    verification_method:r.opaque?"original_tree_leaf_and_immutable_blob_link":"complete_utf8_bytes_sha256_git_blob_and_original_tree_path",
    snapshot_author_payload_reads:r.opaque?0:1,payload_read_qualification:r.opaque?"Opaque object or archive left unread during preparation.":"Complete ordinary UTF-8 body hash-exact; no proof execution."};
   entries.push(e);by.set(key,e);
  }
  if(commits[o.commit])req(eq(commits[o.commit],r.metadata),"exact original commit metadata");else commits[o.commit]=r.metadata;
  newChecks.push({original_commit:o.commit,original_path:o.path,...pin(o),opaque:r.opaque,ordinary_complete:!r.opaque});
 }
 entries.sort((a,b)=>(a.original_commit+"\0"+a.original_path).localeCompare(b.original_commit+"\0"+b.original_path));
 const used=[...new Set(entries.map(e=>e.original_commit))].sort();
 req(used.length===Object.keys(commits).length&&used.every(s=>commits[s]),"exact used original commits");
 const opaque=entries.filter(e=>e.content_kind==="opaque_binary").length,utf8=entries.length-opaque;
 const newAddresses=entries.filter(e=>!base.entries.some(b=>b.original_commit===e.original_commit&&b.original_path===e.original_path));
 const manifest={schema:"p196-git-origin-cache-v1",status:"PREPARED_EXACT_ORIGIN_SNAPSHOT",repository:"taco-jpg/p196-algorithm",
  snapshot_commit:null,snapshot_commit_binding:"Externally bound only after actual DATA publication",
  parent_commit:input.parent.sha,parent_tree:input.parent.tree.sha,cache_prefix:prefix,
  scope:{addresses:entries.length,original_commits:used.length,utf8_entries:utf8,opaque_binary_entries:opaque,
   total_bytes:entries.reduce((n,e)=>n+e.expected.bytes,0),inherited_addresses:base.entries.length,new_addresses:newAddresses.length,
   inherited_complete_text_hash_checks:base.scope.inherited_complete_text_hash_checks+base.scope.new_complete_text_hash_checks,
   new_complete_text_hash_checks:newAddresses.filter(e=>e.content_kind==="utf8").length,unread_saved_log_entries:base.scope.unread_saved_log_entries,
   unread_binary_entries:opaque,current_target_source_audit:16,current_target_reviews:8,current_received_history6_addresses:50,
   current_received174_addresses:11,current_existing_history3_addresses:11},
  original_api_commits:Object.fromEntries(used.map(s=>[s,commits[s]])),entries,
  preservation:{all_inherited_original_address_and_leaf_pins_unchanged:true,all_inherited_opaque_and_log_bodies_unread:true,source_audit_type_bytes_unchanged:true,
   historical_origin_metadata_retained:true,historical_git_local_availability_claimed:false,original_endpoint_requests:0,native_processes:0,ref_mutations:0},
  baseline_manifest:{commit:input.baseline_manifest.commit,path:input.baseline_manifest.path,...H(input.baseline_manifest.text)},
  qualification:"Exact current transport cache only. Historical API origins remain provenance; no historical Git fetch, accepted proof replay, or original acquisition is authorized."};
 return{manifest,text:JSON.stringify(manifest,null,2)+"\n",newChecks,newAddresses,
  tree_elements:entries.map(e=>({path:e.cache_path,mode:"100644",type:"blob",sha:e.expected.git_blob_sha1}))};
}
