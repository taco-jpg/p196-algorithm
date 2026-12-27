function checkOriginCache(I,H){
 const C=[],add=(id,pass,detail)=>C.push({id,pass:!!pass,detail});
 const M=I.manifest,A=I.addresses,D=I.original_metadata,T=I.trees,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=e=>e.original_commit+"\n"+e.original_path;
 const safe=p=>typeof p==="string"&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\u0000")&&p.split("/").every(x=>x!==""&&x!=="."&&x!=="..");
 add("schema",M.schema==="p196-git-origin-cache-v1",M.schema);
 add("data_only",M.status==="DATA_SNAPSHOT_ONLY_NATIVE_RESTORATION_PENDING"&&M.snapshot_commit===null,M.status);
 add("linear_parent",M.parent_commit==="216cae12a75c68292401e0ea8ac916cbae1f4aa9"&&M.parent_tree==="c43f8d3ec0a046a611f513af9a32166615bf685c",M.parent_commit);
 const ap=H(I.addresses_text),op=H(I.original_metadata_text);
 add("address_blob",ap.bytes===111908&&ap.git_blob_sha1==="cefdac142878e59c4f42decc166dd04bf61b2d36"&&ap.sha256==="bd0aafb98e2fa1f2ea63fdd7d83c36144228cd55c7e3f538a81244f9d1a4784a",ap);
 add("original_metadata_blob",op.bytes===55932&&op.git_blob_sha1==="7093b441c94afbc083b522eed4315d494b9459a4"&&op.sha256==="5d57750f3ff30094504d93927efb0c0173814209ba7f879566de28d5243e09a1",op);
 add("addresses_153",M.entries.length===153&&A.entries.length===153&&A.unique_addresses===153,M.entries.length);
 add("address_set",eq(M.entries.map(key),A.entries.map(key))&&new Set(M.entries.map(key)).size===153,153);
 add("cache_paths_unique",new Set(M.entries.map(e=>e.cache_path)).size===153,153);
 add("origins_28",Object.keys(M.original_api_commits).length===28&&new Set(M.entries.map(e=>e.original_commit)).size===28,28);
 add("original_origin_scope",eq(Object.keys(M.original_api_commits).sort(),[...new Set([...D.preflight_origins,...D.runtime_origins.map(x=>x.commit)])].sort()),28);
 add("cache_prefix",M.cache_prefix==="research/checkpoints/nine-source-git-transport-recovery/cache",M.cache_prefix);
 add("format_counts",M.entries.filter(e=>e.content_kind==="utf8").length===139&&M.entries.filter(e=>e.content_kind==="opaque_binary").length===14,{utf8:139,opaque_binary:14});
 add("total_bytes",M.entries.reduce((n,e)=>n+e.expected.bytes,0)===38903898,38903898);
 add("all_existing_blob_links",M.entries.every(e=>e.publication_method==="link_existing_git_blob_without_reencoding"),153);
 add("excluded_from_native",M.preservation.cache_excluded_from_native_source_build===true,true);
 add("no_historical_fetch_claim",M.preservation.no_historical_git_reachability_claim===true,true);
 add("zero_author_effects",["native_source_changes","proof_processes","scalar_censuses","original_endpoint_requests","artifact_payload_requests","binary_payload_reads","log_payload_reads","ref_actions"].every(k=>M.preservation[k]===0),0);
 add("complete_tree_records",Object.keys(T).length===178&&Object.entries(T).every(([s,t])=>t.sha===s&&t.truncated!==true&&Array.isArray(t.tree)),178);
 for(const c of D.commits)add("api_commit:"+c.sha,eq(M.original_api_commits[c.sha],c),{sha:c.sha,tree:c.tree.sha,parents:c.parents.map(p=>p.sha)});
 const seen=new Map();let utf=0,opaque=0,logs=0;
 for(let i=0;i<M.entries.length;i++){
  const e=M.entries[i],a=A.entries[i],id=String(i).padStart(3,"0"),p={bytes:a.bytes,sha256:a.sha256,git_blob_sha1:a.git_blob_sha1,mode:a.mode,type:a.type};
  add("original_pins_roles:"+id,key(e)===key(a)&&eq(e.expected,p)&&e.content_kind===a.content_kind&&eq(e.read_roles,a.read_roles),{commit:e.original_commit,path:e.original_path});
  add("cache_path:"+id,safe(e.original_path)&&safe(e.cache_path)&&e.cache_path===M.cache_prefix+"/"+e.original_commit+"/"+e.original_path,e.cache_path);
  add("original_bounds:"+id,Number.isSafeInteger(e.expected.bytes)&&e.expected.bytes>=0&&e.read_roles.every(r=>Number.isSafeInteger(r.maximum_bytes)&&e.expected.bytes<=r.maximum_bytes),{bytes:e.expected.bytes,roles:e.read_roles});
  let sha=M.original_api_commits[e.original_commit]?.tree?.sha,ok=sha===e.original_root_tree;
  const parts=e.original_path.split("/");ok=ok&&parts.length===e.original_path_chain.length;
  for(let j=0;j<parts.length;j++){
   const b=e.original_path_chain[j],matches=T[sha]?.tree.filter(x=>x.path===parts[j])||[];
   if(!b||b.parent_tree_sha!==sha||b.path!==parts[j]||matches.length!==1){ok=false;break;}
   const raw={...b};delete raw.parent_tree_sha;if(!eq(raw,matches[0]))ok=false;
   if(j<parts.length-1){if(b.mode!=="040000"||b.type!=="tree")ok=false;sha=b.sha;}
   else if(!eq(raw,e.original_leaf)||b.mode!==e.expected.mode||b.type!==e.expected.type||b.sha!==e.expected.git_blob_sha1||b.size!==e.expected.bytes)ok=false;
  }
  add("original_tree_path:"+id,ok,{root:e.original_root_tree,leaf:e.original_leaf.sha,segments:parts.length});
  if(e.verification_method==="complete_utf8_bytes_sha256_git_blob_and_original_tree_path"){
   utf++;let actual=seen.get(e.expected.git_blob_sha1);const body=I.texts[e.expected.git_blob_sha1];
   if(!actual&&typeof body==="string"){actual=H(body);seen.set(e.expected.git_blob_sha1,actual);}
   add("complete_text:"+id,e.content_kind==="utf8"&&actual?.bytes===e.expected.bytes&&actual?.sha256===e.expected.sha256&&actual?.git_blob_sha1===e.expected.git_blob_sha1,actual||null);
  }else{
   const log=/\/members\/logs\/[^/]+\.log$/.test(e.original_path);if(log)logs++;if(e.content_kind==="opaque_binary")opaque++;
   add("unread_blob_link:"+id,e.verification_method==="original_tree_leaf_and_immutable_blob_link"&&e.snapshot_author_payload_reads===0&&(log||e.content_kind==="opaque_binary")&&!(e.expected.git_blob_sha1 in I.texts),{saved_log:log,kind:e.content_kind,blob:e.expected.git_blob_sha1});
  }
 }
 add("verification_partition",utf===123&&opaque===14&&logs===16,{complete_utf8:123,unread_binary:14,unread_log:16});
 add("unique_text_bodies",seen.size===121&&Object.keys(I.texts).length===121,seen.size);
 const roles=M.entries.reduce((o,e)=>{for(const r of e.read_roles){const k=r.role.startsWith("target:")?"target":r.role.startsWith("source_review:")?"source_review":r.role.startsWith("carrier85")?"carrier85":r.role.startsWith("received1912")?"received1912":r.role;o[k]=(o[k]||0)+1;}return o;},{});
 add("runtime_partition",eq(roles,{source_review:9,legacy_bound_origin:106,target:18,carrier85:9,received1912:11}),roles);
 return{schema:"p196-git-origin-cache-static-checks-v1",status:C.every(c=>c.pass)?"PASS":"FAIL",passed:C.filter(c=>c.pass).length,failed:C.filter(c=>!c.pass).length,checks:C,qualification:"Data and immutable path/pin checks only; native restoration pending. No binary/log payload, original endpoint, proof process or ref action."};
}
