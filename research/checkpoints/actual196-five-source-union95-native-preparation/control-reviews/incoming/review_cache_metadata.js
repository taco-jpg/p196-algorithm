function reviewCacheMetadata(I,H){
const C=[],a=(name,ok)=>C.push({name,passed:!!ok}),f=I.files,K=JSON.parse(f["GIT_ORIGIN_CACHE_MANIFEST.json"]),B=JSON.parse(f["ORIGIN_CACHE_BINDING.json"]),pre=I.prefix;
const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}",eq=(x,y)=>stable(x)===stable(y),pin=(x,y)=>["bytes","sha256","git_blob"].every(k=>x[k]===y[k]);
a("actual_cache_snapshot",B.snapshot_commit===I.data_metadata.sha&&B.snapshot_tree===I.data_metadata.tree.sha&&eq(B.snapshot_actual_metadata,I.data_metadata)&&B.snapshot_cache_tree===I.cache_tree.sha&&I.core_cache_binding.entry.sha===I.cache_tree.sha&&I.cache_tree.truncated===false);
a("cache193_34_18",K.entries.length===193&&Object.keys(K.original_api_commits).length===34&&K.entries.filter(x=>x.content_kind==="opaque_binary").length===18&&f["git_origin_cache.py"].includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 193, 34, 18"));
a("derived_manifest_prefix",B.cache_prefix===pre+"/origin-cache"&&B.manifest_origin.path===pre+"/GIT_ORIGIN_CACHE_MANIFEST.json"&&B.manifest_origin.commit===B.snapshot_commit&&pin(H(f["GIT_ORIGIN_CACHE_MANIFEST.json"]),B.manifest_origin)&&B.received174_binding_pending===false);
const leaves=I.cache_tree.tree.filter(x=>x.type==="blob"),leafMap=new Map(leaves.map(x=>[x.path,x]));
a("193_unique_actual_cache_leaves",leaves.length===193&&new Set(K.entries.map(x=>x.cache_path)).size===193&&new Set(K.entries.map(x=>x.original_commit+"\n"+x.original_path)).size===193);
for(const e of K.entries){
const path=e.cache_path.slice((pre+"/origin-cache/").length),leaf=leafMap.get(path),p=e.expected,m=K.original_api_commits[e.original_commit];let root=m?.tree.sha,ok=m?.sha===e.original_commit&&root===e.original_root_tree;const parts=e.original_path.split("/");
for(let k=0;k<e.original_path_chain.length;k++){const q=e.original_path_chain[k];ok=ok&&q.parent_tree_sha===root&&q.path===parts[k];if(k+1<parts.length){ok=ok&&q.type==="tree"&&q.mode==="040000";root=q.sha;}else ok=ok&&q.type==="blob"&&q.mode==="100644"&&q.sha===p.git_blob_sha1&&q.size===p.bytes;}
a("original_and_current_cache_leaf:"+e.original_commit+":"+e.original_path,ok&&e.original_path_chain.length===parts.length&&e.cache_path===pre+"/origin-cache/"+e.original_commit+"/"+e.original_path&&leaf?.sha===p.git_blob_sha1&&leaf?.size===p.bytes&&leaf?.mode==="100644"&&leaf?.type==="blob");
}
a("182_inherited_entries_literal",K.entries.slice(0,182).every((e,i)=>eq(e,I.inherited_manifest.entries[i])));
a("11_actual_received_entries",K.entries.slice(182).length===11&&K.entries.slice(182).every(e=>["7912205393e695f7d114327ce781772ff5c98ad8","29514e2b2a59ee9391aa8ff4f46035ca982039aa"].includes(e.original_commit)));
return C;
}