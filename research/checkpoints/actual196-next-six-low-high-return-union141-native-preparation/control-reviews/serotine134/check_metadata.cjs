"use strict";
const U=require("./review_utils.cjs");
function checkMetadata(I){
 const F=I.files,Q=[],c=(n,p)=>Q.push({name:n,pass:p===true}),eq=(n,a,b)=>c(n,U.same(a,b));
 const B=JSON.parse(I.binding.source_binding),C=JSON.parse(I.binding.contract),M=JSON.parse(F["CORE_MANIFEST.json"]),sc=JSON.parse(I.binding.source_commit_metadata),bc=JSON.parse(I.binding.binding_commit_metadata),tree=JSON.parse(I.trees.current_prefix_tree),by=Object.fromEntries(tree.tree.map(x=>[x.path,x]));
 eq("actual-source-commit",sc.sha,I.source_commit);eq("actual-source-tree",sc.tree.sha,B.source_tree);eq("actual-binding-parent",bc.parents.map(x=>x.sha),[I.source_commit]);eq("bound-source",B.source_commit,I.source_commit);eq("bound-reviewed-source",C.reviewed_commit,I.source_commit);
 eq("bound-prefix",B.preparation_prefix,I.prefix);eq("bound-scope",[C.new_module_count,C.new_endpoint_count,C.old_module_count,C.new_native_stages],[6,15,141,18]);eq("bound-author-exclusion",C.excluded_runtime_author_agent,"/root/v1_minimal_review");
 eq("bound-role-map",B.roles,M.roles);eq("contract-role-map",C.roles,M.roles);eq("bound-input-pins",B.input_pins,M.input_pins);eq("contract-freeze-fields",C.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]);
 eq("actual-prefix-tree",tree.sha,B.preparation_tree);c("actual-tree-complete",tree.truncated===false);
 for(const step of B.source_actual_prefix_chain){const t=JSON.parse(I.trees["ancestor/"+step.tree]),leaf=t.tree.find(x=>x.path===step.path);c("prefix-path/"+step.path,t.truncated===false&&leaf?.type==="tree"&&leaf.sha===step.sha);}
 function localLeaf(path,p){const r=path.startsWith(I.prefix+"/")?path.slice(I.prefix.length+1):path,x=by[r];return !!x&&x.type==="blob"&&x.mode==="100644"&&x.sha===(p.git_blob??p.git_blob_sha1)&&x.size===p.bytes;}
 for(const [role,p]of Object.entries(M.roles))c("actual-role-leaf/"+role,localLeaf(p.path,p));
 for(const [path,p]of Object.entries(M.input_pins))c("actual-input-leaf/"+path,localLeaf(path,p));
 const phys=JSON.parse(F["ORIGINAL_GIT_BINDINGS.json"]).grafts;eq("physical-count",phys.length,111);for(const g of phys)c("actual-physical/"+g.path,localLeaf(g.path,g));

 const cache=JSON.parse(F["GIT_ORIGIN_CACHE_MANIFEST.json"]),old=JSON.parse(I.baseline.cache),key=e=>e.original_commit+"\n"+e.original_path,current=new Map(cache.entries.map(e=>[key(e),e]));
 eq("exact-new-cache-addresses",I.new_origin_entries,cache.entries.filter(e=>!new Set(old.entries.map(key)).has(key(e))));
 const oldPrefix="research/checkpoints/actual196-next-eight-low-high-return-union139-native-preparation/origin-cache";
 const failures=old.entries.filter(e=>!U.same({...e,cache_path:e.cache_path.replace(oldPrefix,I.prefix+"/origin-cache")},current.get(key(e))));
 eq("literal719-cache-history",failures.map(key),[]);eq("current-cache-counts",[cache.entries.length,Object.keys(cache.original_api_commits).length,cache.entries.filter(e=>e.content_kind==="opaque_binary").length],[740,191,63]);
 for(const e of cache.entries)c("actual-cache/"+key(e),localLeaf(e.cache_path,{bytes:e.expected.bytes,git_blob:e.expected.git_blob_sha1}));
 for(const e of I.new_origin_entries){const actual=JSON.parse(I.origins["commit/"+e.original_commit]);eq("new-origin-root/"+key(e),[actual.sha,actual.tree.sha],[e.original_commit,e.original_root_tree]);let parent=e.original_root_tree;const parts=[];
 for(let n=0;n<e.original_path_chain.length;n++){const p=e.original_path_chain[n],t=JSON.parse(I.origins["tree/"+p.parent_tree_sha]),leaf=t.tree.find(x=>x.path===p.path);parts.push(p.path);c("new-origin-path/"+key(e)+"/"+n,parent===p.parent_tree_sha&&t.truncated===false&&!!leaf&&leaf.sha===p.sha&&leaf.type===p.type&&leaf.mode===p.mode&&(p.type!=="blob"||leaf.size===e.expected.bytes));parent=p.sha;}
 eq("new-origin-full-path/"+key(e),parts.join("/"),e.original_path);eq("new-origin-blob/"+key(e),parent,e.expected.git_blob_sha1);}
 const pin=JSON.parse(F["ORIGIN_CACHE_BINDING.json"]);eq("cache-address-binding",[pin.address_count,pin.original_api_commit_count,pin.opaque_member_count],[740,191,63]);eq("cache-snapshot",[pin.snapshot_commit,pin.snapshot_cache_tree],[B.cache.snapshot_commit,B.cache.snapshot_cache_tree]);
 const prefixCache=tree.tree.find(x=>x.path==="origin-cache");eq("cache-tree-preserved",prefixCache?.sha,B.cache.snapshot_cache_tree);
 const coreTypes=JSON.parse(F["FULL_TYPE_INVENTORY.json"]);eq("binding-target-order",B.targets.map(x=>x.module),coreTypes.modules.map(x=>x.module));
 return Q;
}
module.exports={checkMetadata};
