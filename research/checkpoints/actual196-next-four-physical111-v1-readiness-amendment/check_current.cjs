"use strict";
function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
function eq(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
function plain(e){return e?{path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})}:null;}
function run(I,H){
 const rows=[],C=(name,pass)=>rows.push({name,pass:pass===true}),K=JSON.parse(I.contract.content),G=JSON.parse(I.graft_bindings.content),S=JSON.parse(I.scope.content);
 const old=Object.fromEntries(I.beforeTree.tree.map(e=>[e.path,e])),now=Object.fromEntries(I.afterTree.tree.map(e=>[e.path,e])),core=Object.fromEntries(I.sourceCoreTree.tree.map(e=>[e.path,e]));
 const rel=p=>p.startsWith(I.prefix+"/")?p.slice(I.prefix.length+1):p;
 const matches=(e,size,sha)=>!!e&&e.type==="blob"&&e.mode==="100644"&&e.size===size&&e.sha===sha;
 for(const k of ["contract","graft_bindings","scope","controller","prior_v1_control","prior_root_control"]){const r=I[k],h=H(r.content);C("complete ordinary input "+k,["bytes","sha256","git_blob"].every(p=>h[p]===r.hash[p]));}
 C("actual two-link repair identity",I.afterPath.commit.sha===I.repair_commit&&I.repair_commit==="ccb847ce3b0932967f6092c970d0cb75a7d99791"&&I.afterPath.commit.tree.sha==="dbbdddc55b153ddecf9d1b4be0d921ce82e4c507");
 C("sole retired parent",I.afterPath.commit.parents.length===1&&I.afterPath.commit.parents[0].sha===I.retired_parent&&I.beforePath.commit.sha===I.retired_parent);
 C("complete actual preparation trees",!I.beforeTree.truncated&&!I.afterTree.truncated&&I.beforeTree.sha===I.beforePath.leaf.sha&&I.afterTree.sha===I.afterPath.leaf.sha);
 C("source core remains9d",I.native_source==="9d803febb3cec0ece9cabbc2f5b2d4952626a74b"&&K.reviewed_commit===I.native_source&&I.contract.ref==="f33bb391b9448627fbe71379b29c22cef33ab9ee");
 C("literal preflight physical111 guard",I.controller.content.includes('assert bindings["original_payload_downloads"]==0 and len(bindings["grafts"])==111')&&I.controller.content.includes('assert path.is_file() and path.stat().st_size==item["bytes"]')&&I.controller.content.includes('assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==item["git_blob"]'));
 C("physical manifest count and authority",G.schema==="p196-r95-affine-nine-consumers-original-git-bindings-v1"&&G.original_payload_downloads===0&&G.grafts.length===111&&new Set(G.grafts.map(x=>x.path)).size===111);
 const beforeBad=G.grafts.filter(g=>!matches(old[g.path],g.bytes,g.git_blob)),coreBad=G.grafts.filter(g=>!matches(core[g.path],g.bytes,g.git_blob));
 C("prior integration omission exactly108 missing",beforeBad.length===108&&beforeBad.every(g=>!old[g.path])&&coreBad.length===108&&coreBad.every(g=>!core[g.path]));
 C("three prior physical paths were already exact",G.grafts.filter(g=>matches(old[g.path],g.bytes,g.git_blob)).length===3);
 for(const g of G.grafts)C("actual physical graft "+g.path,matches(now[g.path],g.bytes,g.git_blob));
 const beforeBlobs=Object.values(old).filter(e=>e.type==="blob"),afterBlobs=Object.values(now).filter(e=>e.type==="blob");
 const added=afterBlobs.filter(e=>!old[e.path]),modified=afterBlobs.filter(e=>old[e.path]&&!eq(plain(e),plain(old[e.path]))),deleted=beforeBlobs.filter(e=>!now[e.path]);
 C("exact108 ADD zero MODIFY DELETE",added.length===108&&modified.length===0&&deleted.length===0);
 C("added leaf set equals missing physical set",eq(added.map(e=>e.path).sort(),beforeBad.map(g=>g.path).sort()));
 const bTop=I.chainTrees[I.beforePath.leaf.sha],aTop=I.chainTrees[I.afterPath.leaf.sha],bm=Object.fromEntries(bTop.tree.map(e=>[e.path,e])),am=Object.fromEntries(aTop.tree.map(e=>[e.path,e]));
 const topChanges=[...new Set([...Object.keys(bm),...Object.keys(am)])].filter(p=>!eq(plain(bm[p]),plain(am[p]))).sort();
 C("only two top-level links added",eq(topChanges,["original-members","original92-actual-evidence.tar.gz"])&&topChanges.every(p=>!bm[p]&&am[p]));
 C("exact original-members subtree link",am["original-members"].type==="tree"&&am["original-members"].mode==="040000"&&am["original-members"].sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 C("exact original archive Git link",matches(am["original92-actual-evidence.tar.gz"],5577941,"1f70556031ef5f7113c9a85e8c8b6829f9af1c4f"));
 C("complete107 original-member leaves",afterBlobs.filter(e=>e.path.startsWith("original-members/")).length===107);
 const parts=I.prefix.split("/");
 for(let i=0;i<parts.length;i++){
  const b=I.chainTrees[I.beforePath.chain[i].sha],a=I.chainTrees[I.afterPath.chain[i].sha];
  C("no unrelated repository change at "+(I.beforePath.chain[i].path||"/"),!b.truncated&&!a.truncated&&eq(b.tree.filter(e=>e.path!==parts[i]).map(plain),a.tree.filter(e=>e.path!==parts[i]).map(plain)));
 }
 for(const [name,p]of Object.entries(K.roles)){
  const path=rel(p.path);
  C("unchanged current runtime role "+name,matches(now[path],p.bytes,p.git_blob)&&eq(plain(now[path]),plain(old[path]))&&eq(plain(now[path]),plain(core[path])));
 }
 C("all77 operative roles covered",Object.keys(K.roles).length===77);
 const copyRows=[];
 for(const t of S.targets){
  copyRows.push({path:rel(t.source_path),bytes:t.source_bytes,git_blob:t.source_git_blob,role:"source",module:t.module});
  copyRows.push({path:rel(t.audit_path),bytes:t.audit_bytes,git_blob:t.audit_git_blob,role:"audit",module:t.module});
  copyRows.push({path:t.original_source_review.local_file,bytes:t.original_source_review.bytes,git_blob:t.original_source_review.git_blob,role:"genuine",module:t.module});
 }
 for(const p of copyRows)C("unchanged target "+p.role+" "+p.module,matches(now[p.path],p.bytes,p.git_blob)&&eq(plain(now[p.path]),plain(old[p.path]))&&eq(plain(now[p.path]),plain(core[p.path])));
 C("four complete target triples preserved",copyRows.length===12&&S.targets.length===4&&S.new_module_count===4&&S.new_endpoint_count===9&&S.new_native_stages===12&&S.old_module_count===126);
 const cacheLeaves=I.originalCacheTree.tree.filter(e=>e.type==="blob"),currentCache=afterBlobs.filter(e=>e.path.startsWith("origin-cache/"));
 C("exact529 cache leaves retained",cacheLeaves.length===529&&currentCache.length===529&&cacheLeaves.every(e=>matches(now["origin-cache/"+e.path],e.size,e.sha)&&eq(plain(now["origin-cache/"+e.path]),plain(old["origin-cache/"+e.path]))));
 C("whole cache tree unchanged",now["origin-cache"].sha===old["origin-cache"].sha&&now["origin-cache"].sha===I.originalCacheTree.sha&&I.originalCacheTree.sha==="de4a90bad909bc4a68f3964599ddf3dcb721af62");
 C("all661 prior leaves unchanged",beforeBlobs.length===661&&beforeBlobs.every(e=>eq(plain(e),plain(now[e.path])))&&afterBlobs.length===769);
 C("scope remains historical frozen metadata",eq(plain(old["scope.json"]),plain(now["scope.json"]))&&eq(plain(old["CONTROL_REVIEW_CONTRACT.json"]),plain(now["CONTROL_REVIEW_CONTRACT.json"])));
 const v=JSON.parse(I.prior_v1_control.content),r=JSON.parse(I.prior_root_control.content);
 C("both prior controls bound to unchanged source",v.reviewed_commit===I.native_source&&r.reviewed_commit===I.native_source&&v.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&r.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 C("no old source-suite or intake process",Object.values(I.operations).every(v=>v===0));
 return {passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows,before:{physical_exact:3,physical_missing:108},after:{physical_exact:111,physical_missing:0},delta:{added:added.length,modified:modified.length,deleted:deleted.length},operations:I.operations};
}
module.exports={run};
