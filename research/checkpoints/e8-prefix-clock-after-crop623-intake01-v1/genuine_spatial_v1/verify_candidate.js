function verifyPrefixCandidate(F,meta,outerParts,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),check=(id,ok,detail={})=>checks.push({id,status:ok?"PASS":"FAIL",detail});
 const P=F.SOURCE_PACKET.value,C=F.CHECKOUT.value,O=F.CURRENT_OUTER_PLAN.value,B=F.BASELINE_OUTER.value;
 const norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),norms=es=>es.map(norm).sort((a,b)=>a.path.localeCompare(b.path));
 function resolve(root,path){let sha=root;for(const [i,name]of path.split("/").entries()){const t=meta.trees[sha];if(!t)return{exists:false,missing_tree:sha};const e=t.tree.find(x=>x.path===name);if(!e)return{exists:false};if(i===path.split("/").length-1)return{exists:true,entry:e};if(e.type!=="tree")return{exists:false};sha=e.sha;}return{exists:false};}
 for(const [sha,t]of Object.entries(meta.trees))check("tree.canonical."+sha,t.sha===sha&&t.truncated!==true&&G.treeHash(t.tree)===sha,{entries:t.tree.length});
 const cm=meta.commits;
 check("commit.candidate",cm.candidate.sha==="af06c3c2ca5438f7d5eafce558083512c27d6be5"&&cm.candidate.tree.sha===meta.predicted_root&&eq(cm.candidate.parents.map(x=>x.sha),[P.fixed_parent.commit]),{candidate:cm.candidate.sha,tree:cm.candidate.tree.sha});
 check("commit.parent",cm.parent.sha===P.fixed_parent.commit&&cm.parent.tree.sha===P.fixed_parent.tree,{parent:cm.parent.sha,tree:cm.parent.tree.sha});
 check("commit.executed-baseline",cm.baseline.sha==="34366a32808be1ea14271829882a93a09d7a5c8a"&&cm.baseline.tree.sha==="a75e5c0a21812444e980b659513a64b70f12d07a",{baseline:cm.baseline.sha,tree:cm.baseline.tree.sha});
 const additions=P.members.map(x=>({path:x.path,mode:"100644",type:"blob",sha:x.git_blob}));
 for(const r of["SOURCE_PACKET","CORE_INVENTORY"])additions.push({path:F[r].path,mode:"100644",type:"blob",sha:F[r].pin.git_blob});
 additions.push({path:P.complete_original_subtree.path,mode:"040000",type:"tree",sha:P.complete_original_subtree.sha});
 check("overlay.exact-declared-additions",additions.length===64&&new Set(additions.map(x=>x.path)).size===64&&eq(norms(additions),norms(meta.additions))&&eq(norms(additions),norms(F.PREDICTION.value.additions)),{ordinary:62,opaque:1,subtree:1});
 for(const n of meta.predicted_nodes){
  const before=n.before_sha?meta.trees[n.before_sha].tree:[],after=meta.trees[n.after_sha].tree;
  const bm=new Map(before.map(x=>[x.path,x])),am=new Map(after.map(x=>[x.path,x]));
  const changed=[...new Set([...bm.keys(),...am.keys()])].filter(k=>!eq(bm.get(k)&&norm(bm.get(k)),am.get(k)&&norm(am.get(k)))).sort();
  check("overlay.node."+n.directory,eq(norms(before),norms(n.before_entries))&&eq(norms(after),norms(n.expected_entries))&&eq(changed,n.changed_children)&&before.every(x=>am.has(x.path)),{before:n.before_sha,after:n.after_sha,changed});
  for(const name of n.changed_children){
   const path=n.directory?n.directory+"/"+name:name,a=additions.find(x=>x.path===path);
   check("overlay.child."+path,a?(!bm.has(name)&&eq(norm(am.get(name)),{...a,path:name})):(am.get(name)?.type==="tree"&&meta.predicted_nodes.some(x=>x.directory===path&&x.after_sha===am.get(name).sha)),{kind:a?.type??"derived-directory"});
  }
 }
 check("overlay.changed-node-count",meta.predicted_nodes.length===19&&meta.predicted_root===cm.candidate.tree.sha, {count:meta.predicted_nodes.length,root:meta.predicted_root});
 for(const a of additions){
  const resolved=resolve(meta.predicted_root,a.path);
  check("overlay.added."+a.path,resolved.exists&&resolved.entry.sha===a.sha&&resolved.entry.mode===a.mode&&resolved.entry.type===a.type,{sha:a.sha,type:a.type});
 }
 const inv=F.CORE_INVENTORY.value;
 check("overlay.core-inventory",inv.ordinary.length===60&&inv.opaque_aliases.length===1&&inv.subtree_aliases.length===1&&P.members.every(m=>m.opaque?inv.opaque_aliases.some(x=>x.path===m.path&&x.pin.git_blob===m.git_blob):inv.ordinary.some(x=>x.path===m.path&&x.pin.git_blob===m.git_blob)),{ordinary:inv.ordinary.length});
 const sparse=F.CURRENT_WORKFLOW.text.split("          sparse-checkout: |\n")[1].split("          sparse-checkout-cone-mode:")[0].trim().split("\n").map(s=>s.trim().replace(/^\//,""));
 check("checkout.exact-selector",new Set(sparse).size===118&&eq([...sparse].sort(),[...C.paths].sort())&&eq(Object.keys(C.bindings).sort(),[...C.paths].sort()),{paths:sparse.length});
 const pub=new Map(F.ORIGINAL_PUBLICATION.value.files.slice(0,1950).map(x=>[x.path,x]));
 for(const path of C.paths){
  const b=C.bindings[path],r=resolve(meta.predicted_root,path),expected=b.pin??{git_blob:b.git_blob,bytes:b.bytes};
  check("checkout.binding."+path,r.exists&&r.entry.type==="blob"&&r.entry.mode==="100644"&&r.entry.sha===expected.git_blob&&r.entry.size===expected.bytes,{kind:b.kind,sha:r.entry?.sha,size:r.entry?.size});
  if(b.kind==="EXACT_FIXED_PARENT_LEAF"){const p=resolve(P.fixed_parent.tree,path);check("checkout.parent."+path,p.exists&&eq(norm(p.entry),norm(r.entry)),{});}
  if(b.kind==="EXACT_ORIGINAL_SUBTREE_ALIAS_LEAF"){const p=pub.get(path);check("checkout.original."+path,!!p&&p.git_blob_sha===r.entry?.sha&&p.bytes===r.entry?.size,{ordinal:F.ORIGINAL_PUBLICATION.value.files.findIndex(x=>x.path===path)});}
  if(b.kind==="NEW_DIRECT_ALIAS")check("checkout.new."+path,additions.some(a=>a.path===path&&a.sha===r.entry?.sha),{opaque:b.opaque??false});
 }
 const descriptors=[O.runner,...Object.values(O.helpers),...Object.values(O.approvals),O.source.bundle,O.original_intake.plan,O.result_intake.plan,O.artifacts.base.parts_manifest,O.artifacts.delta.parts_manifest,O.artifacts.original_result.outer_manifest,O.artifacts.original_result.directory,{path:O.result_intake.controller_path,bytes:O.result_intake.controller_bytes,sha256:O.result_intake.controller_sha256}];
 const bodies=new Map(Object.values(F).map(x=>[x.pin.git_blob,x]));
 bodies.set(outerParts.pin.git_blob,outerParts);
 for(const d of descriptors){
  const r=resolve(meta.predicted_root,d.path),f=r.exists?bodies.get(r.entry.sha):undefined;
  check("checkout.descriptor."+d.path,C.paths.includes(d.path)&&r.exists&&r.entry.size===d.bytes&&(f?f.pin.sha256===d.sha256:(d.path===O.source.bundle.path&&r.entry.sha==="6bf7dd9b32ef3ec2a2296856a0e46740c8c1a2c3")), {bytes:d.bytes,opaque:!f});
 }
 const parts=[...F.BASE_PARTS_MANIFEST.value.parts.map(p=>({...p,path:O.artifacts.base.parts_manifest.path.replace(/[^/]+$/,"")+p.path})),...F.CROP_PARTS_MANIFEST.value.parts,...outerParts.value.parts];
 for(const p of parts){const r=resolve(meta.predicted_root,p.path);check("checkout.part."+p.path,C.paths.includes(p.path)&&r.exists&&r.entry.size===p.bytes&&(!p.git_blob_sha||p.git_blob_sha===r.entry.sha),{bytes:p.bytes,git_blob:r.entry?.sha});}
 const retainedReceipt=F.CROP_PARTS_MANIFEST.value.original_member_path.replace(/[^/]+$/,"")+"PACK_RECEIPT.json";
 const consumers=new Set([retainedReceipt,P.workflow,O.runner.path.replace(/hosted_prefix_intake.py$/,"plan.json"),...descriptors.map(x=>x.path),...parts.map(x=>x.path)]);
 check("checkout.retained-parent-receipt",F.BASELINE_WORKFLOW.text.includes("/"+retainedReceipt)&&C.paths.includes(retainedReceipt),{path:retainedReceipt,purpose:"Unchanged retained original Crop pack receipt; not a new proof action."});
 check("checkout.complete-consumer-set",consumers.size===118&&eq([...consumers].sort(),[...C.paths].sort()),{count:consumers.size});
 check("checkout.generated-results",C.generated_not_sparse_selected.length===2&&C.generated_not_sparse_selected.every(d=>!C.paths.includes(d.path))&&meta.unflushed.every(x=>!x.exists),{generated:C.generated_not_sparse_selected.map(x=>x.path),unflushed:meta.unflushed.map(x=>({path:x.path,exists:x.exists}))});
 const baselineExpected=[{path:B.runner.path,sha:F.BASELINE_WRAPPER.pin.git_blob},{path:B.workflow_path,sha:F.BASELINE_WORKFLOW.pin.git_blob},{path:B.result_intake.plan.path,sha:F.BASELINE_RESULT_PLAN.pin.git_blob},{path:"research/ci/e8_four_edge_after_crop623_intake01_v1/plan.json",sha:F.BASELINE_OUTER.pin.git_blob},{path:B.result_intake.controller_path,sha:F.UNCHANGED_CURRENT_DF79_INTAKE.pin.git_blob}];
 for(const d of Object.values(B.helpers)){const f=Object.values(F).find(f=>f.pin.sha256===d.sha256&&f.pin.bytes===d.bytes);baselineExpected.push({path:d.path,sha:f?.pin.git_blob});}
 for(const d of baselineExpected){const r=resolve(cm.baseline.tree.sha,d.path);check("baseline.executed."+d.path,!!d.sha&&r.exists&&r.entry.sha===d.sha,{sha:d.sha});}
 check("graft.exact-original-root",meta.graft.exists&&meta.graft.entry.type==="tree"&&meta.graft.entry.sha===P.complete_original_subtree.sha&&F.ORIGINAL_WHOLE_MANIFEST.value.subtree.git_tree===P.complete_original_subtree.sha&&F.ORIGINAL_WHOLE_MANIFEST.value.entry_count===1950,{sha:P.complete_original_subtree.sha,files:1950});
 return{schema:"p196.prefix-clock-crop624.independent-candidate-checkout.v1",check_count:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,checks};
}