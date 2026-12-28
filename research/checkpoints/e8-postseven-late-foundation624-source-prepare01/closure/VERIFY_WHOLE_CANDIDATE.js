(function verifyWhole(V,H,G){
const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(name,pass,detail={})=>checks.push({name,pass:!!pass,detail}),I=V.intent;
ck("fixed.parent",V.fixed_parent.sha===I.parent&&V.fixed_parent.tree.sha===I.parent_tree);
ck("candidate.sole_parent",V.candidate.parents.length===1&&V.candidate.parents[0].sha===I.parent);
ck("candidate.tree",V.candidate.tree.sha===I.predicted.tree);
ck("overlay.counts",I.edits.filter(e=>e.type==="blob").length===92&&I.edits.filter(e=>e.type==="tree").length===1&&I.predicted.nodes.length===28);
for(const n of I.predicted.nodes){
const got=V.fresh_candidate_nodes.find(x=>x.path===n.path),actual=got.tree.tree.map(({path,mode,type,sha})=>({path,mode,type,sha}));
ck("node."+n.path+".complete",!got.tree.truncated&&got.tree.sha===n.new_tree&&G.treeHash(got.tree.tree)===n.new_tree&&eq(actual,n.complete_entries));
const old=V.parent_nodes.find(x=>x.path===n.path)?.tree;const pre=n.path?n.path+"/":"";
const changed=new Set(I.edits.filter(e=>e.path.startsWith(pre)).map(e=>e.path.slice(pre.length).split("/")[0]));
if(old){ck("node."+n.path+".parent",old.sha===n.old_tree&&!old.truncated&&G.treeHash(old.tree)===n.old_tree);for(const entry of old.tree){
const newEntry=actual.find(x=>x.path===entry.path);ck("inherited."+n.path+"/"+entry.path,!!newEntry&&(changed.has(entry.path)?entry.type==="tree"&&newEntry.type==="tree":eq(newEntry,{path:entry.path,mode:entry.mode,type:entry.type,sha:entry.sha})));
}}
const priorNames=new Set(old?old.tree.map(x=>x.path):[]);for(const e of actual)ck("listed."+n.path+"/"+e.path,priorNames.has(e.path)||changed.has(e.path));
}
for(const e of I.edits){const r=V.all_addition_paths.find(x=>x.path===e.path);ck("addition."+e.path,!!r&&!r.missing&&r.entry.sha===e.sha&&r.entry.mode===e.mode&&r.entry.type===e.type);}
ck("checkout.count",V.checkout_expected.length===124&&V.checkout_resolved.length===124&&new Set(V.checkout_expected.map(x=>x.path)).size===124);
for(const e of V.checkout_expected){const r=V.checkout_resolved.find(x=>x.path===e.path);ck("checkout."+e.path,!!r&&!r.missing&&r.entry.type==="blob"&&r.entry.mode==="100644"&&r.entry.sha===e.git_blob&&r.entry.size===e.bytes);}
for(const b of V.complete_ordinary_readbacks)ck("body."+b.expected.git_blob,b.complete_text&&eq(b.expected,b.actual));
ck("ordinary.body_count",V.complete_ordinary_readbacks.length===92);
const graft=I.edits.find(x=>x.type==="tree");ck("graft.exact",graft.path===V.actual_original_graft.path&&graft.sha===V.actual_original_graft.tree&&V.actual_original_graft.files===151);
ck("actions.none",Object.values(V.actions).every(x=>x===0));
return {schema:"e8-postseven-late-complete-candidate-verification-result-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_CONTROL_CANDIDATE_ONLY":"BLOCKED",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,candidate:V.candidate.sha,tree:V.candidate.tree.sha,parent:I.parent,ordinary_additions:92,exact_original_tree_grafts:1,original_graft_files:151,fresh_complete_nodes:28,runtime_paths:124,whole_ordinary_payloads:92};
})