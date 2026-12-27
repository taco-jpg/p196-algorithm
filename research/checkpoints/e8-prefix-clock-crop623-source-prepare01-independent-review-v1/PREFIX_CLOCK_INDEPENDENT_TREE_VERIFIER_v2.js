function prefixClockTreeChecks(B, trees, metadata, baselines, aliases, core) {
 const H=eval(load("peer4_HSource")),G=eval(load("peer4_GSource")),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),checks=[];
 const check=(id,ok,detail={})=>checks.push({id,pass:!!ok,...detail});
 const entry=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})});
 const entries=es=>es.map(entry).sort((a,b)=>a.path.localeCompare(b.path));
 const parent="81fd1d35030d3edaf562522858c46c5f94cb09a2",candidate="f24a3f523b6a1901cece5fbaf6f14a7af8822a46";
 function resolve(root,path){let sha=root;const chain=[];if(path==="")return{entry:{sha:root,type:"tree",mode:"040000",path:""},chain};for(const part of path.split("/")){const t=trees[sha];if(!t)throw Error("Need complete tree "+sha+" for "+path);const e=t.tree.find(x=>x.path===part);if(!e)return null;chain.push({sha,component:part,entry:e});sha=e.sha;}return{entry:chain[chain.length-1].entry,chain};}
 const manifest=B["f12219400f7a774e611a68871e7b9b6f01d3ac03"].value,adds=manifest.payloads.filter(x=>x.placement==="CANDIDATE");
 const rt=B["759a342ef1a57ebc83a6bc4f2453b71aad9ee7e4"].value;
 check("candidate.parent",metadata.fbfb3eba295b495c941e011e16ef4501c9ed8eb0.parents.length===1&&metadata.fbfb3eba295b495c941e011e16ef4501c9ed8eb0.parents[0].sha==="eb7b93185aa170ed48f7065ffd1692d28f2cf35e");
 check("candidate.tree",metadata.fbfb3eba295b495c941e011e16ef4501c9ed8eb0.tree.sha===candidate);
 check("parent.tree",metadata.eb7b93185aa170ed48f7065ffd1692d28f2cf35e.tree.sha===parent);
 for(const [id,t] of Object.entries(trees)){check("canonical."+id,t.sha===id&&!t.truncated&&G.treeHash(t.tree)===id);check("canonical.unique."+id,new Set(t.tree.map(x=>x.path)).size===t.tree.length);}
 check("additions62",adds.length===62&&new Set(adds.map(x=>x.path)).size===62);
 const dirs=new Set([""]);for(const a of adds){const ps=a.path.split("/");for(let i=1;i<ps.length;i++)dirs.add(ps.slice(0,i).join("/"));}
 const built={},nodeProof=[];
 for(const path of [...dirs].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length)){
  const prev=resolve(parent,path),old=prev?trees[prev.entry.sha].tree:[],next=old.map(entry),direct=adds.filter(x=>x.path.slice(0,x.path.lastIndexOf("/"))===path);
  for(const a of direct){check("add_absent."+a.path,!next.some(e=>e.path===a.path.split("/").at(-1)));next.push({path:a.path.split("/").at(-1),mode:"100644",type:"blob",sha:a.git_blob,size:a.bytes});}
  for(const d of dirs){if(d!==""&&d.slice(0,d.lastIndexOf("/")<0?0:d.lastIndexOf("/"))===path&&d!==path){const name=d.split("/").at(-1),p=next.findIndex(e=>e.path===name);const e={path:name,mode:"040000",type:"tree",sha:built[d]};if(!e.sha)throw Error("Unbuilt "+d);if(p<0)next.push(e);else next[p]=e;}}
  const hash=G.treeHash(next),actual=resolve(candidate,path);built[path]=hash;
  check("node.actual."+path,actual?.entry.sha===hash);
  check("node.full_entries."+path,!!actual&&eq(entries(next),entries(trees[actual.entry.sha].tree)));
  nodeProof.push({path,old_sha:prev?.entry.sha??null,new_sha:hash,old_entries:old.map(entry),new_entries:next,actual_entries:actual?trees[actual.entry.sha].tree.map(entry):null});
 }
 check("nodes27",dirs.size===27);check("whole.predicted_root",built[""]===candidate);
 const leaves=[];
 for(const a of adds){const r=resolve(candidate,a.path);check("candidate.leaf."+a.path,!!r&&r.entry.sha===a.git_blob&&r.entry.mode==="100644"&&r.entry.type==="blob"&&r.entry.size===a.bytes);leaves.push({path:a.path,...r.entry});}
 const sparse=core.workflow.text.split("          sparse-checkout: |\n")[1].split("\n").filter((line,i,arr)=>{const stop=arr.findIndex(x=>x&&!x.startsWith("            "));return stop<0||i<stop;}).map(x=>x.trim()).filter(Boolean);
 check("checkout.sparse117",sparse.length===117&&new Set(sparse).size===117);
 check("checkout.root_anchored",sparse.every(x=>x.startsWith("/")&&!/[*!?]/.test(x))&&core.workflow.text.includes("sparse-checkout-cone-mode: false"));
 check("checkout.exact_selected",eq(sparse.map(x=>x.slice(1)).sort(),[...rt.selected_paths].sort()));
 const runtime=[];
 for(const path of rt.selected_paths){const r=resolve(candidate,path);check("runtime.path."+path,!!r&&r.entry.type==="blob"&&r.entry.mode==="100644");if(r)runtime.push({path,...r.entry,chain:r.chain});}
 check("checkout.inherited85",rt.inherited_bindings.length===85);
 check("checkout.new32",rt.selected_paths.filter(p=>!rt.inherited_bindings.some(x=>x.path===p)).length===32);
 for(const x of rt.inherited_bindings){
  const old=resolve(parent,x.path),cur=resolve(candidate,x.path);
  check("inherited."+x.path,!!old&&!!cur&&old.entry.sha===x.git_blob&&cur.entry.sha===x.git_blob&&cur.entry.size===x.bytes);
  if(x.opaque)check("opaque.no_body."+x.path,!B[x.git_blob]);
  else check("ordinary.fullbody."+x.path,!!B[x.git_blob]&&B[x.git_blob].pin.sha256===x.sha256&&B[x.git_blob].pin.bytes===x.bytes);
 }
 check("opaque71",rt.inherited_bindings.filter(x=>x.opaque).length===71);
 check("parts70",rt.inherited_bindings.filter(x=>x.opaque&&/part-\d+\.bin$/.test(x.path)).length===70);
 for(const x of aliases)check("maintenance.exact_alias."+x.path,x.original.entry.sha===x.git_blob&&resolve(candidate,x.path)?.entry.sha===x.git_blob);
 const expect={primary_driver:"916065fb77a07bd404bf1322633cb82c66add68a",primary_workflow:"8e902bffe53f99211513e2f64521bfb46928a8c5",primary_outer:"e382c7da29dea5824ec7bcfb521b6e2b890f74a7",primary_static:"184b419ef316fbd4964b486b5c6e6f2c69f31fd8",primary_proof:"a26ade9303b061285f3056e361ecfa2ec5ea2a2d",primary_descriptor:"7079d1836b296ef6e8d5ef30603411897bfecd94",donor_driver:"fb3092779085a88ce7ef7daa520fd5418bd61e69"};
 for(const [k,id]of Object.entries(expect))check("executed.binding."+k,baselines[k].entry.sha===id&&baselines[k].entry.size===B[id].pin.bytes);
 const saved=B["0dcd83342347f299c02d4bd369450843771fb0a1"].value;
 for(const [key,id,run]of [["primary_successful_run","51fbee8e52f5b3127d07bbf5ea239690d7814013",52163452257],["crop_input_donor_successful_run","8c33c606156c032405675c036d4e89b6eb29e001",52153328785]]){
  const r=saved[key];check("executed.saved_terminal."+key,r.id===run&&r.head_sha===id&&r.conclusion==="success"&&r.status==="completed"&&r.run_attempt===1);
  check("executed.fresh_commit."+key,metadata[id].sha===id&&metadata[id].tree.sha===r.head_commit.tree_id);
 }
 return{schema:"e8-prefix-clock-independent-whole-tree-checks-v1",candidate:"fbfb3eba295b495c941e011e16ef4501c9ed8eb0",tree:candidate,parent:"eb7b93185aa170ed48f7065ffd1692d28f2cf35e",nodes:nodeProof,leaves,runtime,baseline_bindings:baselines,check_count:checks.length,checks,failures:checks.filter(x=>!x.pass),opaque_body_reads:0,local_source_identity_requests:0,original_requests:0,runtime_actions:0,ref_actions:0};
}
