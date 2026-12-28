(function verifyWhole(input,treeHash,objectHash,utf8){
 const checks=[],check=(name,ok,details={})=>{checks.push({name,pass:!!ok,...details});if(!ok)throw Error(name);};
 const clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const p=input.prediction,c=input.candidate,old=input.parent_nodes,now=input.current_nodes;
 check("exact fixed parent",input.fixed_parent.sha===p.parent.commit&&input.fixed_parent.tree.sha===p.parent.tree);
 check("exact sole candidate parent",c.parents.length===1&&c.parents[0].sha===p.parent.commit);
 check("candidate tree",c.tree.sha===p.root_tree);
 if(input.verified_raw_commit)check("full canonical commit payload",objectHash("commit",utf8(input.verified_raw_commit.text))===c.sha);
 check("four complete changed directories",p.nodes.length===4&&now.length===4&&old.length===3);
 const at=Object.fromEntries(now.map(n=>[n.sha,n]));
 for(const n of old){check("old complete canonical "+n.sha,!n.truncated&&treeHash(n.tree)===n.sha);}
 for(const n of p.nodes){
  const r=at[n.sha];check("new complete canonical "+n.path,!!r&&!r.truncated&&r.sha===n.sha&&treeHash(r.tree)===n.sha);
  check("complete immediate count "+n.path,r.tree.length===n.entries.length);
  for(const e of n.entries){const actual=r.tree.find(a=>a.path===e.path);check("exact immediate entry "+n.path+"/"+e.path,!!actual&&same(clean(actual),clean(e)));}
 }
 const cp=p.nodes.find(n=>n.path==="research/checkpoints"),res=p.nodes.find(n=>n.path==="research"),root=p.nodes.find(n=>n.path===""),unit=p.nodes.find(n=>n.path===p.additions[0].path.split("/").slice(0,-1).join("/"));
 for(const pair of [[old[0],root,"research"],[old[1],res,"checkpoints"],[old[2],cp,unit.path.split("/").pop()]]){
  const[o,n,changed]=pair,actual=at[n.sha].tree;
  for(const e of o.tree){const next=actual.find(x=>x.path===e.path);check("preserved old "+n.path+"/"+e.path,!!next&&(e.path===changed?e.type==="tree"&&next.type==="tree"&&next.mode===e.mode:same(clean(e),clean(next))));}
 }
 check("unit was absent",!old[2].tree.some(e=>e.path===unit.path.split("/").pop()));
 check("exact one checkpoint child added",at[cp.sha].tree.length===old[2].tree.length+1);
 check("no other ancestor additions",at[root.sha].tree.length===old[0].tree.length&&at[res.sha].tree.length===old[1].tree.length);
 check("no overwritten/deleted leaf",p.overwrite_count===0&&p.deletion_count===0);
 check("39 ordinary additions",p.additions.length===39&&at[unit.sha].tree.length===39);
 const unique=new Set();
 for(const f of p.additions){
  check("unique new path "+f.path,!unique.has(f.path));unique.add(f.path);
  const leaf=at[unit.sha].tree.find(x=>x.path===f.filename),b=input.ordinary_readbacks.find(x=>x.path===f.path);
  check("physical ordinary leaf "+f.path,!!leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===f.git_blob&&leaf.size===f.bytes);
  check("full ordinary identity "+f.path,!!b&&b.git_blob===f.git_blob&&b.sha256===f.sha256&&b.bytes===f.bytes&&b.full_text_readback_verified===true);
 }
 check("packet physical",p.additions.some(f=>f.filename==="PACKET.json"&&f.git_blob===input.packet.git_blob));
 return{schema:"p196.e8-phase-eight-two-prefix-crop37.whole-checks.v1",status:"PASS_COMPLETE_ADDITIVE_SOURCE_TREE",candidate:c.sha,tree:c.tree.sha,sole_parent:p.parent.commit,check_count:checks.length,failed:0,checks,new_ordinary_files:p.additions.length,changed_directories:4,overwrites:0,deletions:0,opaque_body_reads:0,ref_actions:0,runtime_actions:0};
})

