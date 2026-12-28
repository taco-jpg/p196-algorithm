function verifyDetachedEvidence(intent,commit,parent,trees,G){
 const checks=[],c=(id,pass)=>{checks.push({id,pass:!!pass});if(!pass)throw Error(id);};
 const normalized=es=>es.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),parentOf=p=>p.split("/").slice(0,-1).join("/");
 c("complete selected commit",commit.tree.sha===intent.tree&&commit.parents.length===1&&commit.parents[0].sha===parent.sha&&parent.tree.sha===intent.parent_tree);
 c("unique complete leaf list",intent.files.length===new Set(intent.files.map(x=>x.path)).size);
 const derived=new Map(),nodes=new Map(intent.nodes.map(n=>[n.path,n]));
 for(const n of [...intent.nodes].sort((a,b)=>b.path.length-a.path.length)){
 const before=n.before_sha?trees[n.before_sha].tree:[],after=trees[n.sha].tree;
 c("fresh complete current tree "+n.path,trees[n.sha].sha===n.sha&&!trees[n.sha].truncated&&G.treeHash(after)===n.sha);
 if(n.before_sha)c("fresh complete parent tree "+n.path,trees[n.before_sha].sha===n.before_sha&&!trees[n.before_sha].truncated&&G.treeHash(before)===n.before_sha);
 c("exact parent entries "+n.path,eq(normalized(before),normalized(n.before_entries)));
 const out=new Map(before.map(e=>[e.path,{path:e.path,mode:e.mode,type:e.type,sha:e.sha}]));
 for(const f of intent.files.filter(f=>parentOf(f.path)===n.path)){const name=f.path.split("/").at(-1);c("new evidence leaf "+f.path,!out.has(name)&&f.mode==="100644"&&f.type==="blob");out.set(name,{path:name,mode:f.mode,type:f.type,sha:f.sha});}
 for(const child of intent.nodes.filter(x=>x.path!==""&&parentOf(x.path)===n.path)){const name=child.path.split("/").at(-1),old=out.get(name);c("exact prior child "+child.path,child.before_sha?old?.sha===child.before_sha&&old.type==="tree":!old);out.set(name,{path:name,type:"tree",mode:"040000",sha:derived.get(child.path)});}
 const values=[...out.values()],sha=G.treeHash(values);derived.set(n.path,sha);
 c("independent complete overlay "+n.path,sha===n.sha&&eq(normalized(values),normalized(after))&&eq(normalized(values),normalized(n.expected_entries)));
 for(const e of before){const p=n.path?n.path+"/"+e.path:e.path,child=nodes.get(p),got=after.find(x=>x.path===e.path);c("unchanged prior entry "+p,!!got&&got.type===e.type&&got.mode===e.mode&&got.sha===(child?derived.get(p):e.sha));}
 }
 c("independently derived root",derived.get("")===commit.tree.sha);
 for(const f of intent.files){let id=commit.tree.sha,leaf;for(const p of f.path.split("/")){leaf=trees[id]?.tree.find(x=>x.path===p);if(!leaf)break;id=leaf.sha;}c("complete final evidence path "+f.path,!!leaf&&leaf.sha===f.sha&&leaf.mode===f.mode&&leaf.type===f.type);}
 c("no unlisted operation",intent.overwrites===0&&intent.deletions===0&&intent.ref_writes===0&&intent.original_requests===0&&intent.opaque_body_reads===0&&intent.runtime_actions===0);
 return {schema:"p196.detached-evidence-canonical-checks.v1",status:"PASS",passed:checks.length,failed:0,checks,commit:commit.sha,tree:commit.tree.sha,sole_parent:parent.sha,additions:intent.files.length,changed_nodes:intent.nodes.length};
}