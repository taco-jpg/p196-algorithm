function verifyCompatible627Canonical(base,actual,runtime,G){
 const rows=[],check=(id,ok)=>rows.push({id,pass:!!ok}),norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const cur=new Map(actual.changed_nodes.map(n=>[n.path,n.sha])),nodes=actual.metadata_nodes,adds=base.additions;
 const expectedDirs=new Set([""]);for(const a of adds){const p=a.path.split("/");p.pop();while(p.length){expectedDirs.add(p.join("/"));p.pop();}}
 check("candidate_identity",actual.candidate_commit.sha===actual.candidate&&actual.candidate_commit.tree.sha===actual.tree);
 check("sole_parent",actual.candidate_commit.parents.length===1&&actual.candidate_commit.parents[0].sha===base.parent.commit);
 check("parent_identity",base.parent_commit.sha===base.parent.commit&&base.parent_commit.tree.sha===base.parent.tree);
 check("changed_directories",same([...cur.keys()].sort(),[...expectedDirs].sort()));
 check("root_binding",cur.get("")===actual.tree);
 for(const [sha,n]of Object.entries(base.parent_nodes)){check("base."+sha+".complete",n.sha===sha&&n.truncated===false);check("base."+sha+".hash",G.treeHash(n.tree)===sha);}
 for(const [sha,n]of Object.entries(nodes)){check("current."+sha+".complete",n.sha===sha&&n.truncated===false);check("current."+sha+".hash",G.treeHash(n.tree)===sha);check("current."+sha+".unique",new Set(n.tree.map(x=>x.path)).size===n.tree.length);}
 function resolve(root,path,map){let n=map[root],prefix="";if(!n)throw Error("Missing root metadata");const seg=path.split("/");for(let i=0;i<seg.length;i++){const e=n.tree.find(x=>x.path===seg[i]);if(!e)return null;if(i===seg.length-1)return e;if(e.type!=="tree")throw Error("Non-directory prefix "+path);n=map[e.sha];if(!n)throw Error("Missing complete node "+e.sha+" "+prefix);prefix+=(prefix?"/":"")+seg[i];}return null;}
 const all={...base.parent_nodes,...nodes};
 for(const path of expectedDirs){
  const sha=cur.get(path),now=nodes[sha];if(!now){check("directory."+path+".available",false);continue;}
  let old;if(path==="")old=base.parent_nodes[base.parent.tree];else{const e=resolve(base.parent.tree,path,base.parent_nodes);old=e?base.parent_nodes[e.sha]:null;}
  const expected=(old?.tree??[]).map(norm),direct=adds.filter(a=>a.path.slice(0,Math.max(0,a.path.lastIndexOf("/")))===path);
  for(const a of direct){const leaf=a.path.slice(a.path.lastIndexOf("/")+1);check("addition."+a.path+".no_overwrite",!expected.some(e=>e.path===leaf));expected.push({path:leaf,mode:a.mode,type:a.type,sha:a.sha});}
  for(const [child,newSha]of cur){if(child===""||child.slice(0,Math.max(0,child.lastIndexOf("/")))!==path)continue;const name=child.slice(child.lastIndexOf("/")+1),at=expected.findIndex(x=>x.path===name);if(at<0)expected.push({path:name,mode:"040000",type:"tree",sha:newSha});else{check("directory."+child+".same_type",expected[at].type==="tree"&&expected[at].mode==="040000");expected[at]={...expected[at],sha:newSha};}}
  check("directory."+path+".canonical_expected",G.treeHash(expected)===sha);
  check("directory."+path+".entries_exact",same(expected.map(norm).sort((a,b)=>a.path.localeCompare(b.path)),now.tree.map(norm).sort((a,b)=>a.path.localeCompare(b.path))));
  for(const e of old?.tree??[]){const child=path?path+"/"+e.path:e.path;if(cur.has(child))continue;check("preserved."+child,now.tree.some(n=>same(norm(n),norm(e))));}
 }
 for(const a of adds){const e=resolve(actual.tree,a.path,all);check("added."+a.path,!!e&&e.sha===a.sha&&e.type===a.type&&e.mode===a.mode);if(a.bytes!==undefined)check("added_bytes."+a.path,e?.size===a.bytes);}
 check("runtime181",runtime.leaves.length===181);
 for(const l of runtime.leaves){const e=resolve(actual.tree,l.path,all);check("runtime."+l.path+".identity",!!e&&e.sha===l.pin.git_blob);check("runtime."+l.path+".mode_type",!!e&&e.mode===l.mode&&e.type===l.type);check("runtime."+l.path+".bytes",e?.size===l.pin.bytes);}
 check("ordinary_additions_only",adds.every(a=>a.type==="blob"&&a.mode==="100644"&&!a.opaque));
 check("all_actions_zero",Object.values(actual.author_actions).every(x=>x===0));
 check("actual627_null",actual.actual627===null);
 return{schema:"p196.e8-upper-seventh627-complete-canonical-physical-checks.v1",status:rows.every(x=>x.pass)?"PASS_FULL_ADDITIVE_CANDIDATE_AND181_RUNTIME_PATHS":"FAIL",candidate:actual.candidate,tree:actual.tree,parent:base.parent,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,additions:adds.length,changed_nodes:cur.size,runtime_paths:runtime.leaves.length,opaque_runtime_leaves:runtime.leaves.filter(x=>x.opaque).length,checks:rows,actual627:null};
}