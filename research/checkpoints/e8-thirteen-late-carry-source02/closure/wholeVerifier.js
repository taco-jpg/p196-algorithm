(function verifyQ13Source02Tree(B,G,H){
 const plan=JSON.parse(B.plan),parent=JSON.parse(B.parent),actual=JSON.parse(B.observed),commit=JSON.parse(B.commit),checks=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),check=(name,v,detail)=>checks.push({name,status:v?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
 const clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),byPath=new Map(actual.nodes.map(x=>[x.path,x.metadata]));
 check("exact parent commit metadata",parent.commit.sha===plan.parent.commit&&parent.commit.tree.sha===plan.parent.tree);
 check("candidate commit sole fixed parent",commit.parents.length===1&&commit.parents[0].sha===plan.parent.commit);
 check("candidate exact tree",commit.tree.sha===plan.candidate_tree);
 check("exact complete changed-node count",actual.nodes.length===plan.nodes.length);
 for(const n of plan.nodes){const got=byPath.get(n.path);check("actual full tree "+n.path,!!got&&Array.isArray(got.tree)&&got.truncated!==true);if(!got||!got.tree)continue;check("actual canonical tree "+n.path,G.treeHash(got.tree)===n.after);check("predicted canonical tree "+n.path,G.treeHash(n.entries)===n.after);check("all exact direct entries "+n.path,eq(got.tree.map(clean).sort((a,b)=>a.path.localeCompare(b.path)),n.entries.map(clean).sort((a,b)=>a.path.localeCompare(b.path))));check("no duplicate paths "+n.path,new Set(got.tree.map(e=>e.path)).size===got.tree.length);
 if(n.before){const old=n.path===""?parent.root:n.path==="research"?parent.research:parent.checkpoints;check("full parent identity "+n.path,G.treeHash(old.tree)===n.before);for(const e of old.tree){const curr=got.tree.find(x=>x.path===e.path);check("preserved parent entry "+n.path+"/"+e.path,!!curr&&(e.path===n.changed_child?curr.mode===e.mode&&curr.type===e.type:eq(clean(curr),clean(e))));}check("only planned direct-entry delta "+n.path,got.tree.length===old.tree.length+(n.path==="research/checkpoints"?1:0));}}
 const base=plan.files[0].path.slice(0,plan.files[0].path.lastIndexOf("/"));
 check("all candidate paths unique",new Set(plan.files.map(f=>f.path)).size===plan.files.length);
 check("exact52 additions",plan.files.length===52&&plan.additions===52&&plan.overwrites===0&&plan.deletions===0);
 for(const f of plan.files){const parts=f.path.split("/");let prefix="",root=byPath.get(""),entry;for(let i=0;i<parts.length;i++){entry=root.tree.find(e=>e.path===parts[i]);check("physical path component "+f.path+" @ "+prefix,!!entry);if(!entry)break;if(i<parts.length-1){prefix=prefix?prefix+"/"+parts[i]:parts[i];root=byPath.get(prefix);check("physical exact subtree "+prefix,entry.type==="tree"&&root&&G.treeHash(root.tree)===entry.sha);if(!root)break;}}
 check("physical exact leaf "+f.path,entry&&entry.type===f.type&&entry.mode===f.mode&&entry.sha===f.pin.git_blob&&entry.size===f.pin.bytes);
 if(B.bodies&&Object.prototype.hasOwnProperty.call(B.bodies,f.role))check("physical full body identity "+f.role,eq(G.textPin(B.bodies[f.role]),f.pin));}
 check("source leaf current metadata",plan.files.some(f=>f.role==="source"&&f.pin.git_blob===JSON.parse(B.packet).source.git_blob));
 check("packet physical binding",plan.files.some(f=>f.role==="packet"&&eq(f.pin,G.textPin(B.packet))));
 return{schema:"p196.e8-thirteen-late-carry-source02.canonical-physical-checks.v1",status:checks.every(c=>c.status==="PASS")?"PASS":"FAIL",candidate:commit.sha,tree:commit.tree.sha,parent:plan.parent,passed:checks.filter(c=>c.status==="PASS").length,failed:checks.filter(c=>c.status==="FAIL").length,checks,additions:plan.additions,nodes:plan.nodes.length,ref_actions:0};
})
