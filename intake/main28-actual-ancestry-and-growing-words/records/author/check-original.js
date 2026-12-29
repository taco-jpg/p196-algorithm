return function(H,T,I){
const checks=[];function check(id,ok,detail){checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);}
const simple=e=>e?{mode:e.mode,type:e.type,sha:e.sha}:null;
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const cmap=new Map(),trees=new Map();
for(const r of I.commits){check("commit-provider:"+r.sha,eq(H.pin(r.complete_provider_utf8),r.provider_identity));const d=JSON.parse(r.complete_provider_utf8);check("commit-selector:"+r.sha,d.sha===r.sha);cmap.set(r.sha,d);}
for(const r of I.trees){check("tree-provider:"+r.sha,eq(H.pin(r.complete_provider_utf8),r.provider_identity));const d=JSON.parse(r.complete_provider_utf8);check("tree-selector:"+r.sha,d.sha===r.sha&&d.truncated===false);check("raw-tree:"+r.sha,T.tree(d.tree).sha===r.sha);check("unique-tree-entry:"+r.sha,new Set(d.tree.map(e=>e.path)).size===d.tree.length);trees.set(r.sha,d.tree);}
check("fixed-new-commits",I.dag.new_commits.length===16);
for(const n of I.dag.new_commits){const d=cmap.get(n.commit);check("fixed-commit-tree:"+n.commit,d.tree.sha===n.tree);check("ordered-parents:"+n.commit,eq(d.parents.map(p=>p.sha),n.parents));}
check("merge-ordered-parents",eq(cmap.get("04ef3caeddd8faa9e1f9418788a97ca734d1640c").parents.map(p=>p.sha),["cec89ca49ec6e5f1183660f2ff614acec5d8a132","55f14a48b82279b90d1b1f4f664c36aed12638b9"]));
check("fork-accepted-common",cmap.get("d3688f9d14ca30f4c6b7da77b6d4de0770746232").parents[0].sha==="00ec7f3873648767886aeaeea3fc7ccd8bd180ea");
const root0=trees.get(I.dag.base.tree),rootBaseline=new Map(root0.map(e=>[e.path,e]));
for(const d of cmap.values()){const root=trees.get(d.tree.sha);check("complete-root-domain:"+d.sha,root.length===17);for(const e of root){if(![".github","docs","research"].includes(e.path))check("unchanged-root:"+d.sha+":"+e.path,eq(simple(e),simple(rootBaseline.get(e.path))));}}
function get(sha){if(!sha)return[];const e=trees.get(sha);if(!e)throw Error("Unprovided tree "+sha);return e;}
const derived=[],pairs=[],boundaries=[];
function diff(id,path,b,a){
 const before=get(b),after=get(a);pairs.push({transition:id,path,before:b,after:a});
 const bm=new Map(before.map(e=>[e.path,e])),am=new Map(after.map(e=>[e.path,e]));
 for(const key of [...new Set([...bm.keys(),...am.keys()])].sort()){
  const x=bm.get(key),y=am.get(key),p=path?path+"/"+key:key;
  if(eq(simple(x),simple(y))){boundaries.push({transition:id,path:p,entry:simple(x)});continue;}
  if(x?.type==="tree"||y?.type==="tree"){check("no-file-directory-collision:"+id+":"+p,!x||!y||x.type===y.type);diff(id,p,x?.sha||null,y?.sha||null);}
  else{check("ordinary-typed-leaf:"+id+":"+p,(!x||x.type==="blob")&&(!y||y.type==="blob"));derived.push({transition:id,kind:x?(y?"M":"D"):"A",path:p,before:x?{...simple(x),bytes:x.size}:null,after:y?{...simple(y),bytes:y.size}:null});}
 }
}
function rebuild(id,dir,base,ops,inverse){
 const entries=new Map(get(base).map(e=>[e.path,simple(e)])),groups=new Map();
 for(const op of ops){const rel=dir?op.path.slice(dir.length+1):op.path;const name=rel.split("/")[0];if(!groups.has(name))groups.set(name,[]);groups.get(name).push({...op,relative:rel});}
 for(const [name,rows]of groups){
  if(rows[0].relative.includes("/")){check("subtree-group:"+id+":"+dir+"/"+name,rows.every(o=>o.relative.includes("/")));const old=entries.get(name);check("subtree-pretype:"+id+":"+dir+"/"+name,!old||old.type==="tree");const child=rebuild(id,dir?dir+"/"+name:name,old?.sha||null,rows,inverse);if(child.count)entries.set(name,{mode:"040000",type:"tree",sha:child.sha});else entries.delete(name);}
  else{check("single-leaf-operation:"+id+":"+dir+"/"+name,rows.length===1);const op=rows[0],pre=inverse?op.after:op.before,post=inverse?op.before:op.after;check("leaf-preimage:"+id+":"+dir+"/"+name+":"+inverse,eq(entries.get(name)||null,simple(pre)));if(post)entries.set(name,simple(post));else entries.delete(name);}
 }
 const out=[...entries].map(([path,v])=>({path,...v}));return {sha:T.tree(out).sha,count:out.length};
}
const summaries=[];
for(const tr of I.transitions){
 check("transition-before:"+tr.id,cmap.get(tr.before.commit).tree.sha===tr.before.tree);
 check("transition-after:"+tr.id,cmap.get(tr.after.commit).tree.sha===tr.after.tree);
 diff(tr.id,"",tr.before.tree,tr.after.tree);
 const ops=derived.filter(o=>o.transition===tr.id);
 check("forward-complete-root:"+tr.id,rebuild(tr.id,"",tr.before.tree,ops,false).sha===tr.after.tree);
 check("inverse-complete-root:"+tr.id,rebuild(tr.id,"",tr.after.tree,ops,true).sha===tr.before.tree);
 check("observed-diff-exact:"+tr.id,eq([...ops].sort((a,b)=>a.path.localeCompare(b.path)),I.observed_operations.filter(o=>o.transition===tr.id).sort((a,b)=>a.path.localeCompare(b.path))));
 summaries.push({id:tr.id,before:tr.before,after:tr.after,counts:ops.reduce((s,o)=>(s[o.kind]++,s),{A:0,M:0,D:0}),raw_pairs:pairs.filter(p=>p.transition===tr.id).length,unchanged_boundaries:boundaries.filter(b=>b.transition===tr.id).length});
}
const pkey=x=>x.transition+"|"+x.path;
check("all-raw-pairs-count",pairs.length===I.observed_raw_pairs.length);
const observedPair=new Map(I.observed_raw_pairs.map(p=>[pkey(p),p]));
for(const p of pairs){const o=observedPair.get(pkey(p));check("all-raw-pair:"+pkey(p),!!o&&o.before===p.before&&o.after===p.after&&eq(o.before_entries.map(T.normalize),get(p.before).map(T.normalize))&&eq(o.after_entries.map(T.normalize),get(p.after).map(T.normalize)));}
check("all-boundaries-count",boundaries.length===I.observed_unchanged_boundaries.length);
const ob=new Map(I.observed_unchanged_boundaries.map(b=>[pkey(b),b]));
for(const b of boundaries)check("all-boundary:"+pkey(b),eq(b.entry,simple(ob.get(pkey(b))?.entry)));
const net=derived.filter(o=>o.transition==="complete-net");
check("net-924A7M0D",eq(net.reduce((s,o)=>(s[o.kind]++,s),{A:0,M:0,D:0}),{A:924,M:7,D:0}));
check("net-active-native-unchanged",net.every(o=>o.path.startsWith("research/")||o.path.startsWith("docs/")||o.path.startsWith(".github/")));
return {schema:"p196.Main28.fixed-original-merkle-result.v1",input:H.pin(JSON.stringify(I,null,2)+"\n"),checks,summary:{passed:checks.length,failed:0,complete_commit_records:cmap.size,complete_raw_trees:trees.size,transitions:summaries,all_operations:derived.length,all_raw_pairs:pairs.length,all_unchanged_boundaries:boundaries.length},canonical_actual:null,native:null};
};