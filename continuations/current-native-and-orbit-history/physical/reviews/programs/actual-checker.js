return function(H,C,X){
const{eq,pin,typed,tuple,order,normal,tree,resolve}=C,{O,R,BASE,LEAVES,ACTUAL,DIRS,PARENTS}=X,checks=[],failures=[],path_proofs=[],reuse_proofs=[];
const ck=(n,v,d)=>{checks.push({name:n,pass:!!v});if(!v)failures.push({name:n,detail:d});};
const current=ACTUAL.doc,old=new Map(Object.entries(BASE.cache).map(([k,v])=>[k,v.doc.tree])),now=new Map(old),fresh=new Map(DIRS.map(d=>[d.sha,d])),known=new Map(LEAVES.entries.map(e=>[e.path,e]));
ck("fresh actual whole commit provider",pin(H.pin(ACTUAL.raw),ACTUAL.provider_identity)&&current.sha==="72c4b2f0d1f6f8898488598fcf34c2c31b147adb");
ck("actual exact root",current.tree.sha===O.after_tree&&O.after_tree==="f5034bd7ef1413d24d6ad28a96ec111a72ae0ac0");
ck("exact ordered original parents",eq(current.parents.map(x=>x.sha),O.required_ordered_parents)&&eq(O.required_ordered_parents,["b3abd19b1bfc7feceda2fcdf5bc63a598e6e3325","c3d4ef986ac53c248ef01d1e962c71c137eca7af"]));
for(const p of PARENTS)ck("fresh whole parent provider "+p.sha,pin(H.pin(p.raw),p.provider_identity)&&p.doc.sha===p.sha);
ck("fresh accepted parent exacttree",PARENTS[0].doc.tree.sha===O.before_tree&&O.before_tree===BASE.canonical_tree);
ck("fresh original parent exacttree",PARENTS[1].doc.tree.sha===R.original_head_tree);
ck("260 unique fresh changed dirs",DIRS.length===260&&fresh.size===260&&O.raw_pairs.length===260);
for(const p of O.raw_pairs){const f=fresh.get(p.after);ck("fresh provider identity "+p.path,f&&pin(H.pin(f.raw),f.provider_identity)&&f.doc.sha===p.after&&f.doc.truncated===false);ck("fresh complete raw after "+p.path,f&&tree(f.doc.tree)===p.after&&eq(normal(f.doc.tree),normal(p.after_entries)));ck("exact full raw preimage "+p.path,p.before?old.has(p.before)&&tree(p.before_entries)===p.before&&eq(normal(old.get(p.before)),normal(p.before_entries)):p.before_entries.length===0);now.set(p.after,f.doc.tree);}
ck("649 unique operations648A1M0D",O.operations.length===649&&new Set(O.operations.map(o=>o.path)).size===649&&eq(["ADD","MODIFY","DELETE"].map(k=>O.operations.filter(o=>o.kind===k).length),[648,1,0]));
const dirname=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",basename=p=>p.slice(p.lastIndexOf("/")+1),boundaries=[];
for(const p of O.raw_pairs){
 const m=new Map(p.before_entries.map(e=>[e.path,e]));
 for(const q of O.raw_pairs.filter(q=>q.path!==p.path&&dirname(q.path)===p.path)){const n=basename(q.path),v=m.get(n)||null;ck("exact child preimage "+q.path,q.before?v?.type==="tree"&&v.sha===q.before:v===null);m.set(n,{path:n,mode:"040000",type:"tree",sha:q.after});}
 for(const o of O.operations.filter(o=>dirname(o.path)===p.path)){const n=basename(o.path);ck("exact direct leaf preimage "+o.path,typed(m.get(n)||null,o.before));if(o.after)m.set(n,{path:n,mode:o.after.mode,type:"blob",sha:o.after.git_blob,size:o.after.bytes});else m.delete(n);}
 ck("only declared raw mutations "+p.path,eq(normal([...m.values()]),normal(p.after_entries)));
 for(const b of p.before_entries){const a=p.after_entries.find(e=>e.path===b.path);if(a&&typed(a,b))boundaries.push({path:p.path?p.path+"/"+b.path:b.path,entry:{path:b.path,...tuple(b)}});}
}

ck("188 exact unchanged boundary set",boundaries.length===188&&eq(order(boundaries),order(O.unchanged_boundaries.map(b=>({path:b.path,entry:{path:b.entry.path,...tuple(b.entry)}})))));
for(const b of O.unchanged_boundaries)ck("rooted unchanged boundary "+b.path,typed(resolve(old,O.before_tree,b.path),b.entry)&&typed(resolve(now,O.after_tree,b.path),b.entry));
for(const o of O.operations){const a=resolve(now,O.after_tree,o.path),b=resolve(old,O.before_tree,o.path);ck("rooted whole typed leaf "+o.path,typed(a,o.after)&&typed(b,o.before));path_proofs.push({path:o.path,kind:o.kind,before:tuple(b),after:tuple(a)});}
for(const r of O.existing_reuses){let a=resolve(now,O.after_tree,r.path),b=resolve(old,O.before_tree,r.path),reuse="full raw traversal";if(a?.unresolved||b?.unresolved){a=known.get(r.path);b=a;reuse="exact accepted prior typed path joined by unchanged rooted subtree boundary";}ck("exact existing reuse "+r.path,typed(a,{...r.identity,mode:r.mode})&&typed(b,{...r.identity,mode:r.mode})&&!O.operations.some(o=>o.path===r.path));reuse_proofs.push({path:r.path,identity:r.identity,proof:reuse,actual:tuple(a)});}
ck("68 existing reuses",O.existing_reuses.length===68&&reuse_proofs.length===68);
const root=O.raw_pairs.find(p=>p.path===""),n=root.before_entries.filter(e=>e.path!=="research");
ck("12 nonresearch roots literal",n.length===12&&n.every(b=>typed(b,root.after_entries.find(a=>a.path===b.path))));
ck("research-only operation domain",O.operations.every(o=>o.path.startsWith(R.subject_root+"/"))&&O.operations.filter(o=>o.kind==="MODIFY").every(o=>o.path===R.subject_root+"/README.md"));
const invOps=O.operations.slice().reverse().map(o=>({path:o.path,kind:o.kind==="ADD"?"DELETE":o.kind==="DELETE"?"ADD":"MODIFY",before:o.after,after:o.before}));
ck("complete operation inverse",eq(invOps,O.inverse.operations));
ck("complete raw inverse",eq(O.inverse.raw_pairs,O.raw_pairs.slice().reverse().map(p=>({path:p.path,before:p.after,after:p.before,before_entries:p.after_entries,after_entries:p.before_entries}))));
ck("actual inverse restored acceptedroot",O.inverse.restores_tree===BASE.canonical_tree&&tree(root.before_entries)===BASE.canonical_tree&&tree(root.after_entries)===current.tree.sha);
ck("derived41164plus648",O.derived_counts.base_files===41164&&O.derived_counts.after_files===41812&&O.derived_counts.after_files===O.derived_counts.base_files+648&&O.derived_counts.fresh_whole_repository_census===false);
ck("exact added andnetbytes",O.derived_counts.total_added_bytes===O.operations.filter(o=>o.kind==="ADD").reduce((s,o)=>s+o.after.bytes,0)&&O.derived_counts.net_bytes===O.operations.reduce((s,o)=>s+(o.after?.bytes||0)-(o.before?.bytes||0),0));
return{schema:"p196.Main35.independent-actual-checks.v1",checks,failures,total:checks.length,passed:checks.length-failures.length,path_proofs,reuse_proofs,fresh_commit_providers:3,fresh_raw_directories:DIRS.length,actual_commit:current.sha,actual_tree:current.tree.sha,ordered_parents:current.parents.map(x=>x.sha),native:false,ref_mutation:false};
};