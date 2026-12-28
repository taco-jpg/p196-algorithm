return function buildOverlay(H,U,load){
 const checks=[];function need(ok,label,details){checks.push({label,ok:!!ok,details});if(!ok)throw new Error(label);}
 const prefix="research/automata/actual196-folded-dfa/";
 const flat=load("main21-22:canonical-project-flat"),ops=load("main21-22:operations");
 const canon=U.canonical, fields=x=>({mode:x.mode,git_blob:x.git_blob,bytes:x.bytes});
 function project(files){
   const dirs=new Map([["",new Map()]]);
   for(const f of files){
     const seg=f.path.split("/");need(seg.every(x=>x&&x!=="."&&x!==".."),"safe project path "+f.path);
     for(let i=0;i<seg.length-1;i++){const p=seg.slice(0,i).join("/"),d=seg.slice(0,i+1).join("/");if(!dirs.has(d))dirs.set(d,new Map());const old=dirs.get(p).get(seg[i]);need(!old||old.type==="tree","no path conflict "+d);dirs.get(p).set(seg[i],{path:seg[i],mode:"040000",type:"tree",directory:d});}
     const parent=seg.slice(0,-1).join("/"),name=seg.at(-1);need(!dirs.get(parent).has(name),"unique project leaf "+f.path);dirs.get(parent).set(name,{path:name,mode:f.mode,type:"blob",sha:f.git_blob});
   }
   const out=new Map();
   for(const path of [...dirs.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.localeCompare(a))){
     const entries=[...dirs.get(path).values()].map(e=>e.type==="tree"?{path:e.path,mode:e.mode,type:e.type,sha:out.get(e.directory).git_tree}:e).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
     out.set(path,{path,entries,...U.treeHash(entries)});
   }
   return out;
 }
 const beforeMap=new Map(flat.map(f=>[f.path,fields(f)]));need(beforeMap.size===1623,"exact current project leaf count");
 const afterMap=new Map(beforeMap);need(ops.length===75,"exact operation count");
 for(const o of ops){
   need(o.path.startsWith(prefix),"operation stays in selected research subject "+o.path);
   const rel=o.path.slice(prefix.length),old=afterMap.get(rel)||null;
   need(o.operation==="ADD"?old===null:canon(old)===canon(fields(o.before)),"complete current preimage "+o.path);
   need(o.operation==="ADD"||o.operation==="MODIFY","no deletion "+o.path);
   need(o.after.mode==="100644"||o.after.mode==="100755","regular leaf mode "+o.path);
   afterMap.set(rel,fields(o.after));
 }
 need(afterMap.size===1696,"exact prospective project leaf count");
 const beforeDirs=project([...beforeMap].map(([path,t])=>({path,...t})));
 const afterDirs=project([...afterMap].map(([path,t])=>({path,...t})));
 for(const old of load("main21-22:canonical-project-raw-proof"))need(beforeDirs.get(old.path)?.git_tree===old.expected,"current project raw identity "+old.path);
 need(beforeDirs.size===143,"complete current project raw directory census");
 const inverseMap=new Map(afterMap);
 const inverse_operations=[...ops].reverse().map(o=>({operation:o.operation==="ADD"?"DELETE":"MODIFY",path:o.path,before:o.after,after:o.before}));
 for(const o of inverse_operations){const rel=o.path.slice(prefix.length);need(canon(inverseMap.get(rel))===canon(fields(o.before)),"inverse preimage "+o.path);if(o.after===null)inverseMap.delete(rel);else inverseMap.set(rel,fields(o.after));}
 need(canon([...inverseMap].sort())===canon([...beforeMap].sort()),"all project inverse leaf tuples exact");
 need(project([...inverseMap].map(([path,t])=>({path,...t}))).get("").git_tree===beforeDirs.get("").git_tree,"project inverse root exact");
 const pairs=[];
 for(const [path,after] of afterDirs){const before=beforeDirs.get(path)||null;if(before?.git_tree!==after.git_tree)pairs.push({path:"research/automata/actual196-folded-dfa"+(path?"/"+path:""),before:before?{git_tree:before.git_tree,raw_bytes:before.raw_bytes,entries:before.entries}:null,after:{git_tree:after.git_tree,raw_bytes:after.raw_bytes,entries:after.entries}});}
 const root=load("main21-22:root:canonical-base"),research=load("main21-22:tree:"+root.value.tree.find(e=>e.path==="research").sha),automata=load("main21-22:tree:"+research.value.tree.find(e=>e.path==="automata").sha);
 let child=afterDirs.get("").git_tree;
 for(const step of [{path:"research/automata",provider:automata,name:"actual196-folded-dfa",old:beforeDirs.get("").git_tree},{path:"research",provider:research,name:"automata",old:automata.value.sha},{path:"",provider:root,name:"research",old:research.value.sha}]){
   const entries=step.provider.value.tree.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}));
   const before={git_tree:step.provider.value.sha,raw_bytes:U.treeHash(entries).raw_bytes,entries};
   need(U.treeHash(entries).git_tree===before.git_tree,"complete ancestor raw hash "+step.path);
   need(entries.find(e=>e.path===step.name)?.sha===step.old,"ancestor child preimage "+step.path);
   const out=entries.map(e=>e.path===step.name?{...e,sha:child}:e);
   const after={...U.treeHash(out),entries:out};pairs.push({path:step.path,before,after});child=after.git_tree;
 }
 const boundaries=[];
 for(const p of pairs){const old=new Map((p.before?.entries||[]).map(e=>[e.path,e]));for(const e of p.after.entries)if(canon(old.get(e.path))===canon(e))boundaries.push({directory:p.path,...e});need(!p.before||U.treeHash(p.before.entries).git_tree===p.before.git_tree,"raw pair before "+p.path);need(U.treeHash(p.after.entries).git_tree===p.after.git_tree,"raw pair after "+p.path);}
 const rootPair=pairs.find(p=>p.path==="");for(const e of rootPair.before.entries.filter(e=>e.path!=="research"))need(canon(rootPair.after.entries.find(a=>a.path===e.path))===canon(e),"native and unrelated root retained "+e.path);
 const changedExisting=[...beforeMap].filter(([p,t])=>canon(afterMap.get(p))!==canon(t));
 need(changedExisting.length===2,"only README and SHA256SUMS existing leaves changed");
 const added=[...afterMap.keys()].filter(p=>!beforeMap.has(p));need(added.length===73,"all added leaf absences exact");
 return {schema:"p196.main21-main22.prospective-physical-overlay.v1",qualification:"SOURCE-only computed overlay; no tree, commit, ref, compiler, or runtime mutation.",base:{commit:"ae68157994121046e1faf9b41e63f75a052850cc",tree:root.value.sha},required_parent_order:["ae68157994121046e1faf9b41e63f75a052850cc","cf12cdd87c210cee7f9439e8580b4aa20447c9d6"],prospective_tree:child,operations:ops,inverse_operations,raw_directory_pairs:pairs.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),unchanged_boundaries:boundaries,counts:{operations:75,additions:73,modifications:2,deletions:0,base_project_files:1623,prospective_project_files:1696,base_project_directories:beforeDirs.size,prospective_project_directories:afterDirs.size,changed_raw_directories:pairs.length,unchanged_boundary_entries:boundaries.length,after_body_bytes:ops.reduce((s,o)=>s+o.after.bytes,0),net_body_bytes:ops.reduce((s,o)=>s+o.after.bytes-(o.before?.bytes||0),0)},all_checks:checks,actual_commit:null,actual_tree_materialization:null,native_execution:null};
};