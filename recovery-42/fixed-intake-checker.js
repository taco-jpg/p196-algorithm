return function(H,T,U,ACTUALraw,R){
const A=JSON.parse(ACTUALraw),checks=[],C=(ok,label,detail)=>{checks.push({label,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(raw,id,label)=>{const p=H.pin(raw);C(p.git_blob===id.git_blob&&p.bytes===id.bytes&&p.sha256===id.sha256,label);return raw;};
C(A.schema==="p196.fixed73.actual-additive-directory-proof.v1","schema");
C(same(Object.keys(R).sort(),A.inputs.map(x=>x.role).sort()),"complete exact role domain");
const J={};for(const x of A.inputs)J[x.role]=JSON.parse(pin(R[x.role],x.identity,"whole input "+x.role));
const O=J.operations,P=J["tree-plan"],CP=J["commit-providers"],B=J["base-providers"],old={},cur={},providerRows=[];
C(O.schema==="p196.fixed73.addition-operations.v1","operations schema");
C(O.files.length===2729&&same(O.counts,{A:2729,M:0,D:0,payloads:2704,english:9,authored:16}),"exact addition classes");
C(same(O.base,A.base)&&O.target_tree===A.target.tree&&O.ordered_additional_parent===A.original_cut.after,"operation endpoints");
C(A.base.commit==="a3658ef9a67605a6f5bcee4fc5951a244b28eae6"&&A.base.tree==="2c58a3ed27145f6168bcfec20443aed220bc838e"&&A.base.files===107261,"fixed base");
C(A.target.commit==="92ab40ded0be22e88e365e01a597443e6dcc37f0"&&A.target.tree==="6e6e8ad86bfed4732053d63a9f6428ac0260688a","fixed actual target");
for(const [name,id] of [["base",A.base],["target",A.target]]){
 const r=CP[name],c=JSON.parse(pin(r.complete_provider_utf8,r.identity,name+" commit provider"));
 C(c.sha===id.commit&&c.tree.sha===id.tree,name+" fresh commit/tree");
 if(name==="target")C(same(c.parents.map(x=>x.sha),[A.base.commit,A.original_cut.after]),"exact ordered parents");
}
C(same(B.base,A.base)&&B.records.length===17,"complete base ancestor domain");
const tuple=e=>[e.path,e.mode,e.type,e.sha,e.type==="blob"?e.size:null];
const sorted=es=>es.map(tuple).sort((a,b)=>a[0].localeCompare(b[0]));
for(const r of B.records){C(!old[r.path],"unique base directory "+r.path);const o=JSON.parse(pin(r.complete_provider_utf8,r.provider_identity,"base provider "+r.path));
 C(o.truncated===false&&o.sha===r.tree&&T(H,o.tree).sha===r.tree,"base raw tree "+r.path);
 old[r.path]={sha:r.tree,entries:o.tree};}
const put=(path,sha,entries)=>{C(!cur[path],"unique current directory "+path);C(T(H,entries).sha===sha,"current raw tree "+path);cur[path]={sha,entries};};
let next=0;
for(const role of A.current_provider_roles){const pack=J[role];C(pack.start===next&&pack.stop-pack.start===pack.records.length,"ordered provider range "+role);next=pack.stop;
 for(const r of pack.records){providerRows.push(r);const o=JSON.parse(pin(r.complete_provider_utf8,r.provider_identity,"current provider "+r.path));
  C(o.sha===r.selector&&o.truncated===false&&Array.isArray(o.tree),"whole current provider "+r.path);
  if(!r.recursive){C(r.kind==="changed-existing-immediate"&&old[r.path]?.sha===r.before_tree,"existing provider base "+r.path);C(r.selector===(r.path===""?A.target.commit:r.tree),"bound provider selector "+r.path);put(r.path,r.tree,o.tree);}
  else{
   C(r.kind==="new-prefix-recursive"&&r.before_tree===null&&r.selector===r.tree,"new prefix selector "+r.path);
   const f={},seen=new Set();for(const e of o.tree){C(!seen.has(e.path),"unique recursive path "+r.path+"/"+e.path);seen.add(e.path);
    if(e.type==="blob"){C(["100644","100755"].includes(e.mode)&&Number.isSafeInteger(e.size)&&e.size>=0,"ordinary recursive tuple "+r.path+"/"+e.path);f[e.path]=e;}
    else C(e.type==="tree"&&e.mode==="040000","ordinary recursive directory "+r.path+"/"+e.path);
   }
   const u=U(H,T,f);C(u.root===r.tree,"complete recursive root "+r.path);
   C(Object.keys(u.directories).length===o.tree.filter(e=>e.type==="tree").length+1,"complete recursive directory census "+r.path);
   for(const e of o.tree.filter(e=>e.type==="tree"))C(u.directories[e.path]?.sha===e.sha,"recursive child "+r.path+"/"+e.path);
   for(const[p,d]of Object.entries(u.directories))put(r.path+(p?"/"+p:""),d.sha,d.entries);
  }
 }
}
C(next===151&&providerRows.filter(r=>r.recursive).length===134,"exact provider cover");
C(old[""].sha===A.base.tree&&cur[""].sha===A.target.tree,"actual root endpoints");
const additions={},visited=new Set(),boundaries=[],unchangedFiles=[],changedDirs=[];
const entryMap=es=>{const m=new Map();for(const e of es){C(!m.has(e.path),"directory entry uniqueness "+e.path);m.set(e.path,e);}return m;};
function addNew(path,e){if(e.type==="blob"){C(!additions[path],"unique added file "+path);additions[path]=e;return;}
 C(e.type==="tree"&&cur[path]?.sha===e.sha&&!old[path],"new subtree closure "+path);C(!visited.has(path),"new directory visited once "+path);visited.add(path);
 for(const child of cur[path].entries)addNew(path+"/"+child.path,child);
}
function compare(path){
 C(old[path]&&cur[path]&&!visited.has(path),"changed ancestor present "+path);visited.add(path);changedDirs.push(path);
 const bm=entryMap(old[path].entries),am=entryMap(cur[path].entries);
 for(const[name,b]of bm){const a=am.get(name),q=path?path+"/"+name:name;C(!!a,"no prior deletion "+q);
  if(same(tuple(a),tuple(b))){(b.type==="tree"?boundaries:unchangedFiles).push({path:q,mode:b.mode,type:b.type,sha:b.sha,...(b.type==="blob"?{bytes:b.size}:{})});}
  else{C(b.type==="tree"&&a.type==="tree"&&b.mode===a.mode&&old[q]?.sha===b.sha&&cur[q]?.sha===a.sha,"only declared ancestor changes "+q);compare(q);}
 }
 for(const[name,a]of am)if(!bm.has(name))addNew(path?path+"/"+name:name,a);
}
compare("");
C(visited.size===Object.keys(cur).length&&visited.size===989,"all current directories reached");
C(changedDirs.length===17&&Object.keys(cur).length-changedDirs.length===972,"exact existing/new directory counts");
const declared=new Map();for(const o of O.files){C(o.operation==="A"&&o.type==="blob"&&["100644","100755"].includes(o.mode)&&Number.isSafeInteger(o.size)&&o.size>=0,"declared ordinary addition "+o.path);C(!declared.has(o.path),"unique operation path "+o.path);declared.set(o.path,o);
 const a=additions[o.path];C(a&&a.mode===o.mode&&a.type===o.type&&a.sha===o.sha&&a.size===o.size,"actual exact added tuple "+o.path);
}
C(Object.keys(additions).length===declared.size&&declared.size===2729,"no undeclared actual additions");
const inverse=[];
function undo(path){
 const b=old[path],a=cur[path],bm=entryMap(b.entries),out=[];
 for(const e of a.entries){const previous=bm.get(e.path),q=path?path+"/"+e.path:e.path;
  if(!previous){C(e.type==="tree"?cur[q]&&!old[q]:!!additions[q],"remove only exact addition "+q);continue;}
  if(e.type==="tree"&&e.sha!==previous.sha){const hash=undo(q);C(hash===previous.sha,"inverse child "+q);out.push({...previous});}
  else{C(same(tuple(e),tuple(previous)),"inverse literal boundary "+q);out.push(e);}
 }
 const hash=T(H,out).sha;C(hash===b.sha,"exact directory inverse "+path);inverse.push({path,tree:hash});return hash;
}
C(undo("")===A.base.tree,"whole tree inverse");
C(P.base_tree===A.base.tree&&P.target_tree===A.target.tree&&P.inverse_root===A.base.tree&&P.addition_count===2729,"plan endpoint joins");
C(P.directories.length===Object.keys(cur).length,"plan exact directory domain");
for(const d of P.directories){C(cur[d.path]?.sha===d.after_tree&&same(sorted(cur[d.path].entries),sorted(d.after_entries)),"planned current directory equals actual "+d.path);
 C((old[d.path]?.sha||null)===d.before_tree&&same(sorted(old[d.path]?.entries||[]),sorted(d.before_entries)),"planned base directory equals actual "+d.path);}
const rootBefore=entryMap(old[""].entries),rootAfter=entryMap(cur[""].entries);
for(const[name,e]of rootBefore)if(!["docs","research"].includes(name))C(same(tuple(e),tuple(rootAfter.get(name))),"literal protected root "+name);
C(A.target.files===A.base.files+declared.size&&A.target.files===109990,"derived exact file count");
return{schema:"p196.fixed73.actual-additive-directory-result.v1",pass:true,base:A.base,target:A.target,counts:{A:2729,M:0,D:0,current_directories:visited.size,changed_existing_directories:changedDirs.length,new_directories:visited.size-changedDirs.length,fresh_provider_records:next,unchanged_subtree_boundaries:boundaries.length,unchanged_immediate_files:unchangedFiles.length},whole_tree_inverse:A.base.tree,checks_passed:checks.length,checks,unchanged_boundaries:boundaries,inverse,qualifications:["The complete original 6,115-version and source-status proofs are separate source inputs.","107,261 base leaves are inherited from the bound base custody/count; all are preserved by exact Git-tree forward/inverse, without claiming a newly scanned full inventory.","Current Lean, registry, native inputs and active workflows remain literal to the selected base; no compilation or native acceptance is supplied.","The root provider is selected by the exact current commit and its entries reconstruct the exact commit-bound tree; its provider sha is the selector, not a relabelled tree SHA.","No reference was updated."]};
};