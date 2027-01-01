return function(H,T,D){
 const checks=[];const need=(v,label)=>{checks.push({label,pass:!!v});if(!v)throw Error(label);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),tuple=e=>e?{path:e.path,mode:e.mode,type:e.type,sha:e.sha}:null;
 const dirs=new Map(D.directories.map(d=>[d.path,d]));need(dirs.size===D.directories.length,"unique-directories");need(D.queue.length===0,"complete-traversal");
 const changed=new Map(D.changes.map(c=>[c.path,c]));need(changed.size===D.changes.length,"unique-changes");
 for(let i=0;i<2;i++){const r=D.commit_providers[i],p=JSON.parse(r.complete_provider_utf8),b=i?D.after:D.before;need(same(H.pin(r.complete_provider_utf8),r.identity)&&p.sha===b.commit&&p.tree.sha===b.tree,"whole-commit-binding:"+i);}
 const children=new Map();for(const d of D.directories){if(d.path){const ix=d.path.lastIndexOf("/"),parent=ix<0?"":d.path.slice(0,ix);need(dirs.has(parent),"directory-parent:"+d.path);if(!children.has(parent))children.set(parent,[]);children.get(parent).push(d);}}
 const byParent=new Map();for(const c of D.changes){const ix=c.path.lastIndexOf("/"),parent=ix<0?"":c.path.slice(0,ix);need(dirs.has(parent),"leaf-parent:"+c.path);if(!byParent.has(parent))byParent.set(parent,[]);byParent.get(parent).push(c);}
 let boundaries=0;const expectedBoundaries=new Map(D.unchanged_boundaries.map(b=>[b.path,b]));need(expectedBoundaries.size===D.unchanged_boundaries.length,"unique-boundaries");
 for(const d of D.directories){const lists=[];for(const side of ["before","after"]){const r=d[side+"_provider"];if(d[side]===null){need(r===null,"absent-directory:"+d.path+":"+side);lists.push([]);continue;}need(!!r,"complete-provider:"+d.path+":"+side);const p=JSON.parse(r.complete_provider_utf8);need(same(H.pin(r.complete_provider_utf8),r.identity)&&p.sha===d[side]&&p.truncated===false&&T(H,p.tree).sha===d[side],"whole-raw-tree:"+d.path+":"+side);need(new Set(p.tree.map(e=>e.path)).size===p.tree.length,"unique-tree-entries:"+d.path+":"+side);lists.push(p.tree);}
  const [before,after]=lists,bm=new Map(before.map(e=>[e.path,e])),am=new Map(after.map(e=>[e.path,e])),fm=new Map(bm),im=new Map(am);
  const edits=[];for(const x of children.get(d.path)||[]){const name=x.path.slice(d.path?d.path.length+1:0);edits.push({path:name,before:x.before?{path:name,mode:"040000",type:"tree",sha:x.before}:null,after:x.after?{path:name,mode:"040000",type:"tree",sha:x.after}:null});}
  for(const c of byParent.get(d.path)||[]){need(c.kind===(c.before?(c.after?"M":"D"):"A"),"declared-kind:"+c.path);need((!c.before||c.before.type!=="tree")&&(!c.after||c.after.type!=="tree"),"leaf-only:"+c.path);edits.push({path:c.path.slice(d.path?d.path.length+1:0),before:c.before,after:c.after});}
  need(new Set(edits.map(e=>e.path)).size===edits.length,"disjoint-child-leaf-edits:"+d.path);
  for(const e of edits){need(same(tuple(bm.get(e.path)),tuple(e.before))&&same(tuple(am.get(e.path)),tuple(e.after)),"exact-endpoint:"+d.path+"/"+e.path);if(e.after)fm.set(e.path,e.after);else fm.delete(e.path);if(e.before)im.set(e.path,e.before);else im.delete(e.path);}
  if(d.after)need(T(H,[...fm.values()]).sha===d.after,"complete-forward:"+d.path);else need(fm.size===0,"empty-forward:"+d.path);
  if(d.before)need(T(H,[...im.values()]).sha===d.before,"complete-inverse:"+d.path);else need(im.size===0,"empty-inverse:"+d.path);
  const edited=new Set(edits.map(e=>e.path));for(const [name,e]of bm){if(edited.has(name))continue;const path=d.path?d.path+"/"+name:name,b=expectedBoundaries.get(path);need(!!b&&same(tuple(e),tuple(am.get(name)))&&same(tuple(e),tuple(b.entry)),"literal-boundary:"+path);boundaries++;}
 }
 need(boundaries===expectedBoundaries.size,"all-boundaries-used");const root=dirs.get("");need(root.before===D.before.tree&&root.after===D.after.tree,"complete-root-join");
 return {schema:"p196.fixed-original-catchup-delta-replay.v1",status:"PASS_COMPLETE_ORIGINAL_TREE_DELTA",before:D.before,after:D.after,counts:D.changes.reduce((a,c)=>(a[c.kind]++,a),{A:0,M:0,D:0}),directories:D.directories.length,unchanged_boundaries:boundaries,condition_count:checks.length,checks,canonical_migration:null,body_or_native_acceptance:null};
};
