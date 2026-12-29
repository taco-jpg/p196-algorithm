return function(I,H,U){
"use strict";
const checks=[],ck=(id,ok,detail)=>checks.push({id,pass:!!ok,...(ok?{}:{detail})}),same=(id,a,b)=>ck(id,U.eq(a,b),{observed:a,expected:b});
const typed=e=>e?{mode:e.mode,type:e.type,sha:e.sha??e.git_blob,size:e.type==="tree"?null:(e.size??e.bytes)}:null;
const sort=a=>a.slice().sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0),eset=a=>sort(a.map(e=>({path:e.path,...typed(e)}))),dir=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",base=p=>p.slice(p.lastIndexOf("/")+1),full=(a,b)=>a?a+"/"+b:b;
const E=I.expected,A=JSON.parse(I.root_actual.raw),SA=JSON.parse(I.source_adoption.raw),C=JSON.parse(I.commit.raw),cache=new Map(),actual=new Map();
same("complete selected overlay",H.pin(I.overlay.raw),E.overlay_identity);
same("complete Root actual",H.pin(I.root_actual.raw),{git_blob:"38b19519539f4327ce9bdfc4e56594054bb944d9",bytes:123756,sha256:"50a522f135c1ae49265f0eed9e46fa76018e052e05b85ff6237b59dbf66231c2"});
same("complete Root SOURCE adoption",H.pin(I.source_adoption.raw),{git_blob:"46523669ab2c42dfa51de00475f765af8c116623",bytes:1771,sha256:"67d854de82b0b1bc620ed78aea242057acccba3b8ddaea6ee80cc7c40f8c3fe5"});
same("Root adopts exact independent SOURCE",SA.independent_review,E.source_review);same("Root adopts exact evidence index",SA.independent_evidence_index,E.evidence_index);same("Root selects exact overlay",SA.overlay,E.overlay_identity);same("Root source adoption is source only",[SA.actual_commit,SA.actual_tree],[null,null]);
same("fresh actual commit provider",H.pin(I.commit.raw),I.commit.identity);
same("exact actual commit",C.sha,"0a83631f9a37c766210d1a456b3570ce073e9858");
same("exact actual root",C.tree.sha,E.expected_tree);same("exact ordered parents",C.parents.map(p=>p.sha),E.ordered_parents);
same("Root actual independently agrees",[A.commit,A.tree,A.ordered_parents],[C.sha,C.tree.sha,E.ordered_parents]);same("Root source selector",A.source,SA.source);same("Root overlay selector",A.overlay,E.overlay_identity);
same("all78 independent fresh reads",I.fresh_trees.length,78);same("Root complete count",A.complete_raw_directory_readbacks,78);
for(const p of I.reused_raw){
 same("accepted auxiliary provider whole "+p.sha,H.pin(p.raw),p.identity);
 const d=JSON.parse(p.raw);same("accepted auxiliary raw hash "+p.sha,U.treeHash(d.tree),p.sha);cache.set(p.sha,d.tree);
}
for(const r of I.fresh_trees){
 same("fresh provider whole "+r.path,H.pin(r.raw),r.identity);const d=JSON.parse(r.raw),expected=E.complete_raw_node_pairs.find(p=>p.path===r.path);
 ck("complete actual directory "+r.path,d.truncated===false&&d.tree.every(e=>!e.path.includes("/")));same("actual raw Git hash "+r.path,U.treeHash(d.tree),d.sha);same("actual exact selected hash "+r.path,d.sha,expected?.after_sha);same("actual whole typed set "+r.path,eset(d.tree),eset(expected?.after_entries??[]));same("Root independently held typed set "+r.path,eset(A.raw_directory_readbacks[r.path]?.entries??[]),eset(d.tree));
 cache.set(d.sha,d.tree);actual.set(r.path,{sha:d.sha,entries:d.tree});
}
function resolve(root,path){let sha=root;const pieces=path.split("/");for(let i=0;i<pieces.length;i++){const es=cache.get(sha);if(!es)return {error:"missing directory",tree:sha};const e=es.find(e=>e.path===pieces[i]);if(!e)return {entry:null};if(i===pieces.length-1)return {entry:typed(e)};if(e.type!=="tree")return {error:"nondirectory",tree:sha};sha=e.sha;}}
const resolved_operations=[],resolved_reuses=[],resolved_boundaries=[];
for(const o of E.operations){const p=resolve(E.expected_tree,o.path);same("actual selected typed leaf "+o.path,p.entry,typed(o.after));resolved_operations.push({path:o.path,entry:p.entry});}
for(const r of E.exact_reuses){const p=resolve(E.expected_tree,r.canonical_path),want={mode:r.mode,type:"blob",sha:r.identity.git_blob,size:r.identity.bytes};same("actual unchanged reuse "+r.canonical_path,p.entry,want);resolved_reuses.push({path:r.canonical_path,entry:p.entry});}
for(const b of E.unchanged_boundaries){const p=resolve(E.expected_tree,b.path);same("actual unchanged boundary "+b.path,p.entry,b.entry);resolved_boundaries.push({path:b.path,entry:p.entry});}
const pairs=E.complete_raw_node_pairs,byPath=new Map(pairs.map(p=>[p.path,p])),terms=[],boundaries=[];
for(const p of pairs){
 const bm=new Map(p.before_entries.map(e=>[e.path,e])),am=new Map(actual.get(p.path).entries.map(e=>[e.path,e]));
 for(const n of [...new Set([...bm.keys(),...am.keys()])].sort()){
  const b=bm.get(n),a=am.get(n),path=full(p.path,n);
  if(U.eq(typed(b),typed(a))){boundaries.push({path,entry:typed(b)});continue;}
  if(b?.type==="tree"||a?.type==="tree"){const child=byPath.get(path);ck("actual changed directory closure "+path,!!child);if(child)same("actual changed directory typed edges "+path,[b?.sha??null,a?.sha??null],[child.before_sha,child.after_sha]);}
  else terms.push({path,before:typed(b),after:typed(a)});
 }
}
same("exact actual leaf difference",sort(terms),sort(E.operations.map(o=>({path:o.path,before:typed(o.before),after:typed(o.after)}))));
same("all actual boundaries complete",sort(boundaries),sort(E.unchanged_boundaries));
const rebuilt=new Map();
for(const p of pairs.slice().sort((a,b)=>b.path.split("/").length-a.path.split("/").length||b.path.length-a.path.length)){
 const m=new Map(actual.get(p.path).entries.map(e=>[e.path,e]));
 for(const o of E.operations.filter(o=>dir(o.path)===p.path)){const n=base(o.path);same("inverse actual leaf preimage "+o.path,typed(m.get(n)),typed(o.after));if(o.before)m.set(n,{path:n,...typed(o.before)});else m.delete(n);}
 for(const child of pairs.filter(q=>q.path&&dir(q.path)===p.path)){const n=base(child.path),sha=rebuilt.get(child.path);if(sha===null)m.delete(n);else m.set(n,{path:n,mode:"040000",type:"tree",sha,size:null});}
 const es=[...m.values()],sha=p.before_sha===null&&es.length===0?null:U.treeHash(es);same("inverse complete raw entries "+p.path,eset(es),eset(p.before_entries));same("inverse exact hash "+p.path,sha,p.before_sha);rebuilt.set(p.path,sha);
}
same("actual whole inverse restores exact base",rebuilt.get(""),E.canonical_base.tree);
const bRoot=byPath.get("").before_entries,aRoot=actual.get("").entries,other=bRoot.filter(e=>e.path!=="research");
same("twelve unchanged nonresearch roots",other.length,12);for(const e of other)same("actual nonresearch root "+e.path,typed(aRoot.find(a=>a.path===e.path)),typed(e));
same("required315 paths",resolved_operations.length,315);same("required10 reuses",resolved_reuses.length,10);same("required108 boundaries",resolved_boundaries.length,108);
same("315 exact leaf modes",resolved_operations.map(r=>r.entry.mode),E.operations.map(o=>o.after.mode));same("derived file arithmetic only",E.canonical_base.derived_files+E.operations.filter(o=>o.operation==="ADD").length,37725);
same("Root record no native/replay",[A.native,A.official_replay],[null,null]);
return {schema:"p196.main26.independent-actual-checks.v1",total:checks.length,failed:checks.filter(c=>!c.pass).length,checks,failures:checks.filter(c=>!c.pass),commit:C.sha,tree:C.tree.sha,ordered_parents:C.parents.map(p=>p.sha),fresh_provider_count:1+I.fresh_trees.length,actual_selected_paths:resolved_operations,actual_existing_reuses:resolved_reuses,actual_unchanged_boundaries:resolved_boundaries,actual_leaf_diff:sort(terms),inverse_root:rebuilt.get(""),unchanged_nonresearch_roots:other.map(e=>({path:e.path,...typed(e)})),derived_files:37725,native:null,official_replay:null,final_fit:null};
}