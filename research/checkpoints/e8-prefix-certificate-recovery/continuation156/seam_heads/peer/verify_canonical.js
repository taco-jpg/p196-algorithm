function verifySeamHeadsCanonical(C,P,Hd,T,H,G) {
 const checks=[],canon=v=>JSON.stringify(H.canon(v)),eq=(a,b)=>canon(a)===canon(b),ck=(id,p,detail)=>checks.push({id,result:p?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
 const pin=t=>G.textPin(t),clean=es=>es.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path)),parent=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",name=p=>p.slice(p.lastIndexOf("/")+1);
 ck("candidate exact identity",C.candidate.sha===Hd.candidate.commit&&C.candidate.tree.sha===Hd.candidate.tree&&eq(C.candidate.parents.map(p=>p.sha),[Hd.candidate.sole_parent]),Hd.candidate);
 ck("parent exact identity",C.parent.sha===Hd.candidate.sole_parent&&C.parent.tree.sha===Hd.candidate.parent_tree,Hd.candidate.parent_tree);
 for(const[sha,t]of Object.entries(C.trees))ck("complete canonical node "+sha,t.sha===sha&&t.truncated===false&&G.treeHash(t.tree)===sha,t.tree.length);
 const expected=P.members.map(r=>({path:r.path,mode:"100644",type:"blob",sha:r.git_blob}));
 expected.push({path:P.checkpoint+"/AUTHOR_PACKET.json",mode:"100644",type:"blob",sha:Hd.packet.git_blob});
 for(const r of P.opaque_existing_aliases)expected.push({path:r.path,mode:"100644",type:"blob",sha:r.pin.git_blob});
 for(const r of P.original_subtree_grafts)expected.push({path:r.path,mode:"040000",type:"tree",sha:r.tree});
 ck("complete selection derived from packet",eq(clean(C.selection),clean(expected))&&new Set(C.selection.map(s=>s.path)).size===65,{ordinary:62,opaque_alias:1,grafts:2});
 function overlay(label,nodes,selected){
  for(const n of nodes){
   const before=n.before?C.trees[n.before].tree:[],after=C.trees[n.after].tree,ex=new Map(before.map(e=>[e.path,{...e}]));
   for(const child of nodes.filter(v=>v.path!==n.path&&parent(v.path)===n.path)){const q=ex.get(name(child.path));ck(label+" directory retained "+child.path,!q||q.type==="tree");ex.set(name(child.path),{path:name(child.path),mode:"040000",type:"tree",sha:child.after});}
   for(const s of selected.filter(s=>parent(s.path)===n.path)){const q=ex.get(name(s.path));ck(label+" no overwrite "+s.path,!q||(q.sha===s.sha&&q.mode===s.mode&&q.type===s.type),s.sha);ex.set(name(s.path),{path:name(s.path),mode:s.mode,type:s.type,sha:s.sha});}
   ck(label+" exact complete overlay "+n.path,eq(clean([...ex.values()]),clean(after)),{before:n.before,after:n.after});
   for(const e of before){const a=after.find(v=>v.path===e.path),full=(n.path?n.path+"/":"")+e.path;ck(label+" no deletion "+full,!!a);if(!selected.some(s=>s.path===full)&&!nodes.some(v=>v.path===full))ck(label+" unchanged outside selected "+full,a&&a.sha===e.sha&&a.mode===e.mode&&a.type===e.type,e.sha);}
  }
 }
 overlay("candidate",C.overlay,C.selection);
 const resolved=new Map(C.resolutions.filter(r=>r.root===Hd.candidate.tree).map(r=>[r.path,r]));
 function checkResolution(r){
  let root=r.root;for(const n of r.nodes){const t=C.trees[root];if(!t)return false;const e=t.tree.find(e=>e.path===n.component);if(!e||!eq(e,n.entry)||n.tree!==root)return false;root=e.sha;}
  return eq(r.nodes.at(-1).entry,r.leaf);
 }
 for(const s of C.selection){
  const r=resolved.get(s.path);ck("selected actual path "+s.path,!!r&&checkResolution(r)&&r.leaf.sha===s.sha&&r.leaf.mode===s.mode&&r.leaf.type===s.type,s.sha);
  if(s.kind==="ordinary")ck("selected full ordinary body "+s.path,typeof T[s.role]==="string"&&eq(pin(T[s.role]),s.pin),s.pin);
  if(s.kind==="opaque_existing_alias"){const r2=resolved.get(s.origin_path);ck("opaque alias exact saved origin "+s.path,!!r2&&checkResolution(r2)&&r2.leaf.sha===s.sha&&r2.leaf.size===s.pin.bytes&&s.body_read_by_author===false,s.origin_path);}
  if(s.kind==="audited_existing_graft"){const key=s.role==="complete_actual_source_originals"?"source_whole":"input_whole",audit=JSON.parse(T[key]);ck("complete prior original audit "+s.path,audit.failures.length===0&&audit.entries.length===s.files&&eq(pin(T[key]),s.audit),{files:s.files,audit:s.audit});}
 }
 ck("candidate addition and reuse counts",C.added.length===64&&C.reused.length===1&&C.overlay.length===16,{additions:C.added.length,reused:C.reused.length,nodes:C.overlay.length});
 for(const r of C.reused_parent_bindings){const s=C.selection.find(s=>s.path===r.path);ck("unchanged inherited graft "+r.path,checkResolution(r)&&r.root===Hd.candidate.parent_tree&&r.leaf.sha===s.sha&&r.leaf.type==="tree",r.leaf.sha);}
 const rows=JSON.parse(T.runtime_bindings_file).rows;
 for(const row of rows){const r=resolved.get(row.path);ck("runtime exact canonical leaf "+row.path,!!r&&checkResolution(r)&&r.leaf.sha===row.pin.git_blob&&r.leaf.size===row.pin.bytes&&r.leaf.type==="blob"&&r.leaf.mode==="100644",{pin:row.pin,opaque:row.opaque});}
 ck("all96 runtime consumers bound",rows.length===96&&new Set(rows.map(r=>r.path)).size===96,96);
 const prior=JSON.parse(T.prior_own_canonical);
 ck("executed baseline identity reused from closed own peer",C.executed_baseline.sha===P.executed_baseline.commit&&C.executed_baseline.tree.sha===P.executed_baseline.tree&&eq(C.executed_baseline,prior.baseline),P.executed_baseline.commit);
 for(const b of prior.baseline_bindings){const v=[T.baseline_wrapper,T.baseline_outer,T.baseline_workflow,T.baseline_transport,T.assembler,T.packer,T.diagnostic].find(t=>pin(t).git_blob===b.actual.sha);ck("executed baseline leaf body "+b.path,typeof v==="string"&&pin(v).bytes===b.actual.size,b.actual.sha);}
 ck("author detached exact ancestry",C.author_detached.commit.sha===Hd.detached_evidence.commit&&C.author_detached.commit.tree.sha===Hd.detached_evidence.tree&&eq(C.author_detached.commit.parents.map(p=>p.sha),[Hd.candidate.commit]),Hd.detached_evidence.commit);
 overlay("author evidence",C.author_detached.overlay,C.author_detached.selection);
 ck("only8 metadata additions",C.author_detached.added.length===8&&C.author_detached.overlay.length===5,{files:8,nodes:5});
 for(const s of C.author_detached.selection)ck("author closure full body "+s.role,typeof T[s.role]==="string"&&eq(pin(T[s.role]),s.pin),s.pin);
 const failed=checks.filter(c=>c.result!=="PASS");return{schema:"p196.seam-heads-native01-genuine-canonical-checks.v1",status:failed.length?"BLOCKED":"PASS",checks,check_count:checks.length,failed,complete_nodes:Object.keys(C.trees).length,current_changed_nodes:16,ordinary_additions:62,opaque_aliases:1,source_graft_files:380,input_graft_files_reused:150,runtime_leaves:96,original_requests:0,opaque_reads:0,local_remote_gets:0,ref_actions:0,runtime_actions:0};
}
