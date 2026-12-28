function verifyPostLateCanonical(E,P,H,G){
 const checks=[],C=(id,p,detail)=>checks.push({id,result:p?"PASS":"FAIL",...(detail===undefined?{}:{detail})}),canon=x=>JSON.stringify(H.canon(x)),Q=(id,a,b)=>C(id,canon(a)===canon(b),canon(a)===canon(b)?undefined:{actual:a,expected:b}),clean=es=>es.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path)),parent=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",name=p=>p.slice(p.lastIndexOf("/")+1);
 for(const [sha,t]of Object.entries(E.trees)){Q("tree.identity."+sha,t.sha,sha);C("tree.complete."+sha,t.truncated===false);Q("tree.canonical."+sha,G.treeHash(t.tree),sha);}
 const resolve=(root,path)=>{let sha=root,e={sha,type:"tree",mode:"040000"};if(path)for(const bit of path.split("/")){const t=E.trees[sha];if(!t)throw Error("missing tree "+sha);e=t.tree.find(x=>x.path===bit);if(!e)return null;sha=e.sha;}return e;};
 Q("candidate.exact",E.candidate.sha,"4e60d45ef106be431875f70061acceff8db9ffb6");Q("candidate.sole_parent",E.candidate.parents.map(p=>p.sha),[E.parent.sha]);Q("candidate.tree",E.candidate.tree.sha,E.current_overlay.expected);Q("parent.exact",E.parent.sha,"ef0f87bb91743cce48b4d7b63d004c5af29498aa");Q("parent.tree",E.parent.tree.sha,E.current_overlay.base);
 Q("baseline.exact",E.baseline.sha,"0d8383b13a56fb1f9c3495fd2e439fd7744e63de");Q("baseline.tree",E.baseline.tree.sha,"13bbdddb324b12407943d3bce8b263cb8c35f1ab");Q("author_child.parent",E.author_detached.parents.map(p=>p.sha),[E.candidate.sha]);Q("author_child.tree",E.author_detached.tree.sha,E.author_overlay.expected);
 for(const [tag,o]of [["candidate",E.current_overlay],["author_child",E.author_overlay]]){
  Q(tag+".unique_selection",new Set(o.selection.map(s=>s.path)).size,o.selection.length);
  for(const r of o.records){
   const before=resolve(o.base,r.path),after=resolve(o.expected,r.path);Q(tag+".base_path."+r.path,before?.sha??null,r.before_sha);Q(tag+".current_path."+r.path,after?.sha,r.sha);
   const entries=new Map((before?E.trees[before.sha].tree:[]).map(e=>[e.path,clean([e])[0]]));
   for(const child of o.records.filter(c=>c.path!==r.path&&parent(c.path)===r.path))entries.set(name(child.path),{path:name(child.path),mode:"040000",type:"tree",sha:child.sha});
   for(const s of o.selection.filter(s=>parent(s.path)===r.path)){const prev=entries.get(name(s.path)),next={path:name(s.path),mode:s.mode,type:s.type,sha:s.sha};C(tag+".no_overwrite."+s.path,!prev||(s.kind==="audited_existing_graft"&&canon(prev)===canon(next)));entries.set(name(s.path),next);}
   const expected=[...entries.values()];Q(tag+".exact_complete_delta."+r.path,clean(E.trees[r.sha].tree),clean(expected));Q(tag+".predicted_sha."+r.path,G.treeHash(expected),r.sha);Q(tag+".change_flag."+r.path,r.changed,r.before_sha!==r.sha);
  }
  Q(tag+".changed_node_count",o.changed_nodes,o.records.filter(r=>r.changed).length);
 }
 Q("candidate.changed_nodes",E.current_overlay.changed_nodes,16);Q("candidate.ordinary",E.current_overlay.ordinary,59);Q("author_child.changed_nodes",E.author_overlay.changed_nodes,5);Q("author_child.ordinary",E.author_overlay.ordinary,8);
 Q("candidate.packet_members",E.current_overlay.selection.filter(s=>s.kind==="ordinary"&&s.role!=="packet_file").map(s=>({role:s.role,path:s.path,pin:s.pin})),P.members);
 for(const r of E.runtime){const e=resolve(E.candidate.tree.sha,r.path),tag="runtime."+r.path;C(tag+".exists",!!e);if(e){Q(tag+".sha",e.sha,r.pin.git_blob);Q(tag+".size",e.size,r.pin.bytes);Q(tag+".mode",e.mode,"100644");Q(tag+".type",e.type,"blob");}}
 Q("runtime.count",E.runtime.length,97);
 for(const r of E.baseline_bindings)Q("baseline.file."+r.path,resolve(E.baseline.tree.sha,r.path),r.actual);
 for(const r of E.basehelper_bindings){const old=resolve(E.parent.tree.sha,r.path),now=resolve(E.candidate.tree.sha,r.path);Q("basehelper.inherited."+r.path,{sha:now.sha,size:now.size,mode:now.mode,type:now.type},{sha:old.sha,size:old.size,mode:old.mode,type:old.type});}
 for(const a of E.origin_aliases){const alias=resolve(E.candidate.tree.sha,a.path),origin=resolve(E.candidate.tree.sha,a.origin);Q("opaque.alias."+a.path,{sha:alias.sha,size:alias.size,mode:alias.mode,type:alias.type},{sha:origin.sha,size:origin.size,mode:origin.mode,type:origin.type});Q("opaque.pin."+a.path,{sha:origin.sha,size:origin.size},{sha:a.pin.git_blob,size:a.pin.bytes});}
 for(const g of P.original_subtree_grafts){Q("original_graft."+g.path,resolve(E.candidate.tree.sha,g.path).sha,g.tree);C("original_graft.audit."+g.path,!!g.audit.git_blob&&g.files>0);}
 Q("input_graft.reuse",E.current_overlay.reused,["reports/research/EightFoundationAfterCrop623Intake01/52195700673"]);
 const failed=checks.filter(r=>r.result!=="PASS");return{schema:"p196.e8-postseven-late-foundation624-native01.genuine-canonical-checks.v1",status:failed.length?"BLOCKED":"PASS",checks,check_count:checks.length,failed,complete_trees:Object.keys(E.trees).length,candidate_nodes:16,author_nodes:5,checkout_leaves:97,metadata_only:true,opaque_reads:0,original_reads:0,LOCAL_gets:0};
}
