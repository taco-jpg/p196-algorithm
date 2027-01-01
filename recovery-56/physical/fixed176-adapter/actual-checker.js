return function(H,T,inputRaw,rawByRole){
 "use strict";
 const I=JSON.parse(inputRaw), checks=[];
 const ok=(condition,name)=>{if(!condition)throw Error(name);checks.push(name);};
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const pin=(body,expected,role)=>{ok(typeof body==="string","whole text "+role);ok(same(H.pin(body),expected),"complete identity "+role);return body;};
 const P=JSON.parse(pin(I.proposal.body,I.proposal.identity,"proposal"));
 ok(P.schema==="p196.fixed176.tools-only-proposal.v1","proposal schema");
 ok(P.before.commit==="446eaafa53a7ea7d1ad8b3bc267f35efa8eca72e","base commit");
 ok(P.before.tree==="91185b9d720fd3124b5c359c635a75c2fc9d03db","base tree");
 ok(P.operations.length===4&&P.operations.filter(x=>x.op==="A").length===3&&P.operations.filter(x=>x.op==="M").length===1,"exact three additions one modification");
 const providers={};for(const [role,x]of Object.entries(I.providers)){providers[role]=JSON.parse(pin(x.body,x.identity,role));}
 const entry=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})});
 const matrix=es=>es.map(entry).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const eqEntries=(a,b,label)=>{ok(a.length===b.length,label+" count");ok(same(matrix(a),matrix(b)),label+" complete tuples");};
 for(const [role,v]of Object.entries(providers)){
  if(Array.isArray(v.tree)){ok(v.truncated===false,"untruncated "+role);ok(T(H,v.tree).sha===v.sha,"native hash "+role);const seen=new Set();for(const e of v.tree){ok(!seen.has(e.path),"unique "+role+"/"+e.path);seen.add(e.path);ok(!e.path.includes("/")&&["tree","blob"].includes(e.type),"typed name "+role+"/"+e.path);}}
 }
 const c=(role,sha,tree,parents)=>{const v=providers[role];ok(v.sha===sha,role+" sha");ok(v.tree.sha===tree,role+" tree");ok(same(v.parents.map(p=>p.sha),parents),role+" ordered parents");};
 c("base_commit",P.before.commit,P.before.tree,I.base_parents);
 c("metadata_commit",I.metadata.commit,I.metadata.tree,[P.before.commit]);
 c("adapter_commit",I.adapter.commit,P.after.tree,[P.before.commit]);
 c("combined_commit",I.combined.commit,I.combined.tree,[I.metadata.commit,I.adapter.commit]);
 const br=providers.base_root,bt=providers.base_tools,bx=providers.base_tests,ar=providers.after_root,at=providers.after_tools,ax=providers.after_tests,mr=providers.metadata_root,cr=providers.combined_root;
 for(const [obj,expected,label]of [[br,P.before.tree,"base root"],[bt,P.before.tools,"base tools"],[bx,P.before.tests,"base tests"],[ar,P.after.tree,"adapter root"],[at,P.after.tools,"adapter tools"],[ax,P.after.tests,"adapter tests"],[mr,I.metadata.tree,"metadata root"],[cr,I.combined.tree,"combined root"]])ok(obj.sha===expected,label+" selected identity");
 for(const [i,obj]of [ax,at,ar].entries()){const d=P.directories[i];ok(obj.sha===d.after,"proposed native directory "+d.path);eqEntries(obj.tree,d.entries,"proposed actual "+d.path);}
 const map=es=>new Map(es.map(e=>[e.path,entry(e)]));
 const bm=map(br.tree),am=map(ar.tree),mm=map(mr.tree),cm=map(cr.tree),tm=map(bt.tree),atm=map(at.tree),xm=map(bx.tree),axm=map(ax.tree);
 eqEntries(br.tree.filter(e=>e.path!=="tools"),ar.tree.filter(e=>e.path!=="tools"),"twelve original root entries");
 eqEntries(mr.tree.filter(e=>e.path!=="tools"),cr.tree.filter(e=>e.path!=="tools"),"twelve metadata root entries");
 ok(same(bm.get("tools"),mm.get("tools")),"metadata tools wholly unchanged");
 ok(same(am.get("tools"),cm.get("tools")),"combined tools exact detached adapter");
 ok(same(bm.get("lean"),cm.get("lean"))&&cm.get("lean").sha==="5fa6e4f639ddea7b55ff360eb034c0b1af605d3f","whole Lean literal");
 const changedRoot=mr.tree.filter(e=>!same(entry(e),bm.get(e.path))).map(e=>e.path).sort();
 ok(same(changedRoot,["README.md","docs"]),"metadata exact root frontier");
 for(const op of P.operations){const local=op.path.startsWith("tools/tests/")?op.path.slice(12):op.path.slice(6),before=op.path.startsWith("tools/tests/")?xm:tm,after=op.path.startsWith("tools/tests/")?axm:atm;
  const typed=e=>e?{mode:e.mode,type:e.type,git_blob:e.sha,bytes:e.size}:null;
  ok(same(typed(before.get(local)),op.before),"exact before "+op.path);
  ok(same(typed(after.get(local)),op.after),"exact after "+op.path);
  const source=I.source_files.find(x=>x.path===op.path);ok(!!source,"source selector "+op.path);
  pin(rawByRole[source.role],source.identity,source.role);
  ok(source.identity.git_blob===op.after.git_blob&&source.identity.bytes===op.after.bytes,"source actual tuple "+op.path);
 }
 ok(I.source_files.length===4,"exact source domain");
 const inverseTests=ax.tree.filter(e=>e.path!=="test_audit_fixed176_manifests.py");
 eqEntries(inverseTests,bx.tree,"complete test inverse");ok(T(H,inverseTests).sha===P.before.tests,"native test inverse");
 const beforeOp=P.operations[0].before;
 const inverseTools=at.tree.filter(e=>!["audit_fixed176_manifests.py","fixed176_manifest_bindings.json"].includes(e.path)).map(e=>e.path==="tests"?{...e,sha:P.before.tests}:e.path==="audit_fixed177_manifests.py"?{...e,sha:beforeOp.git_blob,size:beforeOp.bytes}:e);
 eqEntries(inverseTools,bt.tree,"complete tools inverse");ok(T(H,inverseTools).sha===P.before.tools,"native tools inverse");
 const inverseRoot=ar.tree.map(e=>e.path==="tools"?{...e,sha:P.before.tools}:e);
 eqEntries(inverseRoot,br.tree,"complete adapter root inverse");ok(T(H,inverseRoot).sha===P.before.tree,"native adapter root inverse");
 const inverseCombined=cr.tree.map(e=>e.path==="tools"?{...e,sha:P.before.tools}:e);
 eqEntries(inverseCombined,mr.tree,"complete combined root inverse");ok(T(H,inverseCombined).sha===I.metadata.tree,"native metadata inverse");
 const otherOrder=ar.tree.map(e=>["README.md","docs"].includes(e.path)?mm.get(e.path):e);
 eqEntries(otherOrder,cr.tree,"metadata after adapter commutation");ok(T(H,otherOrder).sha===I.combined.tree,"both-order native root");
 const metadataInverse=cr.tree.map(e=>["README.md","docs"].includes(e.path)?bm.get(e.path):e);
 eqEntries(metadataInverse,ar.tree,"metadata inverse over adapter");ok(T(H,metadataInverse).sha===P.after.tree,"metadata inverse native root");
 const literalTools=bt.tree.filter(e=>!["tests","audit_fixed177_manifests.py"].includes(e.path));
 eqEntries(literalTools,at.tree.filter(e=>!["tests","audit_fixed177_manifests.py","audit_fixed176_manifests.py","fixed176_manifest_bindings.json"].includes(e.path)),"173 old tools entries");
 ok(literalTools.length===173&&bx.tree.length===7,"all prior tools and test boundaries");
 ok(P.before.files===124126&&P.after.files===124129&&I.combined.files===124129,"exact additive leaf count");
 const operations=P.operations;
 return JSON.stringify({schema:"p196.fixed176.actual-tree-review.v1",status:"PASS_DETACHED_ACTUAL_ONLY",checks:checks.length,base:P.before,adapter:{...P.after,commit:I.adapter.commit},metadata:I.metadata,combined:I.combined,operations,changed_native_directories:3,complete_forward_and_inverse:true,both_order_commutation:true,other_root_entries_literal:12,old_tools_entries_literal:173,old_test_entries_literal:7,whole_Lean_literal:true,source_packet:I.source_packet,qualification:"No ref mutation, Python result, native acceptance, origin admission or final repository acceptance."},null,2)+"\n";
};