function reviewEighthParentBinding(api,peer,overlay,selection){
 const checks=[];const p=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});const eq=(id,a,b)=>checks.push({id,ok:JSON.stringify(a)===JSON.stringify(b),...(JSON.stringify(a)===JSON.stringify(b)?{}:{actual:a,expected:b})});const ck=(id,ok)=>checks.push({id,ok:!!ok});const nodes=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
 eq("parent.author_api",p(peer.author_api),p(api.parent.api));
 eq("parent.overlay_baseline",overlay.canonical_baseline,api.current_boundary.canonical);
 ck("parent.peer_closed",peer.status==="CLOSED_WITH_CURRENT_OVERLAY_NO_SOURCE_AMENDMENT"&&peer.counts.open_findings===0);
 for(const s of peer.subjects)eq("parent.exact_subject."+s.module,p(s.source),p(nodes.get(s.module).source));
 for(const n of overlay.current_nodes)eq("parent.shared_source."+n.module,p(n.current_source),p(nodes.get(n.module).source));
 for(const d of overlay.current_native67.dependency_rows){
  const s=selection.subjects[d.native67_index];
  ck("parent.current_selection_index."+d.module,!!s&&s.module===d.module);
  eq("parent.current_selection_source."+d.module,p(d.source),p(s.source));
  eq("parent.current_graph_source."+d.module,p(d.source),p(nodes.get(d.module).source));
 }
 eq("parent.current_selected_count",overlay.current_native67.dependency_rows.length,32);
 return{schema:"P196_EIGHTH_CLOSED_PARENT_CURRENT_BINDING_CHECKS_V1",comparison_count:checks.length,checks,failures:checks.filter(x=>!x.ok),execution:false};
}