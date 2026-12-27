function checkFresh18Input(p){
 const out=[],ck=(id,pass,detail={})=>out.push({id,pass:!!pass,...detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
 const i=p.input.value,f=p.fresh.value,l=p.lookup.value,q=p.lookupInput.value,late=p.lateInput.value;
 ck("fresh_original_complete",f.status==="COMPLETE"&&f.counts.terminal_nodes===44);
 ck("fresh_terminal44",f.layers.at(-1).phase===53&&f.layers.at(-1).node_ids.length===44);
 ck("lookup44_records",l.records.length===44&&q.queries.length===44);
 ck("lookup_18_missing_26_matches",l.missing.length===18&&l.matched.length===26);
 ck("input18_62",i.roots.length===18&&i.context_table.length===62);
 ck("same_left_rows",eq(i.left_rows,late.left_rows));
 const pins=[["source_data",p.fresh],["source_transport",p.freshTransport],["source_lookup",p.lookup],["source_lookup_input",p.lookupInput],["late_data",p.late],["late_input",p.lateInput],["late_cache",p.cache],["late_transport",p.lateSource],["actual_source",p.actual]];
 for(const [key,rec] of pins)ck("provenance_"+key,pe(i.provenance[key],rec.pin));
 for(let n=0;n<44;n++){
  const r=l.records[n],query=q.queries[n],node=f.nodes[r.node_id];
  ck("lookup_saved_node_"+n,r.query_index===n&&node.id===r.node_id&&node.phase===53&&eq(r.prefix,node.prefix)&&eq(r.context_ids,node.context_ids));
  ck("lookup_saved_query_"+n,query.node_id===r.node_id&&eq(query.prefix,r.prefix)&&eq(query.context_ids,r.context_ids));
 }
 ck("missing_list_is_saved_empty_labels",eq(l.missing,l.records.filter(r=>r.provider_indices.length===0)));
 ck("matched_list_is_saved_nonempty_labels",eq(l.matched,l.records.filter(r=>r.provider_indices.length>0)));
 ck("lookup_source_result",pe(q.source_result,p.fresh.pin));
 const rootKeys=new Set(),oldIncidences=new Set(),newIDs=new Set(),bindings=[];let next=0;
 for(let n=0;n<i.roots.length;n++){
  const r=i.roots[n],m=l.missing[n],node=f.nodes[m.node_id];
  ck("root_exact_saved_missing_"+n,r.id===n&&r.query_index===m.query_index&&r.source_node_id===m.node_id&&eq(r.prefix,m.prefix));
  ck("root_context_count_"+n,r.context_ids.length===m.context_ids.length);
  ck("root_unique_prefix_"+n,!rootKeys.has(r.prefix.join(",")));rootKeys.add(r.prefix.join(","));
  for(let j=0;j<r.context_ids.length;j++){
   const id=r.context_ids[j],c=i.context_table[id],oldID=m.context_ids[j],old=f.context_table[oldID];
   ck("new_context_id_"+id,id===next&&c.id===id&&!newIDs.has(id));newIDs.add(id);next++;
   ck("same_root_node_query_"+id,c.root===n&&c.source_lookup_query_index===m.query_index&&c.original_terminal53_node_id===m.node_id);
   ck("complete_original_binding_"+id,c.original_fresh43_context_id===oldID&&eq(c.original_binding,old));
   ck("original_node_context_"+id,node.context_ids.includes(oldID)&&!oldIncidences.has(m.node_id+"|"+oldID));
   oldIncidences.add(m.node_id+"|"+oldID);
   ck("same_original_custody_"+id,c.source_result===p.fresh.pin.git_blob&&c.source_lookup===p.lookup.pin.git_blob);
   bindings.push({new_id:id,new_root:n,lookup_query:m.query_index,original_node:m.node_id,original_context:oldID,original_binding:old});
  }
 }
 ck("all62_incidence_ids",next===62&&newIDs.size===62&&oldIncidences.size===62&&i.context_table.every((c,j)=>c.id===j&&newIDs.has(j)));
 const literal=JSON.parse(p.actual.text.match(/^def residual53 .*?:= (.+)$/m)[1]);
 const keyRows=xs=>xs.map(x=>x.join(",")).sort();
 ck("actual_residual53_exact18_literal_set",literal.length===18&&eq(keyRows(literal),keyRows(i.roots.map(r=>r.prefix))));
 const before=p.oldIndex.value.sources.find(s=>s.git_blob===p.actual.pin.git_blob),after=p.newIndex.value.sources.find(s=>s.module===before?.module);
 ck("SOURCE02_actual_context_unchanged",!!before&&!!after&&pe(before,p.actual.pin)&&pe(after,p.actual.pin));
 ck("SOURCE02_original_data_unchanged",pe(p.oldIndex.value.sources[0],p.newIndex.value.sources[0]));
 return {schema:"p196-fresh18-saved-input-context-comparison-v1",checks:out,bindings,summary:{checks:out.length,pass:out.filter(x=>x.pass).length,fail:out.filter(x=>!x.pass).length},qualification:"Only saved lookup labels, original node/context records and literal source sets are joined. No provider membership query or physical predicate is replayed.",subject_evaluations:0};
}
