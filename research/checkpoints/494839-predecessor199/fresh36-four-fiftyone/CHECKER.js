function checkFresh36Partition(B){
 const H=eval("("+load("semantic_hashing_source")+")")(),checks=[];
 const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const list=(t,n)=>{const at=t.indexOf("def "+n+" ");if(at<0)throw Error(n);const assign=t.indexOf(":=",at),start=t.indexOf("[",assign);let level=0,end=-1;for(let i=start;i<t.length;i++){if(t[i]==="[")level++;else if(t[i]==="]"&&!--level){end=i+1;break;}}if(end<0)throw Error("list "+n);return JSON.parse(t.slice(start,end));};
 const src=B.sources.find(x=>x.key==="source"),actual=B.sources.find(x=>x.key==="actual");
 const matched=list(src.text,"matchedRows"),unmatched=list(src.text,"unmatchedRows"),all=list(B.sources.find(x=>x.key==="ref_literals").text,"rows36"),provider=list(B.sources.find(x=>x.key==="ref_provider_literals").text,"pAt36");
 ck("original.status",B.result.status==="COMPLETE");
 ck("original.scope",B.result.query_count===55&&B.result.provider_count===1710&&B.result.provider_group_count===3);
 ck("original.no_transitions",B.result.transition_calls===0&&B.result.guard_calls===0&&B.result.native_calls===0&&B.result.feasibility_classifications===0);
 ck("original.counts",B.result.matched_queries===4&&B.result.unmatched_queries===51);
 ck("original.saved_flags",B.result.records.filter(x=>x.any_literal_match).length===4&&B.result.records.filter(x=>!x.any_literal_match).length===51);
 ck("literal.matched",eq(matched,B.result.matched_rows));
 ck("literal.unmatched",eq(unmatched,B.result.unmatched_rows));
 ck("literal.fresh55",eq(all,B.input.query_rows));
 ck("literal.51.length",unmatched.length===51);
 const saved=B.result.records.filter(x=>x.any_literal_match),pIndices=[10,11,12,13];
 for(let i=0;i<4;i++){ck("provider.exact_index."+i,eq(saved[i].row,provider[pIndices[i]]),{query:saved[i].query_index,original_node:saved[i].original_node_id,provider_index:pIndices[i]});ck("provider.original_context."+i,eq(saved[i].context_ids,[0]));}
 for(let i=0;i<55;i++){
  const r=B.result.records[i],q=B.input.query_contexts[i];
  ck("saved.query_index."+i,r.query_index===i);
  ck("saved.row."+i,eq(r.row,B.input.query_rows[i]));
  ck("saved.original_node."+i,r.original_node_id===q.original_node_id);
  ck("saved.context."+i,eq(r.context_ids,q.context_ids));
  ck("binding.record."+i,eq(r,r.any_literal_match?B.binding.matched.find(x=>x.query_index===i):B.binding.unmatched.find(x=>x.query_index===i)));
 }
 ck("context.mapping",eq(B.binding.context_table,B.input.context_table));
 for(const s of B.sources)ck("source.pin."+s.key,eq(H.pin(s.text),s.pin));
 for(const d of [...B.api.own,...B.api.called]){
  const s=B.sources.find(x=>x.module===d.module),id=d.module+"."+d.name;
  ck("api.reconstruct."+id,d.type+d.separator+d.body===d.full);
  for(const f of ["full","type","body"])ck("api.pin."+f+"."+id,eq(H.pin(d[f]),d[f+"_pin"]));
  const a=H.utf8(s.text),v=H.utf8(d.full);
  ck("api.span."+id,d.end_byte-d.start_byte===v.length&&v.every((b,j)=>a[d.start_byte+j]===b));
 }
 const old=B.api.called.find(x=>x.name==="caps_residual24_endpoint36"),now=B.api.own.find(x=>x.name==="caps_residual24_endpoint36_unmatched");
 const exactExpected=old.type.replace("theorem caps_residual24_endpoint36","theorem caps_residual24_endpoint36_unmatched").replace("∈rows36","∈unmatchedRows");
 ck("actual.complete_type_delta",now.type===exactExpected);
 ck("actual.arbitrary_provider",actual.text.includes("width rows hc b hb hw15 h27 h36 (matched_provider _ hentry)"));
 ck("actual.original_context",actual.text.includes("width rows hc b hb hw15 h27 h36 code hcode hremaining hsrc)"));
 ck("actual.same_row_split",actual.text.includes("rcases (partition _).mp hentry with hmatched | hunmatched"));
 ck("actual.no_old_seed_import",!actual.imports.some(x=>x.includes("Earlier")||x.includes("ProviderLookup")));
 ck("source.no_escape",B.sources.filter(x=>x.key==="source"||x.key==="actual").every(x=>!/\bsorry\b|\badmit\b|\baxiom\b|native_decide/.test(x.text)));
 ck("own13",B.api.own.length===13);
 ck("prints11",[...src.text.matchAll(/^#print axioms /gm)].length+[...actual.text.matchAll(/^#print axioms /gm)].length===11);
 return{schema:"p196-fresh36-four-fiftyone-author-comparison-v1",status:checks.every(x=>x.pass)?"STATIC_PASS_SOURCE_ONLY":"STATIC_FAILURE",checks,counts:{checks:checks.length,pass:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass).length,own:13,called:9,whole_sources:10,matched:4,unmatched:51,unmatched_original_context_incidences:B.binding.unmatched.reduce((n,x)=>n+x.context_ids.length,0),prints:11},source:src.pin,actual:actual.pin,source_map:B.api.source_map,matched_bindings:B.binding.matched,unmatched_bindings:B.binding.unmatched,old_actual_provider:B.api.called.find(x=>x.name==="caps_phase36_remaining_excluded"),native_status:"NOT_INVOKED",invocations:{comparator:0,transition:0,guard:0,Lean:0,host:0}};
}
