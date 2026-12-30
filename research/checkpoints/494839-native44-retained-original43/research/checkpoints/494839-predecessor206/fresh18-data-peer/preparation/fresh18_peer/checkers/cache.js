function checkFresh18Cache(p,H){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass});
 const prior=p.late.value,cache=p.cache.value,keys=new Set(),bad=[],counts={records:0,complete_record_equal:0,source_join:0,unique_key:0,inlet_phase_shape:0};
 ck("late_result_complete",prior.status==="COMPLETE");
 ck("exact_7454_edges",prior.edges.length===7454&&cache.records.length===7454&&cache.record_count===7454);
 ck("source_pin",eq(cache.source,p.late.pin));ck("source_input_pin",eq(cache.source_input,p.lateInput.pin));
 ck("cache_no_recalculation_claim",cache.physical_evaluations===0&&cache.guard_evaluations===0);
 const expected=[];
 for(let j=0;j<prior.edges.length;j++){
  const e=prior.edges[j],n=prior.nodes[e.source_id],r=cache.records[j];
  const want={key:e.phase+"|"+n.prefix.join(",")+"|"+e.eta,phase:e.phase,prefix:n.prefix,eta:e.eta,raw:e.raw,destination:e.destination,partial_edge:e.partial_edge,target_guard:e.target_guard,original_edge_id:e.id,original_source_id:e.source_id};
  const result={complete_record_equal:eq(r,want),source_join:e.id===j&&n.id===e.source_id&&n.phase===e.phase,unique_key:!keys.has(want.key),inlet_phase_shape:(e.eta===0||e.eta===1)&&53<=e.phase&&e.phase<=68&&typeof e.partial_edge.value==="boolean"&&typeof e.target_guard.value==="boolean"};
  keys.add(want.key);counts.records++;
  for(const [k,v] of Object.entries(result))if(v)counts[k]++;
  if(Object.values(result).some(x=>!x))bad.push({index:j,key:want.key,result});
  expected.push(want);
 }
 const full={schema:"p196-late162-frozen-bit-record-cache-v1",source:p.late.pin,source_input:p.lateInput.pin,record_count:7454,physical_evaluations:0,guard_evaluations:0,records:expected};
 const raw=JSON.stringify(full,null,2)+"\n",pin=H.pin(raw);
 ck("whole_expected_cache_bytes",raw===p.cacheText);ck("whole_expected_cache_pin",eq(pin,p.cache.pin));ck("record_checks_all_pass",bad.length===0&&counts.records===7454);
 return {schema:"p196-fresh18-original-cache-copy-comparison-v1",source:p.late.pin,source_input:p.lateInput.pin,cache:p.cache.pin,expected_cache_pin:pin,checks,record_checks:counts,record_failures:bad,summary:{checks:checks.length+counts.records*4,pass:checks.filter(x=>x.pass).length+counts.complete_record_equal+counts.source_join+counts.unique_key+counts.inlet_phase_shape,fail:checks.filter(x=>!x.pass).length+bad.reduce((n,r)=>n+Object.values(r.result).filter(v=>!v).length,0)},method:"Reconstruct the complete cache from original edge and source-node fields only; no physical, guard, carry, reachability or feasibility evaluation.",subject_evaluations:0};
}
