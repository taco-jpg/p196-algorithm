return function classifyFixed99ReportedStatuses(H,packRaw,Q,R,S){
 const expected=[199,217,274,327,466,546,589,744,771,815,1273,1290,1704,2000,2350,2465,2707,2968,2992,3072,3111,3205,3313,3507,3520,3539,3543,3650,3828,3843,3907,3980,4015,4109,4348,4404,4528,4566,4615,4630,4638];
 const summaryIDs=new Set([199,466,546,589,2707,3313,3650,3828,4348,4528]),reviewIDs=new Set([1704,3539,4404,4615,4638]),queueIDs=new Set([744,2968,3543]);
 const P=JSON.parse(packRaw),checks=[],seen=new Set(),events=[],reviews=[],queues=[],completions=[],inputs=[],families={};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(label,ok){if(!ok)throw Error(label);checks.push(label);}
 function joinSource(source,label){
  const sha=typeof source==="string"?source:source.git_blob,bytes=typeof source==="object"?source.bytes:undefined;
  check(label+":source-sha",/^[0-9a-f]{40}$/.test(sha));
  const q=Q.tuples.filter(x=>x.tuple[2]===sha&&(bytes===undefined||x.tuple[3]===bytes));
  check(label+":unique-typed-source-if-selected",q.length<=1);
  if(!q.length)return{reported_identity:source,source_in_fixed99_version_domain:false,current_path:null,whole_source_authenticated_by_this_slice:false,qualification:"The exact source is named by the complete original status record but is outside this fixed interval version domain. No current source-body, route or canonical acceptance is inferred."};
  const r=R.contents.filter(x=>x.query_index===q[0].index),s=S.filter(x=>x.identity.git_blob===sha);
  check(label+":one-current-route",r.length===1&&equal(r[0].tuple,q[0].tuple));
  check(label+":whole-source",s.length===1&&s[0].identity.bytes===q[0].tuple[3]);
  if(typeof source==="object"&&source.sha256)check(label+":source-sha256",s[0].identity.sha256===source.sha256);
  return{query_index:q[0].index,identity:s[0].identity,typed_tuple:q[0].tuple,current_path:r[0].path,original_paths:q[0].original_paths,version_indexes:q[0].version_indexes,source_projection_qualification:s[0].qualification};
 }
 check("whole-record-domain",Array.isArray(P.records)&&P.records.length===41);
 for(const r of P.records){
  const q=r.query_index,label="record:"+q;check(label+":unique",expected.includes(q)&&!seen.has(q));seen.add(q);
  check(label+":whole-pin",equal(H.pin(r.complete_utf8),r.identity));
  const qr=Q.tuples.find(x=>x.index===q),rr=R.contents.find(x=>x.query_index===q);
  check(label+":query-tuple",qr&&qr.tuple[2]===r.identity.git_blob&&qr.tuple[3]===r.identity.bytes);
  check(label+":route",rr&&rr.path===r.current_path&&equal(rr.tuple,qr.tuple));
  check(label+":original-paths",equal(r.original_paths,qr.original_paths));
  const o=JSON.parse(r.complete_utf8),input={query_index:q,identity:r.identity,current_path:r.current_path,original_paths:r.original_paths};
  inputs.push(input);
  if(summaryIDs.has(q)){
   check(label+":summary",o.schema===(q===2707?"FFBA_PADDED_ZERO_ENTRY_CONTINUATION_RESULT_V1":q===4528?"FFBA_TRANSPORT_ZERO_ENTRY_CONTINUATION_RESULT_V1":"FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1")&&Array.isArray(o.targets));
   for(const key of ["accepted_provider_compiles","accepted_provider_replays","verified_existing_canonical_modules","canonical_new_mathematics_credit","p196_impossibility_claims"])check(label+":"+key,o[key]===0);
   let passedAudits=0;
   for(let i=0;i<o.targets.length;i++){
    const t=o.targets[i],eLabel=label+":target:"+i;
    check(eLabel+":known-status",["PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS","COMPILE_OR_INLINE_AUDIT_REJECTED","UNENTERED_BLOCKED"].includes(t.status));
    check(eLabel+":invocations",t.invocations===(t.status==="UNENTERED_BLOCKED"?0:1));
    const copy={};for(const [k,v]of Object.entries(t))if(k!=="original_entry")copy[k]=v;
    if(t.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS")passedAudits+=t.expected_public_theorem_audits;
    const event={input,summary_run:o.run_id,summary_head:o.head,summary_status:o.status,target_index:i,complete_target_fields_except_original_entry:copy,original_entry_field_present:Object.prototype.hasOwnProperty.call(t,"original_entry"),original_entry_selector:{input:r.identity,json_pointer:"/targets/"+i+"/original_entry"},source:joinSource(t.source,eLabel),qualification:"Exact original final-summary claim. Target-result bodies, compiler streams and independent object evidence are not newly acquired by this classifier. Provider-zero counters do not mean that the selected target was uninvoked. No current canonical or native acceptance."};
    events.push(event);(families[t.module]??=[]).push({record_query_index:q,target_index:i,source:t.source,status:t.status,run:o.run_id});
   }
   check(label+":passed-audit-count",passedAudits===o.verified_public_theorem_audits);
  }else if(reviewIDs.has(q)){
   check(label+":review",typeof o.schema==="string"&&typeof o.status==="string");
   if(Object.prototype.hasOwnProperty.call(o,"native_entries_at_review"))check(label+":zero-native",o.native_entries_at_review===0);
   reviews.push({input,complete_original_review:o,qualification:"Source, control or freeze review only. Its original authority is not a current execution or acceptance grant."});
  }else if(queueIDs.has(q)){
   check(label+":queue-status",o.status==="PARTIAL_OR_FAILED_QUEUE_PRESERVED"&&o.automatic_retry===false&&o.provider_builds===0&&o.provider_replays===0);
   queues.push({input,complete_original_completion:o,qualification:"Complete original queue-completion statement. Per-source outcome distinctions are retained independently."});
  }else{
   check(label+":source-completion",typeof o.accepted==="boolean"&&o.provider_executions===0&&typeof o.module==="string");
   check(label+":exact-status",o.status===(o.accepted?"PASS_LOCAL_ALL_FOUR_GATES":"FAILED_OR_INCOMPLETE_PRESERVED"));
   check(label+":stage-count",o.actual_stages===(o.accepted?4:1)&&o.started_stages===o.actual_stages);
   completions.push({input,complete_original_completion:o,source:joinSource(o.source,label),qualification:"Original compact completion records the status and stage count. The referenced full result and source-consumption records are retained as exact identities; this classifier does not claim a new full-result or native replay."});
  }
 }
 check("complete-ordered-inputs",equal([...seen].sort((a,b)=>a-b),expected));
 const ffbaCounts={};for(const e of events){const s=e.complete_target_fields_except_original_entry.status;ffbaCounts[s]=(ffbaCounts[s]||0)+1;}
 check("event-domain",events.length===24&&reviews.length===5&&completions.length===23&&queues.length===3);
 return{schema:"p196.fixed99.reported-status-classification.v1",status:"PASS_EXACT_SOURCE_IDENTITY_AND_REPORTED_STATUS_JOINS",inputs:{whole_pack:H.pin(packRaw),query:H.pin(JSON.stringify(Q,null,2)+"\n"),route_records:R.contents.length,source_projections:S.length},complete_inputs:inputs,FFBA_events:events,FFBA_module_version_histories:families,source_control_reviews:reviews,direct_source_completions:completions,direct_queue_completions:queues,counts:{whole_records:41,whole_original_bytes:P.records.reduce((n,r)=>n+r.identity.bytes,0),FFBA_targets:events.length,FFBA_statuses:ffbaCounts,FFBA_source_only_reviews:reviews.length,direct_source_records:completions.length,direct_reported_passes:completions.filter(x=>x.complete_original_completion.accepted).length,direct_reported_failures:completions.filter(x=>!x.complete_original_completion.accepted).length,direct_partial_queues:queues.length,conditions:checks.length},current_canonical_acceptance:false,new_native_invocations:0,new_original_endpoint_requests:0,checks};
};