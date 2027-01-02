function checkH10TransportEnvelope(d,b,H){
 const rows=[],ck=(n,p)=>{if(!p)throw Error(n);rows.push(n);},eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const t=JSON.parse(d.target),m=JSON.parse(d.manifest),p=JSON.parse(d.protocol),budget=JSON.parse(d.budget),map=JSON.parse(d.input_map),delta=JSON.parse(d.envelope_delta);
 for(const f of delta.files){
  ck("delta original identity "+f.role,eq(f.before,H(b[f.role].text)));
  ck("delta current identity "+f.role,eq(f.after,H(d[f.role])));
  const s=f.span,old=b[f.role].text,now=d[f.role];
  ck("delta complete before "+f.role,old.slice(s.start,s.end)===s.before);
  ck("delta forward "+f.role,old.slice(0,s.start)+s.after+old.slice(s.end)===now);
  ck("delta inverse "+f.role,now.slice(0,s.start)+s.before+now.slice(s.start+s.after.length)===old);
 }
 for(const[k,v]of Object.entries(map.current))ck("complete current input "+k,eq(v,H(d[k])));
 ck("envelope binds controller delta",eq(delta.controller_delta,H(d.delta)));
 ck("envelope binds new protocol",eq(delta.new_protocol,H(d.protocol)));
 ck("protocol operative pins",eq(p.controller,H(d.controller))&&eq(p.prepared_manifest,H(d.manifest))&&eq(p.target,H(d.target)));
 ck("protocol original qualification",eq(p.original_PASS_receipt,t.receipt)&&eq(p.Root_adoption,t.adoption)&&eq(p.exact_raw_object,t.object));
 ck("protocol true prefix qualification",p.original_qualification.module===t.module&&p.original_qualification.original_type_assertions===undefined&&p.original_qualification.complete_imported_type_assertions===t.original_type_assertions&&p.original_qualification.inline_axiom_reports===0&&p.original_qualification.imported_axiom_reports===0);
 ck("protocol original entry kind",p.original_qualification.original_entry_kind===t.original_entry_kind&&p.original_qualification.current_binding_fields===t.original_binding_fields);
 ck("protocol preserves actual continuation history",t.part===2?p.original_qualification.continuation_history===null:eq(p.original_qualification.continuation_history,{old_native_entries:0,current_native_entries:1,recursive_continuation:false}));
 ck("protocol inherited resource limits",eq(p.literal_limits,m.limits)&&eq(budget.limits,m.limits));
 ck("protocol exact chunk accounting",p.raw_chunks===t.raw_chunk_count&&p.last_chunk_bytes===t.last_chunk_bytes&&p.frame_count===t.raw_chunk_count+3);
 ck("budget byte values",budget.source_bytes===t.source.bytes&&budget.raw_object_bytes===t.object.bytes&&budget.ZIP_bytes===t.outer_archive.bytes&&budget.gzip_package_bytes===t.package.bytes);
 ck("budget exact chunk/frame values",budget.raw_chunk_count===t.raw_chunk_count&&budget.last_chunk_bytes===t.last_chunk_bytes&&budget.total_output_frames===t.raw_chunk_count+3&&budget.maximum_raw_capacity===1048576);
 ck("budget exact four metadata/redirect requests",budget.planned_GETs.length===4&&eq(budget.planned_GETs.map(x=>x.authenticated),[true,true,true,false])&&budget.planned_GETs[0].maximum_bytes===1048576&&budget.planned_GETs[1].maximum_bytes===1048576&&budget.planned_GETs[2].maximum_bytes===t.outer_archive.bytes&&budget.planned_GETs[3].maximum_bytes===t.outer_archive.bytes);
 ck("protocol fixed decoder and request addendum",eq(p.decoder.identity,b.basis_root_decoder.identity)&&eq(p.decoder.request_addendum,b.basis_request_addendum.identity));
 ck("protocol exact raw object destination",p.paths.object===t.prefix+"/"+t.object_member);
 ck("protocol all action values honestly pending",Object.values(p.pending).every(v=>v===null)&&Object.values(p.preparation).every(v=>v===0));
 ck("budget no acquisition/native credit",budget.transport_preparation_requests===0&&budget.original_job_log_endpoint_reads===0&&budget.physical_availability_pending===true);
 return{schema:"P196_H10_RAW_TRANSPORT_ENVELOPE_CHECKS_V1",part:t.part,checks:rows.length,passed:rows.length,rows,failures:[],Python_executions:0,artifact_requests:0};
}
