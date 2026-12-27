function checkRestoration(I,H){
 const out=[],eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 function sort(x){return x&&typeof x==="object"?(Array.isArray(x)?x.map(sort):Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]))):x}
 function check(name,ok){out.push({name,passed:!!ok});if(!ok)throw Error(name)}
 const base=JSON.parse(I.base_union),u=JSON.parse(I.union),p=JSON.parse(I.plan),c=JSON.parse(I.case),d=JSON.parse(I.descriptor);
 check("base114 literal prefix",u.providers.length===117&&eq(u.providers.slice(0,114),base.providers));
 check("fixed ordered extra3",eq(u.order.slice(114),d.module_order)&&eq(d.module_order,c.providers.map(x=>x.module)));
 check("union counts",base.provider_count===114&&base.source_object_files===228&&u.provider_count===117&&u.source_object_files===234);
 check("plan exact phase",p.provider_count_before===114&&p.provider_count_after===117&&p.extra_provider_count===3&&p.source_object_files_before===228&&p.source_object_files_added===6&&p.source_object_files_after===234);
 check("plan complete pins",eq(p.base_union_pin,H(I.base_union))&&eq(p.complete_union_pin,H(I.union))&&eq(p.groups[0].case_pin,H(I.case)));
 check("original context",c.original_old_module_count===114&&d.historical_context_provider_count===114&&eq(d.expected_old_objects,c.expected_old_objects));
 check("original source partition",d.original_source_packet_commit===c.original_source_packet_commit&&eq(d.original_partition,c.original_partition)&&eq(d.original,c.original));
 check("only verified receiving",d.schema==="p196-verified-original-modules-receiving-v2"&&d.status==="VERIFIED"&&d.received_original_requests===1&&["native_processes","accepted_proof_processes","ref_mutations"].every(k=>d[k]===0));
 check("single group 24 members",p.groups.length===1&&d.selected_member_count===24&&d.original_stage_receipts===9&&Object.keys(d.carrier.members).length===24);
 check("unchanged transport caps",eq(p.limits,{max_object_bytes:8388608,max_metadata_bytes:1048576,max_total_bytes:16777216}));
 check("exact measured total",p.measured_selected_and_descriptor_bytes===H(I.descriptor).bytes+Object.values(d.carrier.members).reduce((s,r)=>s+r.bytes,0)&&p.measured_selected_and_descriptor_bytes<=p.limits.max_total_bytes);
 check("selected largest object",p.measured_largest_object_bytes===6170680&&p.measured_largest_object_bytes<=p.limits.max_object_bytes);
 const available=new Map(base.providers.map(r=>[r.module,r]));let bodyReads=0,opaque=0;
 for(const [key,pin]of Object.entries(d.carrier.members)){
  const r=I.members[key];check("member immutable pin "+key,eq({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));
  check("member actual leaf "+key,r.binding.entry.sha===pin.git_blob&&r.binding.entry.size===pin.bytes&&r.metadata.sha===pin.commit&&r.metadata.tree.sha===d.carrier.tree);
  if(key.endsWith("/object")){opaque++;check("opaque not acquired "+key,r.content_read===false&&!Object.hasOwn(r,"text"))}
  else{bodyReads++;check("whole ordinary bytes "+key,eq(H(r.text),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}))}
 }
 check("exact read boundary",bodyReads===21&&opaque===3);
 for(const row of c.providers){
  const m=row.module,now=u.providers.find(x=>x.module===m),o=d.providers[m],accepted=JSON.parse(I.members[m+"/accepted_record"].text);
  check("accepted record "+m,eq(accepted,row.accepted_record)&&eq(d.accepted_records.find(x=>x.module===m),accepted));
  check("null key trace "+m,accepted.trace===null&&accepted.canonical_replay_key===null&&o.accepted_key===null&&d.canonical_keys[m]===null);
  check("selected imports "+m,eq(row.imports,o.imports)&&eq(now.imports,o.imports)&&now.restoration==="received_native8_three");
  for(const dep of row.imports){const r=available.get(dep);check("direct import "+m+" "+dep,!!r&&["source","object"].every(k=>eq({bytes:r[k].bytes,sha256:r[k].sha256},row.direct_dependency_pins[dep][k])))}
  for(const role of["source","object"]){check("accepted pair "+m+" "+role,eq({bytes:now[role].bytes,sha256:now[role].sha256},o[role]));}
  for(const kind of["compile","replay","audit"]){const r=I.members[m+"/"+kind+"_receipt"],receipt=JSON.parse(r.text),entry=accepted.stage_receipts.find(x=>x.name.endsWith("-"+kind));check("stored receipt shape "+m+" "+kind,!Object.hasOwn(receipt,"name")&&receipt.module===m&&receipt.kind===kind&&receipt.status==="PASS"&&receipt.returncode===0&&entry.sha256===H(r.text).sha256);}
  available.set(m,now);
 }
 check("final117",available.size===117&&eq([...available.keys()],u.order));
 let forward=I.baseline;for(const f of I.frames){check("frame forward "+f.id,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}
 check("ready whole forward",forward===I.restorer);
 for(const f of [...I.frames].reverse()){check("frame inverse "+f.id,forward.split(f.after).length-1===f.count);forward=forward.split(f.after).join(f.before);}
 check("ready whole inverse",forward===I.baseline);
 const helpers=s=>s.slice(s.indexOf("\ndef require("),s.indexOf("def restore("));
 check("literal ten helpers",helpers(I.restorer)===helpers(I.baseline));
 const literal=(name)=>JSON.parse(I.restorer.match(new RegExp("^"+name+" = (.*)$","m"))[1]);
 check("embedded exact pins",eq(literal("PLAN_PIN"),H(I.plan))&&eq(literal("BASE_UNION_PIN"),H(I.base_union))&&eq(literal("COMPLETE_UNION_PIN"),H(I.union))&&eq(literal("CASE_PINS")[c.case_id],H(I.case)));
 check("no acquisition or process API",!/(?:^import |^from )(?:[^\n]*\b)?(?:subprocess|requests|urllib|socket)\b|\b(?:subprocess|requests|urllib|socket)\s*[.(]/m.test(I.restorer));
 check("data only counters",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>p[k]===0));
 return {schema:"p196-next7-received-native8-three-author-checks-v1",checks_passed:out.filter(x=>x.passed).length,checks_failed:out.filter(x=>!x.passed).length,checks:out,python_invocations:0,native_processes:0,opaque_body_reads:0,original_requests:0,ref_mutations:0};
}
