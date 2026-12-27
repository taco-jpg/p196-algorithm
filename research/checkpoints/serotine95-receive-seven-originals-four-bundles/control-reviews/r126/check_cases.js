function checkReceiverCases(I,H){
 const out=[],c=(name,pass)=>out.push({name,pass:!!pass}),norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),peq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob,J=p=>JSON.parse(I.files[p].content),S=p=>I.files[p].content;
 const plan=J("RECEIVE_PLAN.json"),U=Object.fromEntries(J("saved-inputs/PROVIDER_UNION94.json").providers.map(p=>[p.module,p])),ids=[[51978201218,17924315699],[51965385590,17918488547],[52119975011,17979653518],[52137135594,17986867919]],all=[],counts=[];let full=0,stageCount=0;
 for(let g=0;g<4;g++){
  const row=plan.cases[g],x=J(row.path),id=x.case_id,o=x.original,l=x.limits;
  c("case_pin:"+id,peq(H(S(row.path)),row.pin)&&peq(row.pin,plan.input_pins[row.path]));
  c("exact_original_id:"+id,eq([o.run_id,o.artifact_id],ids[g])&&o.run_attempt===1&&id==="run-"+o.run_id);
  c("original_scope_pin:"+id,peq(H(S("cases/"+id+"/ORIGINAL_SCOPE.json")),x.original_scope_pin)&&eq(J("cases/"+id+"/ORIGINAL_SCOPE.json"),x.original_scope));
  c("root_latch_and_closed_log:"+id,x.archive_latch.owner==="Root95"&&x.archive_latch.state==="UNREQUESTED0"&&x.archive_latch.requests===0&&x.archive_latch.maximum_requests===1&&x.original_terminal_latch==="CLOSED_SPENT1"&&x.saved_parser_latch==="CLOSED_SPENT1");
  c("frozen_archive_caps:"+id,l.max_zip_bytes===o.zip_bytes&&l.max_tar_gzip_bytes===o.tar_bytes&&l.max_zip_uncompressed_bytes===o.tar_bytes&&/^[0-9a-f]{64}$/.test(o.zip_sha256)&&/^[0-9a-f]{64}$/.test(o.tar_sha256));
  c("bounded_archive_dimensions:"+id,l.max_zip_members===32&&l.max_tar_members===4096&&l.max_total_uncompressed_bytes===134217728&&l.max_metadata_bytes===1048576);
  c("individual_object_cap:"+id,l.max_object_bytes===Math.max(...x.providers.map(p=>p.object.bytes)));
  c("historical_context_count:"+id,x.original_old_module_count===[6,5,93,94][g]&&Object.keys(x.expected_old_objects).length===x.original_old_module_count);
  c("per_group_output_prefix:"+id,x.output_prefix===plan.output_prefix+"/"+id);
  c("shared_member_paths:"+id,eq(x.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
  let saved,savedStages=[],partition;
  if(g<2){const a=J("saved-inputs/accepted-evidence/"+id+"/ORIGINAL_ACCEPTANCE.json");saved=a.accepted;savedStages=a.stages;partition=a.partition;c("saved_identity:"+id,a.transcript_valid===true&&eq(a.identity,{head:o.head,run_id:o.run_id,job_id:o.job_id,run_attempt:o.run_attempt}));}
  else if(g===2){const a=J("saved-inputs/accepted-evidence/"+id+"/ORIGINAL_ACCEPTANCE.json");saved=a.original_full_receipts;partition=a.partition;c("saved_identity:"+id,a.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&eq(a.identity,{head:o.head,run_id:o.run_id,job_id:o.job_id,run_attempt:o.run_attempt}));c("original93_objects",eq(J("saved-inputs/accepted-evidence/"+id+"/PARSER_STATIC_INPUTS.json").expectedOldObjects,x.expected_old_objects));}
  else{const a=J("saved-six-result/ACCEPTED_THEOREMS.json");saved=a.map(p=>p.original_acceptance);partition=J("saved-six-result/PARTITION.json");c("saved_174_identity",a.length===1&&eq(a[0].original_identity,{head:o.head,run_id:o.run_id,job_id:o.job_id,run_attempt:o.run_attempt}));c("original94_objects",Object.entries(x.expected_old_objects).every(([m,p])=>U[m]&&eq(p,{bytes:U[m].object.bytes,sha256:U[m].object.sha256})));}
  c("all_saved_accepted_records:"+id,eq(saved,x.original_accepted_records));c("exact_accepted_partition:"+id,eq(partition,x.original_partition));
  const historic=Object.fromEntries(JSON.parse(I.external_files.baseline_original_six.content).accepted.map(p=>[p.module,{bytes:p.source_bytes,sha256:p.source_sha256}]));const accepted=Object.fromEntries(saved.map(p=>[p.module,p])),available=Object.fromEntries(Object.keys(x.expected_old_objects).map(m=>[m,{source:U[m]?{bytes:U[m].source.bytes,sha256:U[m].source.sha256}:historic[m],object:x.expected_old_objects[m]}])),sourceMap=Object.fromEntries(x.original_scope.targets.map(p=>[p.module,p.source_sha256]));
  let previous=0;const wanted=Object.fromEntries(Object.values(x.shared_member_paths).map(p=>[p,1048576]));
  for(const p of x.providers){
   const m=p.module,n=p.original_target_index,short=m.split(".").at(-1),src=S("cases/"+id+"/sources/"+short+".lean.txt"),aud=S("cases/"+id+"/audits/"+short+".lean.txt"),r=p.accepted_record;
   c("original_topological_position:"+m,Number.isInteger(n)&&n>previous&&x.original_scope.targets[n-1].module===m);previous=n;
   c("complete_selected_source_audit:"+m,peq(H(src),p.source)&&peq(H(aud),p.audit));
   c("literal_saved_acceptance:"+m,eq(r,accepted[m])&&r.status==="STANDALONE_ACCEPTED_MODULE");
   c("accepted_origin_object:"+m,r.source_commit===o.head&&r.original_source_packet_commit===x.original_source_packet_commit&&r.source_bytes===p.source.bytes&&r.source_sha256===p.source.sha256&&eq(r.object,p.object));
   c("literal_null_authority:"+m,r.trace===null&&r.canonical_replay_key===null&&r.canonical_verifier_invoked===false&&r.ledger_written===false&&p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
   c("no_accepted_replay_credit:"+m,r.old_module_builds===0&&r.old_module_replays===0&&r.old_mathematical_credit===0);
   c("exact_checker_context:"+m,r.dependency_context_sha256===x.dependency_context_sha256&&r.checker.sha256===x.runtime.checker_sha256);
   const imports=src.split("\n").map(s=>s.trim()).filter(s=>s.startsWith("import ")).map(s=>s.slice(7));
   c("literal_imports:"+m,eq(imports,p.imports)&&new Set(imports).size===imports.length&&eq(Object.keys(p.direct_dependency_pins).sort(),[...imports].sort()));
   c("projected_dependency_pins:"+m,imports.every(d=>available[d]&&eq(available[d],p.direct_dependency_pins[d])));
   c("full_endpoint_names:"+m,eq(r.endpoints,p.endpoints)&&eq(p.full_type.endpoints,p.endpoints)&&r.explicit_imported_types===p.endpoints.length&&eq(Object.keys(p.full_type.full_public_types).sort(),[...p.endpoints].sort()));
   c("original_axioms:"+m,eq(Object.keys(r.observed_axioms).sort(),[...p.endpoints].sort())&&Object.values(r.observed_axioms).every(a=>new Set(a).size===a.length&&a.every(t=>["Classical.choice","Quot.sound","propext"].includes(t))));
   const ex=[...aud.matchAll(/^example\b/gm)].map(z=>aud.slice(z.index+7,aud.indexOf(":=",z.index+7)).trim());
   for(const[e,t]of Object.entries(p.full_type.full_public_types)){const sn=e.split(".").at(-1),pos=src.indexOf("theorem "+sn),a=pos+8+sn.length;c("literal_full_type:"+e,pos>=0&&src.slice(a,src.indexOf(":=",a)).trim()===t.trim()&&ex.includes(t.trim()));}
   const path=m.replaceAll(".","/"),paths={source:"actual-target-files/"+path+".lean",object:"actual-target-files/"+path+".olean",audit:"original-target-inputs/"+m+"/audit.lean.txt",accepted_record:"accepted-modules/"+m+".json"};
   for(const kind of["compile","replay","audit"])paths[kind+"_receipt"]="stages/"+String(n).padStart(2,"0")+"-"+kind+".json";
   c("exact_member_paths:"+m,eq(paths,p.member_paths));c("noncolliding_member_roles:"+m,Object.values(paths).every(p=>wanted[p]===undefined)&&new Set(Object.values(paths)).size===7);
   for(const[role,path]of Object.entries(paths))wanted[path]=["source","object","audit"].includes(role)?p[role].bytes:1048576;
   c("three_original_receipt_pins:"+m,r.stage_receipts.length===3&&r.stage_receipts.every((s,i)=>s.name===String(n).padStart(2,"0")+"-"+["compile","replay","audit"][i]&&s.status==="PASS"&&/^[0-9a-f]{64}$/.test(s.sha256)));
   c("saved_stage_metadata_binding:"+m,g<2?eq(p.saved_stage_records,savedStages.filter(s=>s.module===m&&["compile","replay","audit"].includes(s.kind)).map(({name,...stage})=>stage)):p.saved_stage_records.length===0);
   const before=Object.fromEntries(x.original_scope.targets.map((p,i)=>[p.module,i<n-1&&accepted[p.module]?accepted[p.module].object:null])),after={...before,[m]:p.object};
   for(const s of p.saved_stage_records){c("saved_success_and_maps:"+m+"/"+s.kind,s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.warning_seen===false&&s.timed_out===false&&s.interrupted===false&&eq(s.source_hashes_before,sourceMap)&&eq(s.source_hashes_after,sourceMap)&&eq(s.object_hashes_before,s.kind==="compile"?before:after)&&eq(s.object_hashes_after,after));c("saved_direct_objects:"+m+"/"+s.kind,eq(s.direct_dependency_bindings,Object.fromEntries(imports.map(d=>[d,available[d].object]))));}
   available[m]={source:{bytes:p.source.bytes,sha256:p.source.sha256},object:p.object};all.push(m);full+=p.endpoints.length;stageCount+=r.stage_receipts.length;
  }
  c("exact_selected_count_and_aggregate_cap:"+id,Object.keys(wanted).length===x.selected_member_count&&x.selected_member_count===3+7*x.providers.length&&Object.values(wanted).reduce((a,b)=>a+b,0)===l.max_selected_total_bytes);counts.push(x.selected_member_count);
 }
 c("seven_distinct_modules_in_order",eq(all,plan.module_order)&&new Set(all).size===7);
 c("exact9_endpoints21_stages61_members",full===9&&stageCount===21&&eq(counts,[24,10,17,10]));
 return out;
}
