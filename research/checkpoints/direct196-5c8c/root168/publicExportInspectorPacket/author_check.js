return function check(input,H) {
  const checks=[];
  const need=(id,ok,details={})=>checks.push({id,pass:!!ok,...details});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?
    Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
  const triple=p=>({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1||p.git_blob});
  const same=(a,b)=>eq(triple(a),triple(b));
  const rows=[...input.manifests,...input.custody], byPath=Object.fromEntries(rows.map(x=>[x.path,x]));
  const read=p=>JSON.parse(byPath[p].content);
  need("exact_scope_nine",input.manifests.length===9&&Object.keys(input.bindings).length===9);
  need("unique_metadata_paths",Object.keys(byPath).length===rows.length);
  for(const row of rows)need("actual_text_identity:"+row.path,eq(H.pin(row.content),row.pin));
  const results=[];
  for(const mrow of input.manifests){
    const name=mrow.path,prefix=name.slice(0,name.lastIndexOf("/")+1),m=JSON.parse(mrow.content),
      b=input.bindings[name],r=read(prefix+"LEAN_VERIFICATION.redacted.json"),
      item=r.modules[0],admitted=b.kind==="admitted";
    need("pinned_manifest:"+name,same(mrow.pin,b.manifest));
    need("schema:"+name,m.schema==="p196-public-admitted-evidence-v1");
    need("wire_identity:"+name,H.sha256(H.utf8(JSON.stringify(canonical(m))))===b.canonical_wire_sha256);
    need("wire_raw_distinction:"+name,b.canonical_wire_sha256!==mrow.pin.sha256);
    need("single_target_scope:"+name,eq(m.target_order,[b.module])&&eq(m.admitted_modules,admitted?[b.module]:[])&&m.provider_file_exports===0);
    need("exact_transport_limits:"+name,m.raw_chunk_bytes===32768&&m.maximum_record_bytes===600000&&m.maximum_wire_bundle_bytes===16777216);
    need("file_count_order_roles:"+name,m.file_count===m.files.length&&m.file_count===(admitted?5:1)&&
      eq(m.files.map(x=>x.file_index),m.files.map((_,i)=>i))&&
      eq(m.files.map(x=>x.role),admitted?["complete_public_receipt","compile_log","default_replay_log","full_literal_audit_log","admitted_leaf_object"]:["complete_public_receipt"]));
    need("chunk_byte_totals:"+name,m.files.reduce((s,x)=>s+x.bytes,0)===m.total_raw_bytes&&m.files.reduce((s,x)=>s+x.chunk_count,0)===m.total_chunks&&m.files.every(x=>x.chunk_count===Math.max(1,Math.ceil(x.bytes/32768))));
    need("flat_receipt_join:"+name,m.files[0].path==="public/LEAN_VERIFICATION.redacted.json"&&
      same(m.files[0],m.public_receipt)&&same(m.files[0],b.receipt)&&same(b.receipt,byPath[prefix+"LEAN_VERIFICATION.redacted.json"].pin));
    need("original_receipt_scope:"+name,r.schema===b.receipt_schema&&r.status===b.receipt_status&&
      eq(r.target_order,[b.module])&&eq(r.accepted_modules,m.admitted_modules)&&r.modules.length===1&&
      item.module===b.module&&item.accepted===admitted&&item.status===b.item_status);
    need("original_clock_identity:"+name,r.github.GITHUB_RUN_ID===String(b.original_run_id)&&r.github.GITHUB_SHA===b.original_head&&r.github.GITHUB_RUN_ATTEMPT==="1");
    need("original_zero_provider_execution:"+name,["accepted_source_recompilations_started","accepted_provider_replays_started","accepted_provider_stage_reruns_started","provider_reconstruction_attempts"].every(k=>r[k]===0)&&r.provider_verification_is_repeated===false&&r.runtime_inputs_unchanged===true&&eq(r.final_input_integrity_errors,[]));
    for(const [base,pin]of Object.entries(b.custody))need("custody_pin:"+prefix+base,same(pin,byPath[prefix+base].pin));
    for(const [base,pin]of Object.entries(b.auxiliary))need("auxiliary_pin:"+prefix+base,same(pin,byPath[prefix+base].pin));
    need("literal_query_scope:"+name,item.source_query_count===b.source_queries&&item.full_audit_query_count===b.audit_queries&&item.full_literal_declarations===b.literal_declarations);
    const stages=r.stages.slice(item.stage_offset);
    let disposition,parts=0,raw=0;
    if(admitted){
      const a=read(prefix+"ROOT_COMPONENT_ADMISSION.json"),i=read(prefix+"ROOT_INTAKE_CHECKS.json"),o=a.object;
      disposition=a.status;parts=o.parts.length;raw=o.bytes;
      need("admission_status:"+name,a.schema==="p196-root797-actual-native-component-admission-v1"&&a.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&a.module===b.module&&a.conjecture_status==="UNRESOLVED");
      need("admission_wire_receipt:"+name,a.public_export_manifest_sha256===b.canonical_wire_sha256&&same(a.public_receipt,m.public_receipt)&&same(a.original_receipt,m.original_receipt));
      need("native_three_stages:"+name,eq(stages.map(x=>x.kind),["compile","default_replay","full_literal_audit"])&&stages.every(s=>s.returncode===0&&s.protected_unchanged===true)&&eq(a.native.three_stages,stages.map(s=>({kind:s.kind,seconds:s.stage_elapsed_seconds})))&&eq(a.native.three_stages,i.stage_seconds)&&a.native.run_id===b.original_run_id&&a.native.head===b.original_head);
      need("actual_log_pin_joins:"+name,stages.every((s,n)=>s.log.path===m.files[n+1].path&&s.log.bytes===m.files[n+1].bytes&&s.log.sha256===m.files[n+1].sha256&&s.log.permissions===420));
      need("object_metadata_join:"+name,same(o,m.files[4])&&eq(i.object,m.files[4])&&o.bytes===item.compiled_object.bytes&&o.sha256===item.compiled_object.sha256);
      need("canonical_base64_size:"+name,o.encoding==="base64"&&o.parts.reduce((s,p)=>s+p.bytes,0)===4*Math.ceil(o.bytes/3));
      need("exact_ordered_part_scope:"+name,o.parts.every((p,n)=>p.order===n+1&&p.path===prefix+"objects/"+b.module+"/part-"+String(n+1).padStart(4,"0")+".b64.txt"&&p.mode==="100644"&&p.bytes>0&&p.bytes<=262144&&p.bytes%4===0&&(n+1===o.parts.length||p.bytes===262144)));
      need("complete_original_intake:"+name,i.status==="PASS_ROOT_INDEPENDENT_ACTUAL_RECEIPT_AND_OUTPUT_BINDINGS"&&i.counts.failed===0&&i.counts.checks===i.checks.length&&i.checks.every(x=>x.pass===true)&&i.counts.leaf_stages===3&&i.full_conjecture==="UNRESOLVED");
      need("intake_query_log_joins:"+name,eq(i.queries.map(x=>x.kind),["source","audit"])&&same(i.queries[0].whole_log,m.files[1])&&same(i.queries[1].whole_log,m.files[3])&&i.queries[0].events.length===b.source_queries&&i.queries[1].events.length===b.audit_queries);
      need("provider_bound_preserved:"+name,a.accepted_providers.count===b.accepted_provider_count&&a.accepted_providers.compile===0&&a.accepted_providers.replay===0&&r.restored_accepted_objects.length===b.accepted_provider_count);
    }else{
      need("zero_admission_stage:"+name,stages.length===1&&stages[0].kind==="compile"&&stages[0].returncode!==0&&stages[0].protected_unchanged===true&&!("compiled_object"in item));
      if(b.kind==="failed"){
        const f=read(prefix+"ROOT_ACTUAL_FAILURE.json");
        disposition=f.status;
        need("failed262_disposition:"+name,f.status==="REJECTED_NO_ADMISSION"&&f.run===b.original_run_id&&f.head===b.original_head&&same(f.receipt,m.public_receipt)&&f.conjecture_status==="UNRESOLVED");
        need("actual_failed_log_bytes:"+name,same(f.failed_source_log,byPath[prefix+"SOURCE_FAILURE.log"].pin)&&f.failed_source_log.bytes===stages[0].log.bytes&&f.failed_source_log.sha256===stages[0].log.sha256);
      }else{
        const d=read(prefix+"ROOT_DIAGNOSTIC_INTAKE.json"),marker=byPath[prefix+"DECLARATION_PROGRESS.jsonl"];
        disposition="REJECTED_DIAGNOSTIC_ZERO_ADMISSION";
        need("diagnostic_disposition:"+name,d.status==="EXACT_DIAGNOSTIC_PROGRESS_LOCALIZED_ZERO_ADMISSION"&&d.checks===d.rows.length&&d.rows.every(x=>x.pass===true)&&d.conjecture==="UNRESOLVED"&&item.marked_object_reuse_allowed===false&&item.default_replay_status==="UNRUN_BY_DIAGNOSTIC_POLICY"&&item.full_literal_audit_status==="UNRUN_BY_DIAGNOSTIC_POLICY");
        need("actual_diagnostic_marker_bytes:"+name,same(d.marker,marker.pin)&&eq(JSON.parse(marker.content.trimEnd().split("\n").at(-1)),d.last_record));
      }
    }
    results.push({path:name,kind:b.kind,recorded_original_disposition:disposition,original_run_id:b.original_run_id,object_parts:parts,decoded_raw_bytes_declared:raw});
  }
  return {schema:"p196-public-export-inspector-author-check-v1",checks,counts:{checks:checks.length,failed:checks.filter(x=>!x.pass).length},cases:results,
    python_ast:"NOT_RUN_HOST_OFFLINE",python_fixtures:"NOT_RUN_HOST_OFFLINE",
    actual_object_part_decode:"NOT_RUN_BY_AUTHOR; REQUIRED_BY_REPAIR_JOB_TEST",
    actual_admitted_log_body_rehash:"NOT_RUN_BY_AUTHOR; REQUIRED_BY_REPAIR_JOB_TEST",
    native_actions:0,proofs_replayed:0,main_auditor_edited:false};
};