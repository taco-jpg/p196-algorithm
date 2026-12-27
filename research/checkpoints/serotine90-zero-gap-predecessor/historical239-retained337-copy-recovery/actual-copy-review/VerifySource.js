"use strict";
/* Source/constructor correspondence only; never calls the actual-output verifier. */
function verifyCopy337RecoveryActualSource(input,U) {
  const checks=[],failures=[];
  const need=(ok,label)=>{if(!ok)throw Error(label);};
  const check=(ok,label)=>{(ok?checks:failures).push(label);};
  const same=(a,b)=>U.equalLosslessValues(a,b);
  const parse=x=>U.parseLosslessJSON(x).value;
  const identity=x=>U.rawIdentity(U.utf8Encode(x,U.LIMITS.logical_record_bytes));
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,git:r.git_blob||r.computed_git_blob});
  const matches=(a,b)=>same(pin(a),pin(b));
  const has=(s,parts)=>parts.every(p=>s.includes(p));
  const section=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i+a.length);
    need(i>=0&&j>i,"Missing exact source section");return s.slice(i,j);};
  need(input.schema==="p196-copy337-recovery-actual-source-review-input-v1","Source input schema");
  check(identity(input.utility.raw).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"
    &&matches(identity(input.utility.raw),input.utility.record),"Pinned canonical byte utility");
  for(const [key,row]of Object.entries(input.sources))
    check(matches(identity(row.raw),row.record),"Whole frozen source or prior evidence: "+key);
  for(const [key,row]of Object.entries(input.references))
    check(matches(identity(row.raw),row.record),"Whole immutable source reference: "+key);
  check(matches(identity(input.inverse.raw),input.inverse.record),"Whole complete inverse identity");
  const inv=parse(input.inverse.raw);
  check(inv.pairs.length===2&&inv.complete_pairs===2&&inv.positioned_stages===46&&inv.positioned_spans===46,
    "Two complete old/new pairs with46 exact positioned line spans");
  for(const p of inv.pairs){
    check(matches(identity(p.before),p.before_record)&&matches(identity(p.after),p.after_record),
      "Complete pair identities: "+p.key);
    let current=p.before;
    for(const [number,s]of p.stages.entries()){
      need(matches(identity(current),s.before)&&s.positions.length===1,"Exact stage before identity");
      const pos=s.positions[0];
      need(pos.before_offset===pos.after_offset&&current.slice(pos.before_offset,pos.before_offset+s.old.length)===s.old,
        "Exact forward span");
      current=current.slice(0,pos.before_offset)+s.new+current.slice(pos.before_offset+s.old.length);
      check(matches(identity(current),s.after),"Exact positioned change "+p.key+" "+(number+1));
    }
    check(current===p.after,"Whole forward reconstruction: "+p.key);
    for(const s of p.stages.slice().reverse()){
      need(matches(identity(current),s.after),"Exact reverse before identity");
      const pos=s.positions[0].after_offset;
      need(current.slice(pos,pos+s.new.length)===s.new,"Exact reverse span");
      current=current.slice(0,pos)+s.old+current.slice(pos+s.new.length);
      need(matches(identity(current),s.before),"Exact reverse result identity");
    }
    check(current===p.before,"Whole inverse reconstruction: "+p.key);
  }
  const vp=inv.pairs.find(x=>x.key==="actual_verifier"),tp=inv.pairs.find(x=>x.key==="null_input_template");
  const old=vp.before,v=vp.after,oldT=parse(tp.before),t=parse(tp.after);
  check(vp.before_record.computed_git_blob==="735524c6e961cef4f615b63fe03a8cf63ff654b6"
    &&vp.after_record.computed_git_blob==="2f27234964aacad172668d4c3875ce7b92cba151",
    "Unchanged old verifier and exact published recovery verifier");
  check(tp.before_record.computed_git_blob==="1985173ba8727ddb361c0fcf9ae13a8084feedac"
    &&tp.after_record.computed_git_blob==="15f0ca09db2675ac65aa11043911fde28d29651f",
    "Old template and byte-exact recovered NULL template");
  const src=input.sources,c=src.controller.raw,s=parse(src.spec.raw),exporter=src.exporter.raw;
  const prior=parse(src.original337_binding.raw),oldSpec=parse(oldT.frozen.spec.raw);
  const fixedRaw=section(v,"  const fixed=","  try {").slice("  const fixed=".length).replace(/;\s*$/,"");
  const fixed=parse(fixedRaw);
  for(const [key,source]of Object.entries({controller:"controller",spec:"spec",final_exporter:"exporter",
    workflow:"workflow",original337_binding:"original337_binding"})){
    check(matches(fixed[key],src[source].record),"Actual verifier hard-pins exact "+key);
    check(t.frozen[key].raw===src[source].raw&&matches(t.frozen[key].record,src[source].record),
      "NULL input embeds whole exact "+key);
  }
  check(matches(fixed.utility,input.utility.record)&&same(t.utility,oldT.utility),"Exact byte utility fixed and retained");
  check(section(old,"  const active=","  const fixed=")===section(v,"  const active=","  const fixed="),
    "All byte/hash/lossless/base64/path/constructor helpers remain literal");
  check(old.slice(old.indexOf("  } catch(error)"))===v.slice(v.indexOf("  } catch(error)")),
    "Complete rejection and partial-byte custody remain literal");
  check(section(old,"    const report=data(","    out.status=")===section(v,"    const report=data(","    out.status="),
    "Historical source/report/raw-ledger/olean-trace acceptance-key checks remain literal");
  const parserNew=section(v,'    const lines=O.log_raw.split','    const get=')
    .replaceAll("COPY337_RECOVERY_FINAL_","PRIMARY320_FINAL_")
    .replaceAll("HISTORICAL239_RECOVERY_STATUS","HISTORICAL239_COPY_STATUS")
    .replace('.replace(/^\\uFEFF/,"")',"");
  check(parserNew===section(old,'    const lines=O.log_raw.split','    const get='),
    "Strict raw parser changes only final/status tags and optional leading BOM");
  check(has(v,['integer(ex.run_id,1)&&integer(ex.job_id,1)&&ex.attempt===1',
    '["original_log","terminal_job","bound_activation","active_workflow","final_binding"]',
    'job.id===ex.job_id&&job.run_id===ex.run_id&&job.run_attempt===1&&job.head_sha===ex.source_commit',
    'job.name===ex.job_name']),"Required independent Root execution and full original-record identities");
  check(has(v,['O.terminal_job_format==="github_job"','O.terminal_job_format==="github_jobs_response"',
    'terminal.total_count===1&&Array.isArray(terminal.jobs)&&terminal.jobs.length===1',
    'job.status==="completed"&&job.conclusion==="success"'])
    &&v.indexOf('job.status==="completed"')>v.indexOf('completed.size===12'),
    "Authentic terminal metadata formats; success required only after complete raw recovery");
  check(has(v,['activation.schema==="p196-historical239-copy337-recovery-activation-v1"',
    'matches(activation.workflow,E.records.active_workflow)','matches(E.records.active_workflow,fixed.workflow)',
    '["future_source_commit","future_run_id","future_job_id","future_attempt"].every(k=>activation[k]===null)']),
    "Actual activation/source/base/workflow binding with no fabricated activation runtime fields");
  check(has(v,['clearance.state==="RESERVED_FIRST_COPY337_INTAKE"','clearance.artifact_id===17959133028',
    'clearance.prior_endpoint_requests===0&&clearance.task===spec.task.name',
    'activation.delivery_mode==="FIRST_COPY337_INTAKE"&&activation.held_parent_path===null',
    'clearance.expires_at_unix-clearance.checked_at_unix<=7200']),"Exact sole-current337 clearance and bounded time fields");
  check(same(s.target,oldSpec.target)&&same(s.historical_route.nodes,oldSpec.route.nodes)
    &&same(s.historical_route.edges,oldSpec.route.edges)&&same(s.historical_primary320,oldSpec.current_primary),
    "Historical target/products/report/ledger and16-node15-edge authority are unchanged");
  check(s.historical_route.qualification==="Authenticated observations copied from actual337; the recovery does not open or recopy these sixteen historical archives.",
    "Approved optional-Git recovery route is explicitly retained history");
  check(prior.status==="FAILED_COPY_NOT_ACCEPTANCE"&&same(prior.actual,s.original337.actual)
    &&same(prior.error,s.original337.error)&&same(prior.request_counts,s.original337.request_counts),
    "Genuine failed337 body remains separate immutable provenance");
  check(has(v,['same(original337.actual,spec.original337.actual)','same(original337.error,spec.original337.error)',
    'same(original337.request_counts,spec.original337.request_counts)',
    'original337.new_native_acceptance===false&&original337.new_mathematical_credit===0']),
    "Actual check enforces original failed337 qualification");
  check(has(v,['const counts={current_attempt_job_metadata:1,current337_metadata:1,current337_archive_endpoint:1,',
    'current337_storage_transfer:1,original_primary320_endpoint:0,',
    'historical_metadata:0,historical_archive_endpoints:0};','same(binding.request_counts,counts)']),
    "Exactly one current recovery intake; no old primary320 or historical endpoint");
  check(has(c,['"current337_archive_endpoint": 0, "current337_storage_transfer": 0,',
    '"original_primary320_endpoint": 0,','self.counted("current337_storage_transfer")']),
    "Counter names agree with the literal executed producer");
  const oldSmall=Object.keys(prior.files).filter(p=>p!==s.original337.retained251_member);
  check(Object.keys(prior.files).length===75&&oldSmall.length===74
    &&oldSmall.every(p=>prior.files[p].status==="EXACT_SMALL_FILE")
    &&oldSmall.reduce((n,p)=>n+prior.files[p].bytes,0)===14454518,
    "Exact75 prior entries contain74 measured small originals");
  check(same(prior.files[s.original337.retained251_member],
    {bytes:1796851896,status:"RETAINED_RAW_NOT_REHASHED_IN_FINALIZATION"}),
    "Prior retained251 bytes-only record is not relabeled as a measured full identity");
  check(has(v,['rawBound(oldView+"/artifact-bindings.json",bytes(input.frozen.original337_binding.raw));',
    'for(const path of oldSmall)check(matches(filePin(oldView+"/"+path),original337.files[path])',
    'path===wholePath?"WHOLE_ARCHIVE_AUTHENTICATED":"EXACT_SMALL_FILE"']),
    "Complete original binding/all74 measured originals and sole whole337 exception");
  check(has(c,['"recovery_provenance": self.recovery,','"retired_derived_archives": self.deleted_archives,',
    '"whole_original337_preserved": "original/original337.zip" in self.authenticated_archives,'])
    &&has(v,['same(binding.recovery_provenance,recovery)','binding.whole_original337_preserved===true',
    'binding.retired_derived_archives.length===1']),"Exact producer final fields and whole-carrier custody");
  check(has(v,['same(recovery.original337.actual,original337.actual)',
    'same(recovery.original337.artifact,spec.current_primary)',
    'matches(recovery.original337.binding,fixed.original337_binding)',
    'matches(recovery.original337.whole_archive,filePin(wholePath))']),
    "Current337 physical/archive/source/binding identities remain fully correlated");
  check(has(v,['recovery.historical_route_records===16&&recovery.historical_route_reexecuted===false',
    'recovery.original_small_files_copied===74&&recovery.new_archive_chain_walks===0',
    'recovery.leaf_copy_only===true&&recovery.original_primary320_endpoint_requests===0',
    'recovery.historical_endpoint_requests===0']),"Direct copy_leaf only; no historical rewalk credit");
  check(has(v,['rawBound(oldView+"/"+receipt,bytes(pyJSON(r)));',
    'matches(recovery.retained251_rehashed,leafRoute.archive_identity)',
    'matches(filePin("route-bindings/251.json"),leafRoute.binding)',
    'matches(binding.retired_derived_archives[0],recovery.retained251_rehashed)']),
    "Exact genuine route15 full identity authenticates the restored251 leaf and retirement");
  check(has(v,['inventory:{...leafRoute.inventory,archive:"retained251"}',
    'rawBound("receipts/recovered251-root.json"'])
    &&c.includes('self.zip_inventory(handle, "retained251")'),
    "Fresh leaf inventory is joined to the same exact archive with its new explicit label");
  check(has(v,['same(recovery.historical_retired_archives,original337.retired_authenticated_archives)',
    'recovery.historical_retired_archives.every((r,i)=>matches(r,capsule.route[i].archive_identity))',
    'r.binding_member===logical+level.member']),"Old15 retirements and two current expanded bindings remain distinct");
  check(has(v,['same(capsule.original_primary,spec.historical_primary320)',
    'same(capsule.current_copy_execution,binding.actual)'])
    &&c.includes('"original_primary": self.spec["historical_primary320"],'),
    "Historical239 ancestry and current copying execution are not conflated");
  const selected={...s.target.products,[s.target.source.member]:s.target.source,
    [s.target.canonical_report.member]:s.target.canonical_report,[s.target.historical_ledger.member]:s.target.historical_ledger};
  check(Object.keys(s.target.products).length===7&&Object.keys(selected).length===10,"Exact ten historical delivery bodies");
  const names=["current-input/spec.json","current-input/activation.json","current-input/copy_delivery.py",
    "receipts/current-jobs.json","receipts/current-execution.json","receipts/current337-clearance.json",
    "receipts/current337-metadata.json","receipts/recovery-parent-validation.json","receipts/recovered251-root.json",
    "route-bindings/251.json","receipts/delivery-manifest.json",s.paths.capsule,s.paths.whole_current337,
    s.paths.original337_small_view+"/artifact-bindings.json",
    ...Array.from({length:6},(_,i)=>"receipts/event-"+String(i+1).padStart(3,"0")+".json"),
    ...oldSmall.map(p=>s.paths.original337_small_view+"/"+p),
    "route-bindings/expanded-0.json","route-bindings/expanded-1.json",
    ...Object.keys(selected).map(p=>"delivery/raw/"+p)].sort();
  check(names.length===106&&new Set(names).size===106&&same(names,input.source_derived_inventory.payload_files)
    &&input.source_derived_inventory.qualification==="SOURCE_DERIVED_PATH_CONTRACT_ONLY_NOT_AN_ACTUAL_OUTPUT",
    "Source-derived106-file contract is complete and is not an observed output");
  check(has(v,['allFileNames.length===106&&new Set(allFileNames).size===106',
    'same(Object.keys(binding.files).sort(),allFileNames.sort())',
    'out.final_payload_files=106;out.final_binding_in_payload_map=false;']),"Exact full final payload bijection");
  check(has(c,['self.event("CURRENT337_WHOLE_BYTES_AUTHENTICATED"',
    'self.event("RETIRE_DERIVED251_COPY_WHOLE_CURRENT337_REMAINS"'])
    &&v.includes('for(let i=1;i<=6;i++)allFileNames.push'),"Four request plus two custody events produce exact six event names");
  check(has(exporter,['emit("COPY337_RECOVERY_FINAL_RAW_BEGIN"','emit("COPY337_RECOVERY_FINAL_RAW_CHUNK"',
    'emit("COPY337_RECOVERY_FINAL_RAW_COMPLETE"','LIMIT = 524288\nCHUNK = 16384'])
    &&has(v,['"COPY337_RECOVERY_FINAL_RAW_BEGIN","COPY337_RECOVERY_FINAL_RAW_CHUNK","COPY337_RECOVERY_FINAL_RAW_COMPLETE","COPY337_RECOVERY_FINAL_MISSING"']),
    "Exact final raw exporter family and bounds");
  check(has(v,['family==="historical"?49152:16384','historicalConsoleBytes<=8388608',
    'family==="historical"?8388608:524288','bytes(O.log_raw).length<=33554432'])
    &&s.limits.console_raw_chunk_bytes===49152&&s.limits.console_total_bytes===8388608,
    "49152/16384 chunks and8MiB/512KiB/32MiB limits match literal producer");
  check(has(v,['active.size===0&&completed.size===12&&historicalMembers.size===11',
    'p.offset===state.offset','p.index===state.chunks.length','U.decodeCanonicalBase64(p.base64)',
    'matches(record,state.record)','same(p,state.header)','partial_base64:U.encodeCanonicalBase64']),
    "Complete12 raw files with strict chunk/whole identities and honest partial-byte retention");
  check(has(v,['matches(x.record,want,false)','matches(r.saved.record,x.record)',
    'U.equalBytes(raw,r.raw)','rawBound(dest,raw);','capsule.files,Object.keys(selected)']),
    "Actual ten original streams equal capsule bytes and final delivery pins");
  check(has(v,['ledger[target.module]===target.accepted_key','computedKey===target.accepted_key']),
    "Original whole ledger membership and olean/trace historical key both checked");
  check(has(v,['new_native_acceptance:false','new_mathematical_credit:0','cross_context_acceptance:false',
    'large_archive_bytes_independently_held_by_this_checker:false']),
    "Byte recovery grants no new native/mathematical/cross-context credit");
  check(!v.includes("whole_archives_authenticated_by_copy_controller:16")
    &&!v.includes("final_payload_files=89")&&!v.includes("spec.route"),"No obsolete old-success shape retained");
  check(t.schema==="p196-copy337-recovery-actual-input-v1"
    &&["source_commit","base_commit","run_id","job_id","attempt"].every(k=>t.expected.execution[k]===null)
    &&Object.values(t.expected.records).every(x=>x===null)&&Object.values(t.originals).every(x=>x===null),
    "Every future actual identity and raw original remains NULL");
  check(t.expected.execution.workflow_name===s.workflow.name&&t.expected.execution.job_name===s.workflow.job_name,
    "Exact recovery workflow/job names retained in unbound template");
  check(["future_actual_execution","future_original_log","future_terminal_job","future_bound_activation","future_final_binding"].every(k=>input[k]===null)
    &&["actual_verifier_invocations","synthetic_actual_fixtures","older_source_suite_invocations","provider_actions","native_actions","ref_actions"].every(k=>input[k]===0),
    "No actual fixture, older suite, provider/native/ref or actual-verifier invocation");
  const fn=Function(v+";return verifyCopy337RecoveryActual;")();
  check(typeof fn==="function"&&fn.name==="verifyCopy337RecoveryActual","JavaScript syntax/entry only; actual function body not called");
  return {schema:"p196-copy337-recovery-actual-source-checks-v1",
    status:failures.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY_NO_ACTUAL_INVOCATION",
    passed:checks.length,failed:failures.length,checks,failures,selected_verifier:vp.after_record,
    selected_template:tp.after_record,inverse:{pairs:2,stages:46,spans:46},
    source_derived_expected_payloads:106,actual_verifier_invocations:0,synthetic_actual_fixtures:0,
    older_source_suite_invocations:0,provider_actions:0,native_actions:0,ref_actions:0};
}
