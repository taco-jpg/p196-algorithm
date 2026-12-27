/* Independent original-data review for actual352.
   No I/O or native execution. All current originals must be supplied by Root.
   The reviewer authored the outer host; independent572 host review is retained.
   This checker reproduces the selected current data checkers once, then checks
   the original-record bijection and native same-object triples directly. */
function verifyActual352IndependentOriginals(I,U) {
  const checks=[];
  const need=(v,m)=>{if(!v)throw Error("Actual352 peer: "+m);checks.push(m);};
  const eq=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
  const norm=r=>{
    need(r&&typeof r==="object"&&Number.isSafeInteger(r.bytes)&&r.bytes>=0,"Complete byte record");
    const g=r.computed_git_blob??r.git_blob;
    need(typeof g==="string"&&/^[0-9a-f]{40}$/.test(g)&&typeof r.sha256==="string"&&/^[0-9a-f]{64}$/.test(r.sha256),"Byte-record digest format");
    if(r.computed_git_blob!==undefined&&r.git_blob!==undefined)need(r.computed_git_blob===r.git_blob,"Git aliases agree");
    return {bytes:r.bytes,computed_git_blob:g,sha256:r.sha256};
  };
  const bytes=(raw,rec,label)=>{
    const id=U.rawIdentity(raw);U.assertIdentity(id,norm(rec),label);checks.push("Whole-byte identity "+label);return id;
  };
  const pair=(p,label,expectedGit=null)=>{
    need(p&&typeof p.body==="string","Whole original text "+label);
    const id=bytes(U.utf8Encode(p.body,U.LIMITS.logical_record_bytes),p.record,label);
    if(expectedGit!==null)need(id.computed_git_blob===expectedGit,"Selected exact "+label);
    return p.body;
  };
  const document=(p,label)=>JSON.parse(pair(p,label));
  const original=(p,label)=>U.parseLosslessJSON(pair(p,label)).value;
  need(I&&I.schema==="p196-actual352-independent-original-review-input-v1","Exact independent input schema");
  const exec={source_commit:"982838f2e35315ffa940f575189b468228e1fdfc",base_commit:"47387b3d094255458ce8a8d6a0ca7bf633a51b29",run_id:52084367990,job_id:161048305610,attempt:1};
  eq(I.execution,exec,"Root-observed current352 execution");
  const nativeSource=pair(I.native_checker,"corrected native actual checker","3d32219b7e1bb1f535627e1ec3695b259409baa0");
  const hostSource=pair(I.host_checker,"selected Root host-boundary checker","402940043d7615e859f396dd5e1596f2e469d0fb");
  const nativeDecoder=pair(I.native_decoder_source,"unchanged native decoder","f0b23dd08e96aaad9b3dd705396340ac211bfee1");
  const bindingDecoder=pair(I.binding_decoder_source,"selected binding decoder","dd5ab8b8ed55a02dc1694733b35572ba9d680a4d");
  const nI=document(I.native_input,"complete genuine native input");
  const nExpected=document(I.native_output,"Root native result");
  const hI=document(I.host_input,"complete genuine host input");
  const hExpected=document(I.host_output,"Root host result");
  for(const k of Object.keys(exec)){
    eq(nI.external_expected[k],exec[k],"Native input current "+k);
    eq(hI.execution[k],exec[k],"Host input current "+k);
  }
  eq(nI.external_expected.terminal_outcome,hI.execution.terminal_outcome,"Native and host terminal classification");
  eq(norm(nI.external_expected.host_controller_record),norm(hI.host_source.record),"Native expected host is the genuine selected host body");
  eq(norm(nI.external_expected.decoder_record),norm(hI.native_decoder.record),"Native expected decoder result is the complete host-decoded stream");
  eq(norm(nI.external_expected.host_run_binding_record),norm(hI.activation.record),"Native expected run binding is exact current activation");
  need(nI.external_expected.host_source_review===norm(hI.root_source_review.record).computed_git_blob,"Native source authority is the actual Root host source adoption");
  need(nI.external_expected.host_actual_output_review===norm(I.host_output.record).computed_git_blob,"Native host authority is the supplied exact host-boundary output");
  const log=pair(hI.original_log,"sole supplied whole current LOG");
  eq(norm(nI.external_expected.original_job_log_record),norm(hI.original_log.record),"Native and host use identical original LOG");
  const nD=Function(nativeDecoder+";return decodeOriginal18NativeRaw;")()(log,U,{expectedLog:norm(hI.original_log.record)});
  const heldND=document(hI.native_decoder,"Root complete decoded native stream");
  eq(nD,heldND,"Independent current native decode reproduces all original fields");
  const bD=Function(bindingDecoder+";return decodeRemainingFiveHostBindingOriginals;")()(log,U,{
    source_commit:exec.source_commit,run_id:exec.run_id,attempt:exec.attempt,
    log_record:norm(hI.original_log.record),require_both:false
  });
  // The selected decoder's optional strict-report branch reads the obsolete
  // native31_members_added producer field. Preserve its exact source/decoded
  // output and apply the complete intended report guard here to the literal
  // native_raw_members_added field emitted by the authenticated current host.
  need(bD.files.length===2&&bD.incomplete.length===0&&bD.reports.length===1,"Both original bindings and one genuine export report");
  const br=bD.reports[0].report;
  need(br&&br.schema==="p196-remaining5-host-original-component-bindings-export-v1"&&br.status==="ALL_TWO_ORIGINAL_BINDINGS_EXPORTED","Exact current producer report schema/status");
  need(br.source_commit===exec.source_commit&&br.run_id===String(exec.run_id)&&br.attempt===String(exec.attempt),"Complete producer report execution");
  need(br.native_raw_members_added===0&&br.native_acceptance_claimed===false&&br.original_bytes_rewritten===0&&br.missing_originals_synthesized===0&&br.provider_requests===0&&br.native_processes===0,"Literal producer report zero-action fields at correct current layer");
  need(Array.isArray(br.missing_originals)&&br.missing_originals.length===0&&Array.isArray(br.export_errors)&&br.export_errors.length===0,"Complete binding report has no missing originals/errors");
  eq(Object.keys(br.files).sort(),["receipts/current-component-binding.json","receipts/materialized-component-binding.json"].sort(),"Exact two reported binding members");
  for(const f of bD.files)eq(norm(f.record),norm(br.files[f.member]),"Complete report/member byte identities "+f.member);
  const heldBD=document(hI.binding_decoder,"Root complete decoded binding stream");
  eq(bD,heldBD,"Independent current binding decode reproduces all original fields");
  need(bD.native31_files_added===0&&bD.native_acceptance===false&&bD.files.length===2,
    "Selected decoder legacy zero field adds no member to native106");
  const idx=document(I.raw_index,"saved complete52 plus2 original index");
  const acquisition=document(I.log_acquisition,"saved current original-LOG acquisition outcome");
  eq(norm(acquisition.record),norm(hI.original_log.record),"Acquisition receipt joins the exact supplied whole LOG");
  need(acquisition.state==="CLOSED_COMPLETE_ORIGINAL_STORED"&&acquisition.physical_original_LOG_requests===1&&acquisition.reset_ambiguity===false&&acquisition.current_output_archive_requests===0,"One closed LOG request; no output archive acquired");
  for(const k of ["source_commit","run_id","job_id","attempt"])eq(acquisition[k],exec[k],"Acquisition exact execution "+k);
  eq(idx.native_files.map(x=>x.member).sort(),nD.files.map(x=>x.member).sort(),"All saved52 member names match actual decoded originals");
  eq(idx.host_binding_files.map(x=>x.member).sort(),bD.files.map(x=>x.member).sort(),"Both saved binding names match actual originals");
  for(const x of [...idx.native_files,...idx.host_binding_files]){
    const f=[...nD.files,...bD.files].find(v=>v.member===x.member);eq(norm(x.record),norm(f.record),"Individually preserved original "+x.member);
  }
  const byMember=Object.fromEntries(nD.files.map(x=>[x.member,x]));
  eq(Object.keys(byMember).sort(),Object.keys(nI.raw_files).sort(),"Decoded original/input member bijection");
  eq(Object.keys(byMember).sort(),Object.keys(nI.external_expected.raw_file_records).sort(),"Decoded original/external-record bijection");
  const raw={},values={},numberCounts={};
  for(const [name,f]of Object.entries(byMember)){
    const b=U.decodeCanonicalBase64(f.base64);bytes(b,f.record,"decoded "+name);
    const supplied=nI.raw_files[name];eq(norm(supplied.record),norm(f.record),"Exact native input identity "+name);
    eq(norm(nI.external_expected.raw_file_records[name]),norm(f.record),"Exact external raw identity "+name);
    let transported;
    if(Object.prototype.hasOwnProperty.call(supplied,"base64"))transported=U.decodeCanonicalBase64(supplied.base64);
    else{
      need(Array.isArray(supplied.parts),"Complete chunked native input "+name);
      transported=new Uint8Array(f.record.bytes);let offset=0;
      for(const p of supplied.parts){need(p.offset===offset,"Contiguous original chunk "+name);const v=U.decodeCanonicalBase64(p.base64);bytes(v,p.record,"input chunk "+name);need(v.length>0&&v.length<=32768&&offset+v.length<=transported.length,"Native input chunk bounds "+name);transported.set(v,offset);offset+=v.length;}
      need(offset===transported.length,"Complete assembled original "+name);
    }
    need(U.equalBytes(b,transported),"Literal original bytes in native input "+name);
    raw[name]=b;
    if(name.endsWith(".json")){
      const parsed=U.parseLosslessJSON(U.utf8Decode(b));values[name]=parsed.value;numberCounts[name]=parsed.number_tokens.length;
    }
  }
  const bindingBy=Object.fromEntries(bD.files.map(x=>[x.member,x]));
  for(const [k,m]of [["root_component_binding","receipts/current-component-binding.json"],["effective_component_binding","receipts/materialized-component-binding.json"]]){
    const supplied=nI.external_expected[k],f=bindingBy[m];need(!!f,"Exact separate binding "+m);
    need(pair(supplied,"native supplied "+m)===f.body,"Literal original separate binding body "+m);
    eq(norm(supplied.record),norm(f.record),"Binding exact identity "+m);
  }
  const hostGot=Function(hostSource+";return verifyRemainingFiveActual352HostBoundary;")()(hI,U);
  eq(hostGot,hExpected,"Selected Root host-boundary result reproduced once");
  const nativeGot=Function(nativeSource+";return verifyOriginal18RemainingFiveActual;")()(nI,U);
  eq(nativeGot,nExpected,"Corrected native original-data result reproduced once");
  const scope=original(nI.fixed_scope,"fixed remaining5 source scope");
  const targets=scope.targets;
  need(targets.length===5&&targets.reduce((n,x)=>n+x.endpoints.length,0)===7&&targets.flatMap(x=>x.full_statements).reduce((n,x)=>n+x.explicit_arguments,0)===96,"Five modules seven complete interfaces96");
  const want=[];
  for(const name of ["compiler-before-native",...targets.flatMap((r,i)=>["compile","replay","audit"].map((kind,j)=>String(3*i+j+1).padStart(2,"0")+"-"+kind)),"compiler-after-native"]){
    for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])want.push("stages/"+name+"/"+leaf);
    if(name.startsWith("compiler-"))want.push(name+".json");else want.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  }
  want.push("compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","fifteen-audit-print-observations.json","original18-remaining5-acceptance.json","attempt-result.json");
  need(want.length===106&&new Set(want).size===106,"Independent literal106 success set");
  need(Object.keys(raw).every(n=>want.includes(n)),"Every actual native original belongs to literal success envelope");
  const attempt=values["attempt-result.json"];need(!!attempt,"Genuine current attempt original");
  for(const k of Object.keys(exec))eq(attempt[k],exec[k],"Original attempt execution "+k);
  const outcomes=[],eligible=[];
  for(let i=0;i<targets.length;i++){
    const row=targets[i],names=["compile","replay","audit"].map((kind,j)=>String(3*i+j+1).padStart(2,"0")+"-"+kind);
    const stages=names.map(n=>values["stage-results/"+n+".json"]);
    outcomes.push({module:row.module,source:row.source,audit:row.audit,stages:names.map((n,j)=>({name:n,status:stages[j]?.status??"NOT_OBSERVED",original:byMember["stage-results/"+n+".json"]?.record??null}))});
    for(let j=0;j<stages.length;j++){
      const s=stages[j];if(!s)continue;
      need(s.module===row.module&&s.kind===["compile","replay","audit"][j],"Original stage target/kind "+names[j]);
      need(s.canonical_replay_key===null&&s.ledger_written===false&&s.trace_synthesized===false,"No synthetic key or ledger at "+names[j]);
    }
    if(stages.every(s=>s&&s.status==="PASS")){
      const [compile,replay,audit]=stages;
      eq(compile.context_after,replay.context_before,"Compile/replay full epoch "+row.module);
      eq(replay.context_before,replay.context_after,"Replay preserves complete object context "+row.module);
      eq(replay.context_after,audit.context_before,"Replay/audit full epoch "+row.module);
      eq(audit.context_before,audit.context_after,"Full imported audit preserves complete context "+row.module);
      const object=audit.context_after[row.context_object];
      need(!!object&&object.bytes>0,"Exact nonempty compiled object "+row.module);
      for(const s of stages)need(s.process&&s.process.status==="PASS"&&s.process.returncode===0&&s.process.warning_seen===false&&s.process.timed_out===false,"Actual clean process for completed triple "+row.module);
      eq(compile.observed_axioms,audit.observed_axioms,"Source/full-interface axiom map "+row.module);
      eq(Object.keys(audit.observed_axioms).sort(),row.endpoints.slice().sort(),"All qualified full endpoint observations "+row.module);
      const accepted=attempt.accepted_fresh_modules[row.module];need(!!accepted,"Original attempt admits completed triple "+row.module);
      eq(accepted.object,object,"Original accepted object is the compiled/replayed/audited object "+row.module);
      eq(accepted.full_statements,row.full_statements,"Complete literal original full statements "+row.module);
      eq(norm(accepted.source),norm(row.source),"Exact source identity despite producer source_pin projection "+row.module);
      eligible.push({module:row.module,source:row.source,audit:row.audit,object:norm(object),full_statements:row.full_statements,observed_axioms:audit.observed_axioms,canonical_replay_key:null,ledger_written:false,original_triple:names.map(n=>byMember["stage-results/"+n+".json"].record)});
    }
  }
  eq(Object.keys(attempt.accepted_fresh_modules).sort(),eligible.map(x=>x.module).sort(),"No acceptance beyond genuine complete triples");
  const success=nI.external_expected.terminal_outcome==="SUCCESS";
  if(success){
    eq(Object.keys(raw).sort(),want.slice().sort(),"Full success has every exact106 original");
    need(eligible.length===5&&nativeGot.full_component_originals_matched===true,"All five full current modules pass");
    const acceptance=values["original18-remaining5-acceptance.json"];
    need(!!acceptance&&Object.keys(acceptance.final_context_records).length===89&&Object.keys(acceptance.final_context_records).filter(x=>x.endsWith(".olean")).length===34,"Final actual34 objects89 context files");
    for(const phase of ["before-native","after-native"])need(values["compiler-"+phase+".json"]?.status==="EXACT_VERSION_PASSED","Original exact R95 observation "+phase);
    need(acceptance.retained_prefix_recompilations===0&&acceptance.retained_prefix_replays===0&&acceptance.retained_prefix_audit_reruns===0,"Accepted340 prefix receives zero repeated native actions");
  }else need(nativeGot.full_component_admission===false&&nativeGot.status==="OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION","Partial terminal output cannot become full acceptance");
  need(hostGot.output_zip_body_requests===0&&hostGot.object_payload==="ARTIFACT_ONLY_NOT_ACQUIRED","Current binary and binding payloads remain unacquired");
  need(success===false&&eligible.length===2&&nD.files.length===52,"Genuine current352 failure has only two completed triples and52 native originals");
  const attemptedNames=targets.flatMap((r,i)=>["compile","replay","audit"].map((k,j)=>String(3*i+j+1).padStart(2,"0")+"-"+k)).slice(0,7);
  const exactPartial=[];
  for(const name of ["compiler-before-native",...attemptedNames]){
    for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])exactPartial.push("stages/"+name+"/"+leaf);
    if(name==="compiler-before-native")exactPartial.push(name+".json");else exactPartial.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  }
  exactPartial.push("compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","fifteen-audit-print-observations.json","attempt-result.json");
  eq(Object.keys(raw).sort(),exactPartial.sort(),"Exact genuine52-member attempted prefix with no later originals invented");
  const passedFinal=values["stage-results/06-audit.json"].context_after;
  const failed=values["stage-results/07-compile.json"],failedProcess=values["stages/07-compile/process-result.json"];
  eq(failed.context_before,passedFinal,"Latest complete31-object86-file epoch persists through failed-stage input");
  need(Object.keys(passedFinal).length===86&&Object.keys(passedFinal).filter(x=>x.endsWith(".olean")).length===31,"Actual verified prefix reaches31 objects86 files");
  need(failed.status==="FAILED"&&failed.process===null&&failed.context_after===null,"Failed outer stage keeps genuine NULL embedded process and after-context");
  need(failedProcess.status==="FAILED"&&failedProcess.returncode===1&&failedProcess.timed_out===false&&failedProcess.raw_streams_complete===true,"Separate original failed compiler result is complete exit1, not a timeout");
  const failureStdout=U.utf8Decode(raw["stages/07-compile/stdout.bin"]),failureStderr=U.utf8Decode(raw["stages/07-compile/stderr.bin"]);
  need(failureStdout.includes("Decidable (EarlyHeadFourWordCertificate earlyDigits)")&&failureStdout.includes("sorryAx")&&failureStderr==="","Complete genuine failed declaration/axiom diagnostics retained and excluded");
  need(!raw["compiler-after-native.json"]&&!raw["original18-remaining5-acceptance.json"],"No absent after-native compiler or whole-five acceptance synthesized");
  need(attempt.status==="FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE"&&attempt.last_started_stage==="07-compile","Whole attempted batch remains genuinely failed");
  need(eligible.every(x=>x.full_statements.length===1&&x.full_statements[0].explicit_arguments===18),"Each completed module contributes exactly one full18 endpoint");
  eq(Object.keys(attempt.present_fresh_objects).sort(),eligible.map(x=>x.module).sort(),"No failed third-module object reported as present or accepted");
  need(hostGot.optional_companion_upload.status==="OMITTED_NO_PARTIAL_COMPANION_SELECTION"&&hostGot.optional_companion_upload.artifact===null,"Current companion is omitted completely; primary is the sole output");
  const costs=attempt.retry_cumulative_costs,lex=v=>typeof v==="number"?String(v):v.source;
  eq({wall:lex(costs.current_attempt_wall_seconds),cpu:lex(costs.current_measured_child_cpu_seconds),charged_wall:lex(costs.cumulative_charged_wall_seconds),charged_cpu:lex(costs.cumulative_charged_cpu_seconds)},
    {wall:"440.508569941",cpu:"402.38713199999995",charged_wall:"661.508569941",charged_cpu:"604.387132"},"All genuine cumulative time lexemes retained without rounding");
  const ceilPositive=v=>{const text=lex(v);need(/^\d+(?:\.\d+)?$/.test(text),"Bounded positive original decimal for conservative ceiling");const [a,b=""]=text.split(".");return Number(BigInt(a)+(/[1-9]/.test(b)?1n:0n));};
  eq({wall_seconds:ceilPositive(costs.cumulative_charged_wall_seconds),cpu_seconds:ceilPositive(costs.cumulative_charged_cpu_seconds)},{wall_seconds:662,cpu_seconds:605},"Conservative next cost ceilings662/605 include all original history once");
  const pendingTexts=targets.slice(2).flatMap(r=>[r.context_source,r.context_audit]);
  need(pendingTexts.length===6&&pendingTexts.every(p=>Object.prototype.hasOwnProperty.call(passedFinal,p)),"Exactly six still-uncompiled source/audit texts are present in original86");
  const accepted31Context=Object.fromEntries(Object.entries(passedFinal).filter(([p])=>!pendingTexts.includes(p)).map(([p,r])=>[p,norm(r)]));
  const accepted31Objects=Object.fromEntries(Object.entries(accepted31Context).filter(([p])=>p.endsWith(".olean")).map(([p,r])=>[p.slice(0,-6).replace(/\//g,"."),r]));
  need(Object.keys(accepted31Context).length===80&&Object.keys(accepted31Objects).length===31,"Derived accepted-only31 objects80 files remove only pending six texts");

  return {
    schema:"p196-actual352-independent-original-review-result-v1",
    status:"PASS_SCOPED_TWO_MODULES_FULL36_NATIVE_ORIGINAL_REVIEW_NO_FULL_FIVE_ACCEPTANCE",
    execution:exec,checks,check_count:checks.length,
    native_result:nativeGot,host_boundary_result:hostGot,
    native_original_count:nD.files.length,separate_original_bindings:bD.files.map(x=>({member:x.member,record:x.record})),
    original_log:norm(hI.original_log.record),number_token_counts:numberCounts,
    native_outcomes:outcomes,eligible_scoped_completed_modules:eligible,
    full_remaining5_original_scope_matched:false,scoped_full_endpoints:2,scoped_explicit_arguments:36,completed_native_stages:6,
    latest_complete_observed_context:passedFinal,latest_complete_context_objects:31,latest_complete_context_files:86,
    after_failed_stage_context:null,after_native_compiler_observation:null,whole_five_acceptance:null,
    derived_accepted31_byte_context:accepted31Context,derived_accepted31_object_records:accepted31Objects,
    derived_context_provenance:{original_stage:"06-audit",original:byMember["stage-results/06-audit.json"].record,original_complete_context_files:86,removed_pending_source_audit_paths:pendingTexts,historical_epoch_relabelled:false,future_restoration_performed:false,binary_payloads_held:false},

    failed_third_module:{module:failed.module,source:targets[2].source,stage_record:byMember["stage-results/07-compile.json"].record,process_record:byMember["stages/07-compile/process-result.json"].record,stdout:byMember["stages/07-compile/stdout.bin"].record,stderr:byMember["stages/07-compile/stderr.bin"].record,accepted:false,sorryAx_rejected:true},
    genuine_retry_costs:costs,conservative_next_cost_ceiling:{wall_seconds:662,cpu_seconds:605,qualification:"Conservative ceiling of already charged actual and historical totals; no reset, refund or new measurement claim."},
    absent_final_observation_qualification:"The before-native R95 compiler and both complete native triples are observed. No after-native compiler observation or failed-stage after-context exists; future object reuse requires authenticated exact binary intake.",
    current_output_payloads:"ARTIFACT_ONLY_NOT_ACQUIRED",
    authorship_disclosure:"Reviewer authored the primary349 outer host and shared plumbing. Its independent572 source review is reused; this is independent current-original review of Root's admission/checkers, not independent host authorship.",
    selected_decoder_report_guard_qualification:{selected_decoder:"dd5ab8b8ed55a02dc1694733b35572ba9d680a4d",decoder_optional_strict_branch_field:"native31_members_added",genuine_producer_field:"native_raw_members_added",resolution:"Exact selected decoder output reproduced in its default report mode; complete independent report guard applied to the actual producer field.",legacy_return_field:"native31_files_added",source_decoder_body_changed:false,original_records_changed:false,raw_export_report_body_held:false},
    old_source_or_proof_suites_rerun:0,provider_requests:0,original_archive_or_log_requests:0,
    native_processes_by_reviewer:0,refs_changed:0
  };
}
