function reviewNative33Controller(H, old, previous65, current, inverse, readiness, sourceIndex, history, api) {
  const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const p=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  const replace=(s,a,b)=>s.split(a).join(b);
  const fn=(s,n)=>{const st=s.indexOf("def "+n+"(");if(st<0)throw Error("function."+n);const re=/\n(?=def |if __name__)/g;re.lastIndex=st+1;const m=re.exec(s);return s.slice(st,m?m.index:s.length);};
  ck("baseline.complete",same(H.pin(old),p(inverse.baseline)));
  ck("current.complete",same(H.pin(current),p(inverse.current)));
  ck("previous65.complete",same(H.pin(previous65),p(inverse.retained_standard_library_authenticator)));
  let forward=old;const position_inverse=[];
  for(let n=0;n<inverse.operations.length;n++){
    const o=inverse.operations[n];ck("forward.present."+n,forward.includes(o.before));
    const positions=[];let from=0,shift=0,at;
    while((at=forward.indexOf(o.before,from))>=0){positions.push({old_utf16:at,new_utf16:at+shift});from=at+o.before.length;shift+=o.after.length-o.before.length;}
    const beforePin=H.pin(forward);forward=replace(forward,o.before,o.after);
    position_inverse.push({operation:n,label:o.label,positions,prior:beforePin,current:H.pin(forward)});
  }
  ck("whole_forward_exact",forward===current);
  let reverse=current;
  for(let n=inverse.operations.length-1;n>=0;n--){
    const o=inverse.operations[n],trace=position_inverse[n];ck("reverse.stage."+n,same(H.pin(reverse),trace.current));
    for(const pos of [...trace.positions].reverse()){
      ck("reverse.exact_span."+n+"."+pos.new_utf16,reverse.slice(pos.new_utf16,pos.new_utf16+o.after.length)===o.after);
      reverse=reverse.slice(0,pos.new_utf16)+o.before+reverse.slice(pos.new_utf16+o.after.length);
    }
    ck("reverse.prior."+n,same(H.pin(reverse),trace.prior));
  }
  ck("whole_reverse_exact",reverse===old);
  const renames=inverse.operations.filter(x=>x.label.startsWith("literal family"));
  for(const [name,base] of [["main",old],["scope",old],["recent",previous65]]){
    const actualName=name==="scope"?"validate_scope":name==="recent"?"authenticate_recent_originals":"main";
    let text=fn(base,actualName);
    for(let n=0;n<inverse.changed_function_inverses[name].length;n++){const e=inverse.changed_function_inverses[name][n];ck("function_edit."+name+"."+n,text.includes(e.before));text=replace(text,e.before,e.after);}
    if(name!=="recent")for(const e of renames)text=replace(text,e.before,e.after);
    ck("function_forward_exact."+name,text===fn(current,actualName));
  }
  ck("stdlib_authenticator_exact",fn(current,"authenticate_std2_original")===fn(previous65,"authenticate_std2_original"));
  const subjectBlock=current.slice(current.indexOf("SUBJECTS = ("),current.indexOf("\nPREVIOUS_SOURCE_PINS"));
  const subjects=[...subjectBlock.matchAll(/\("([^"]+)", "([0-9a-f]{40})"\)/g)].map(x=>({module:x[1],sha:x[2]}));
  ck("exact_subject_order_and_pins",same(subjects,readiness.subjects.map(x=>({module:x.module,sha:(x.pin??x.source).git_blob}))));
  ck("source_index_33_153_186_200",same(sourceIndex.counts,{subjects:33,originals:153,modules:186,prints:200}));
  ck("history_exact33",history.subjects.length===33&&same(history.subjects.map(r=>r.module),subjects.map(r=>r.module)));
  ck("three_gap_modules",history.qualification_gap_modules.length===3);
  let first=0,gaps=0;
  for(const row of history.subjects){
    const record=readiness.subjects.find(x=>x.module===row.module),source=record.pin??record.source;
    ck("history_source."+row.module,same(p(row.current_source),p(source)));
    const gap=history.qualification_gap_modules.includes(row.module);
    ck("history_kind."+row.module,row.verification_kind===(gap?"QUALIFICATION_GAP_REVERIFICATION":"CURRENT_SOURCE_FIRST_INVOCATION"));
    ck("history_status."+row.module,current.includes('"'+row.module+'": "'+row.prior_status+'"'));
    if(gap){gaps++;ck("gap_original_pass_qualified."+row.module,row.original_native195_record.execution.returncode===0&&row.original_native195_record.execution.termination===null&&row.original_native195_record.canonical_acceptance===false);}
    else{first++;ck("current_source_no_invented_process."+row.module,row.original_native195_record===null);}
  }
  ck("counts30plus3",first===30&&gaps===3);
  ck("qualification_not_adopted",history.canonical_acceptance===false&&history.ledger_adoption===false);
  ck("recent_metadata10",api.original_objects.length===10&&api.selected_modules.length===10);
  ck("recent_batch_counts",api.batches.native7.modules.length===5&&api.batches.global96.modules.length===1&&api.batches.forest7.modules.length===4);
  ck("recent_rows_all_restored",api.original_objects.every(r=>readiness.originals.some(o=>o.module===r.module)));
  ck("recent_old_sources_no_compile",api.new_source_compiles===0&&api.old_proof_replays===0&&api.canonical_acceptance===false);
  const forest=fn(current,"authenticate_forest_originals"),hist=fn(current,"authenticate_subject_history"),main=fn(current,"main");
  for(const [name,needle] of [
    ["all7_original_records","len(results) == len(original[\"subjects\"]) == 7"],
    ["all7_process_and_axiom_identities","result[\"execution\"] == a[\"execution\"] == locator[\"original_execution\"]"],
    ["all_global_toolchain_receipts","auth[\"original_toolchain\"] == original[\"toolchain\"]"],
    ["qualified_forward_not_promoted","forward[\"original_status\"] == \"QUALIFIED_LOCAL_DIAGNOSTIC_ONLY\""],
    ["selected4_never_subjects","not set(selected).intersection(dict(SUBJECTS))"],
    ["published_original_ref","publication[\"post_reference\"][\"object\"][\"sha\"] == custody[\"commit\"]"]
  ])ck("forest_auth."+name,forest.includes(needle));
  ck("no_gap_objects_restored",hist.includes('not originals.intersection(QUALIFICATION_GAP_MODULES)'));
  ck("all10_raw_after_restore",main.includes('require(all(r["raw_verification_completed"] for r in'));
  ck("lower_bound_if_process_incomplete",main.includes('result["native_invocations_count_is_lower_bound"] = bool(result["started_without_final_process_record"])'));
  ck("qualification_invocation_accounting",main.includes('result["qualification_gap_reverifications"] = sum('));
  ck("all33_required_success",main.includes('"THROUGH36_LIGHT_OFFICIAL_VERIFICATION_PASS" if len(passed) == 33')&&main.includes('exit_code = 0 if len(passed) == 33 else 1'));
  ck("original_intake_owner_retained",main.includes('runtime_setup; one original outcome intake after this job'));
  return {schema:"p196-native33-controller-independent-root-comparison-v1",status:"PASS_SOURCE_ONLY_CANDIDATE_RESTORATION_FIXTURE_REVIEWS_STILL_REQUIRED",counts:{checks:checks.length,whole_controller_edits:12,function_deltas:39,subjects:33,current_source_first_invocations:30,qualification_gap_reverifications:3,originals:153,total_modules:186,prints:200},checks,position_inverse,execution:{controller_calls:0,fixture_calls:0,native_calls:0,original_payload_reads:0}};
}
