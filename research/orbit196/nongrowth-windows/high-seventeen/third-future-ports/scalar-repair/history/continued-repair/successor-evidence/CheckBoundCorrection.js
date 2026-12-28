function checkFull165SmallOpaqueBoundCorrection(I,U) {
  "use strict";
  const checks=[];
  function req(ok,id,details=null){checks.push({id,pass:!!ok,details});if(!ok){const e=new Error("Focused source check failed: "+id);e.checks=checks;throw e;}}
  const rid=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  function whole(w,label){req(w&&typeof w.body==="string",label+".body");req(eq(rid(w.body),w.record),label+".identity");return w.body;}
  req(I.schema==="p196-full165-small-opaque-corrected-source-input-v1","input.schema");
  const source=whole(I.selected_source,"selected.source"),audit=whole(I.unchanged_audit,"selected.audit");
  const H=JSON.parse(whole(I.historical_source_input,"history.complete_input"));
  const S=JSON.parse(whole(I.historical_structural_checks,"history.structural_checks"));
  const C=JSON.parse(whole(I.peer_correction,"peer.complete_correction"));
  whole(I.rejected_checker_construction,"history.rejected_checker_construction");
  whole(I.checker_name_correction,"history.checker_only_name_correction");
  whole(I.historical_checker,"history.structural_checker");
  req(I.selected_source.record.computed_git_blob==="0fe170262257f57cce8ec62012a8a804f333bdb0","selected.exact_corrected_source");
  req(I.unchanged_audit.record.computed_git_blob==="e3c6045979757904645c60db3e75720879f7abd6","selected.literal_full165_audit");
  req(H.selected.source.record.computed_git_blob==="67bdac023460534466855a6cf030988378fa09f3","history.rejected_source_preserved");
  req(S.check_count===736&&S.selected.computed_git_blob===H.selected.source.record.computed_git_blob&&S.native_acceptance===false,"history.structural736_preserved_without_replay");
  req(C.rejected_source.body===H.selected.source.body&&C.corrected_source.body===source&&eq(C.corrected_source.record,I.selected_source.record),"peer.exact_before_after");
  req(C.previous_structural_check.qualification.includes("did not validate")&&I.structural736_qualification.includes("peer-rejected"),"peer.structural_limit_explicit");
  req(C.changes.length===4&&C.position_count===5,"delta.four_stages_five_positions");
  const roles=["nine_f_helper_carry_bound","nine_f_existing_column_bound","zero_back_helper_low_bound","zero_back_existing_low_column_bounds"];
  req(JSON.stringify(C.changes.map(c=>c.role))===JSON.stringify(roles),"delta.exact_roles");
  req(C.changes[0].after.replace(" (hCBound : c≤1)","")===C.changes[0].before,"delta.only_nine_f_premise");
  req(C.changes[1].after.replace(" hFNext.2.2.1 hFNext.2.2.2.2.1"," hFNext.2.2.2.2.1")===C.changes[1].before,"delta.only_nine_f_bound_operand");
  req(C.changes[2].after.replace("(hLo : 10*c≤s+1) ","")===C.changes[2].before,"delta.only_zero_back_premise");
  req(C.changes[3].after.replace("(by simpa only [hSL0] using hSI.2.2.2.2.2.1)\n    ","")===C.changes[3].before,"delta.only_zero_back_bound_operands");
  let forward=C.rejected_source.body;
  for(let i=0;i<C.changes.length;i++){const c=C.changes[i],n=forward.split(c.before).length-1;req(n===(i===3?2:1)&&n===c.expected&&n===c.observed,"delta.stage"+i+".exact_positions");forward=forward.split(c.before).join(c.after);}
  req(forward===source,"delta.complete_forward");
  let reverse=source;
  for(let i=C.changes.length-1;i>=0;i--){const c=C.changes[i];req(reverse.split(c.after).length-1===c.expected,"delta.stage"+i+".reverse_positions");reverse=reverse.split(c.after).join(c.before);}
  req(reverse===C.rejected_source.body,"delta.complete_reverse");
  function decls(t){const ds=[...t.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_']+)/gm)].map(m=>({private:!!m[1],name:m[3],at:m.index}));return ds.map((d,i)=>({...d,body:t.slice(d.at,ds[i+1]?.at??t.length)}));}
  const old=decls(H.baseline.source.body),rejected=decls(C.rejected_source.body),selected=decls(source);
  const pubs=selected.filter(d=>!d.private);
  req(pubs.length===7&&JSON.stringify(I.scope.arities)==="[32,15,19,29,30,20,20]"&&I.scope.full_arguments===165,"scope.literal_seven_full165");
  for(const d of pubs){
    req(d.body===old.find(o=>o.name===d.name)?.body&&d.body===rejected.find(o=>o.name===d.name)?.body,"public."+d.name+".whole_wrapper_literal");
    const name="scalar_"+d.name,b=selected.find(x=>x.name===name)?.body,p=old.find(x=>x.name===name)?.body;
    req(b&&p&&b.slice(0,b.indexOf(":= by"))===p.slice(0,p.indexOf(":= by")),"core."+d.name+".signature_literal");
    req(!/\bomega\b|\bunfold\b/.test(b.slice(b.indexOf(":= by"))),"core."+d.name+".no_wide_solver");
  }
  req(audit===H.selected.audit.body,"audit.byte_literal");
  req(selected.filter(d=>!old.some(o=>o.name===d.name)).length===114,"helpers.still114");
  const nine=selected.find(d=>d.name==="small_nine_f_ports").body,zero=selected.find(d=>d.name==="small_zero_back_local").body;
  req(nine.includes("(hCBound : c≤1)")&&zero.includes("(hLo : 10*c≤s+1)"),"helpers.exact_new_bounds");
  req(source.split("⟨hALower,hAUpperFinal⟩ hAD hFNext.2.2.1 hFNext.2.2.2.2.1").length-1===1,"calls.one_existing_F_carry_bit");
  req(source.split("hSSmall hVSmall (by simpa only [hSL0] using hSI.2.2.2.2.2.1)\n    (by simpa only [hSL0] using hSI.2.2.2.2.2.2.1)").length-1===2,"calls.two_existing_S_low_bounds");
  const n=C.peer_counterexamples[0].values,z=C.peer_counterexamples[1].values;
  req(n.f===23&&n.a===3&&n.d===4&&n.c===2&&n.n===0,"counterexample.nine.literal");
  const nOld=3<=n.a&&n.a<=6&&n.a+1===n.d&&n.n<=1&&10*n.c<=n.f&&n.f<=10*n.c+9&&10<=n.f+n.n&&n.a+10*(n.c+1)===n.f+9+1;
  req(nOld&&n.c!==1&&!(n.c<=1),"counterexample.nine.old_false_claim_new_bound_excludes");
  req(z.s===5&&z.v===1&&z.c===1&&z.b===0,"counterexample.zero.literal");
  const zOld=z.s<=9&&z.v<=9&&z.s+1<=10*z.c+9&&z.v+10*z.c===2*z.s+1+z.b;
  req(zOld&&!(z.s<=4||z.s===9)&&!(10*z.c<=z.s+1),"counterexample.zero.old_false_claim_new_bound_excludes");
  let nineModels=0,zeroModels=0;
  for(let a=3;a<=6;a++)for(let c=0;c<=1;c++)for(let n=0;n<=1;n++)for(let f=10*c;f<=10*c+9;f++){
    const d=a+1;
    if(10<=f+n&&a+10*(c+1)===f+9+1){nineModels++;req(c===1&&13<=f&&f<=16&&f===d+9,"new_local_nine.model."+nineModels);}
  }
  for(let s=0;s<=9;s++)for(let v=0;v<=9;v++)for(let c=0;c<=1;c++)for(let b=0;b<=18;b++)
    if(10*c<=s+1&&s+1<=10*c+9&&v+10*c===2*s+1+b){zeroModels++;req(s<=4||s===9,"new_local_zero.model."+zeroModels);}
  req(nineModels>0&&zeroModels>0,"new_local_bounds.nonvacuous_sanity");
  req(H.failure_history.stalled_declaration===null&&H.failure_history.charges_reset===false,"history.no_failure_localization_or_reset");
  req(H.failure_history.first_costs.aggregate_wall_lexeme==="1200.010028975"&&H.failure_history.second_costs.active_seconds_lexeme==="179.84580438599914","history.both_failure_charges_literal");
  req(Object.values(I.operation_counts).every(v=>v===0)&&I.future_changed_proof_authority===null&&I.future_native_result===null&&I.future_native_acceptance===null,"operations.source_only_future_null");
  return {schema:"p196-full165-small-opaque-bound-correction-checks-v1",status:"PASS_SOURCE_ONLY_TWO_MISSING_BOUNDS_REPAIRED_FULL165_UNCOMPILED",selected:I.selected_source.record,unchanged_audit:I.unchanged_audit.record,scope:I.scope,pre_peer_structural_checks:736,pre_peer_source_rejected:true,correction_stages:4,correction_positions:5,corrected_local_models:{nine:nineModels,zero:zeroModels},native_acceptance:false,old_gate_invocations:0,native_invocations:0,checks,check_count:checks.length};
}
