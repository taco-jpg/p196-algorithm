function reviewA0ArrayMembershipCorrectionSource(I,U){
 const checks=[],req=(v,m)=>{if(!v)throw Error(m);checks.push(m);},eq=(a,b,m)=>req(JSON.stringify(a)===JSON.stringify(b),m);
 const auth=(w,label)=>{req(w&&typeof w.body==="string",label+" complete body");const r=U.rawIdentity(U.utf8Encode(w.body,33554432));U.assertIdentity(r,w.record,label);checks.push(label+" full bytes");return JSON.parse(w.body);};
 req(I.schema==="p196-a0-array-membership-independent-source-input-v1","Exact new independent source input");
 const x=auth(I.root_source_input,"Root complete source input"),inv=auth(I.root_inverse,"Root complete two-pair inverse"),author=auth(I.root_source_checks,"Saved Root28 checks");
 auth(I.root_source_checker_metadata,"Root source checker identity metadata");
 const outerFailure=auth(I.history.outer_failure,"Whole original outer rejection"),outerIntent=auth(I.history.outer_correction_intent,"Whole original outer-input correction intent"),nativeIntent=auth(I.history.native_intent,"Whole original native intent");
 for(const side of ["before","after"])for(const role of ["reader","template"]){const w=x[side][role];req(typeof w.body==="string",side+" "+role+" complete source");U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record,side+" "+role);checks.push(side+" "+role+" whole identity");}
 const before=x.before.reader.body,after=x.after.reader.body,bt=JSON.parse(x.before.template.body),at=JSON.parse(x.after.template.body);
 req(x.before.reader.record.computed_git_blob==="ed100e12cf53718c7b5151908e71d0e11b0a5670"&&x.after.reader.record.computed_git_blob==="ce48733a054ded2eaff032ea9da04e7a9ef16975","Exact old and corrected reader identities");
 req(x.before.template.record.computed_git_blob==="39030815c2f0326167fb04f3ed1077aee6ca42ef"&&x.after.template.record.computed_git_blob==="e66319fa732fe1ddd11d92cfdfe5be2031092d64","Exact old and corrected template identities");
 const old='generic.status==="ROOT_AND_INDEPENDENT_ADMITTED_HIGH_RAY28"&&own(generic.accepted_modules,gm)',now='generic.status==="ROOT_AND_INDEPENDENT_ADMITTED_HIGH_RAY28"&&Array.isArray(generic.accepted_modules)&&generic.accepted_modules.includes(gm)';
 eq(x.literal_change,{before:old,after:now},"One exact admission predicate, status retained");
 req(before.split(old).length===2&&after.split(now).length===2,"Unique before and after predicate");
 req(after===before.replace(old,now)&&before===after.replace(now,old),"Complete forward and inverse reader equivalence outside one span");
 req(after.includes('const generic=authorities.adoption399,gm="P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay"'),"Exact originally authenticated historical role and requested module");
 const g=auth(x.actual_adoption399,"Complete historical399 admission"),failure=auth(x.failed_native_result,"Whole original native rejection");
 req(x.actual_adoption399.record.computed_git_blob==="013d2e9b0ca67af8319e961f829375a7b59cd75c"&&g.status==="ROOT_AND_INDEPENDENT_ADMITTED_HIGH_RAY28","Exact genuine historical authority remains fixed");
 eq(g.accepted_modules,["P196.Direct196Nongrowth.GroupThreeHighOlderFollowing","P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay"],"Literal two-element array, not a keyed module map");
 const gm="P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay",gb=gm.replace(/\./g,"/");
 req(Array.isArray(g.accepted_modules)&&!Object.prototype.hasOwnProperty.call(g.accepted_modules,gm)&&g.accepted_modules.includes(gm),"Observed historical array explains rejection and exact corrected membership");
 req(g.accepted_context[gb+".lean"].computed_git_blob==="1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903"&&g.accepted_context[gb+".olean"].computed_git_blob==="c8b6795efb31e5be4b10d73fafafc27c185ab55f","Historical accepted source/object identities unchanged");
 eq(bt.fixed_authorities.adoption399,x.actual_adoption399,"Old template complete original399 body");eq(at.fixed_authorities.adoption399,x.actual_adoption399,"New template same complete original399 body");
 eq(Object.keys(bt),Object.keys(at),"No template field added or removed");
 for(const k of Object.keys(bt))if(!["source_verifier","qualification"].includes(k))eq(bt[k],at[k],"Template unchanged operative field "+k);
 eq(at.source_verifier,x.after.reader.record,"Only selected reader identity changes");
 req(at.qualification.startsWith(bt.qualification)&&at.qualification.includes("Old ed100 actual rejection is preserved."),"Added provenance qualification preserves original text");
 req(Object.keys(at.external_expected).length===22&&Object.values(at.external_expected).every(v=>v===null)&&at.raw_files===null,"All22 current fields and raw original slot remain NULL");
 const scope=JSON.parse(at.fixed_scope.body);
 req(scope.targets[0].full_statements.map(f=>f.explicit_arguments).join(",")==="13,12"&&scope.stage_order.map(s=>s.kind).join(",")==="compile,audit,replay","Same full13/full12 and exact three-stage order");
 req(scope.output_contract.success_raw_members===24&&scope.limits.aggregate_active_seconds===180&&scope.limits.overall_cpu_seconds===180&&scope.prior_native_costs.attempts===0,"Native24 and finite original cap/prior unchanged");
 req(inv.pairs.length===2&&inv.pairs[0].role==="native_reader"&&inv.pairs[1].role==="NULL_native_template","Exactly two complete inverse pairs");
 for(let k=0;k<2;k++){const role=k===0?"reader":"template";eq(inv.pairs[k].before,x.before[role],"Inverse complete before "+role);eq(inv.pairs[k].after,x.after[role],"Inverse complete after "+role);}
 eq(inv.pairs[0].exact_substitution,x.literal_change,"Inverse literal predicate substitution");
 U.assertIdentity(inv.source_input,I.root_source_input.record,"Inverse source-input record");checks.push("Inverse authenticates source input");
 U.assertIdentity(inv.source_result,I.root_source_checks.record,"Inverse Root28 record");checks.push("Root28 authenticated without replay");
 req(author.status==="PASS_SOURCE_ONLY"&&author.check_count===28&&author.checks.length===28&&author.actual_reader_invocations===0,"Retained Root source result, no invocation replay");
 req(failure.status==="ERROR"&&failure.error==="Error: Exact generic399 scoped admission"&&failure.input.computed_git_blob==="fee9d5cccb59c8c1dd9c887ce1eaa3056a4a6c2d","Original native failure preserved");
 req(nativeIntent.reader.computed_git_blob===x.before.reader.record.computed_git_blob&&nativeIntent.input.computed_git_blob===failure.input.computed_git_blob&&nativeIntent.native_execution_by_reader===0,"Original native intent/error exact join, no proof rerun");
 req(outerFailure.status==="ERROR"&&outerFailure.error==="Error: A0 consumer25 actual outer: Complete Root-observed activation commit delta","Separate original outer input-shape failure preserved");
 req(outerIntent.exact_changed_field==="activation_delta"&&outerIntent.source_changes===0&&outerIntent.actual_reader_initiations_before===1&&outerIntent.actual_reader_initiations_after===2,"Outer recovery changed only genuine input envelope");
 U.assertIdentity(outerIntent.failed_first_result,I.history.outer_failure.record,"Outer failure identity");checks.push("Outer rejected-result identity retained");
 req(outerIntent.corrected_input.computed_git_blob==="33c4e182e5c1ad90d6ec51f5399869c50eb4cf0d"&&nativeIntent.outer_result.computed_git_blob==="d11aaf9cbb3d240f6ee195e5677618ae9238e02b","Reported corrected outer input/result retain exact distinct identities");
 req(inv.actual_corrected_reader_invocations===0&&x.native_invocations_in_this_source_check===0&&x.original_retrievals_in_this_source_check===0,"Source-only correction, corrected actual reader still uninvoked at sealing");
 return {schema:"p196-a0-array-membership-independent-source-review-v1",status:"PASS_NARROW_SOURCE_CORRECTION",selected_reader:x.after.reader.record,selected_template:x.after.template.record,complete_inverse:I.root_inverse.record,original_adoption399:x.actual_adoption399.record,original_native_rejection:x.failed_native_result.record,original_outer_rejection:I.history.outer_failure.record,outer_correction_intent:I.history.outer_correction_intent.record,checks,check_count:checks.length,root_source_gate_replays:0,actual_reader_invocations:0,decoder_invocations:0,native_calls:0,original_provider_requests:0,authorship_disclosure:"Reviewer previously reviewed ed100 and authored the uninvoked independent actual checker dc17. Reviewer did not author this Root predicate correction.",qualification:"This closes only the historical array-membership source correction. No current mathematical admission is made; Root must separately record any corrected actual-reader invocation and preserve both original rejected attempts."};
}
