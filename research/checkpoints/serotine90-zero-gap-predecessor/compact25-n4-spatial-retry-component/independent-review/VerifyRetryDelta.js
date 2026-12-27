/* Focused N4/spatial retry source/data review; no native or provider actions. */
function verifyN4SpatialRetryDelta(input,U){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
const id=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
const hash=(b,r)=>eq(id(b),pin(r)),j=JSON.parse,rawj=b=>U.parseLosslessJSON(b).value;
const token=n=>n&&typeof n==="object"&&typeof n.source==="string"?n.source:String(n);
const once=(s,t)=>s.split(t).length===2;
const F=Object.fromEntries(input.files.map(f=>[f.path,f])),P=Object.fromEntries(input.inverse.pairs.map(p=>[p.path,p])),E=Object.fromEntries(input.evidence.map(e=>[e.name,e]));
const expected={
"sources/P196/Actual196NongrowthAdjacency/ZeroGapOneSixHighThirdFourthBound.lean":"3d02955862ed2cd7ce231e2959026833ff5b79ff",
"audits/ZeroGapOneSixHighThirdFourthBound.full.lean":"aec016117c26f5c24601173be1af376c776f2804",
"sources/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingSpatialSevenNineTenIncoming.lean":"07931447f45f57d19d32a7da3333c0e3693cab30",
"audits/ZeroGapNongrowingSpatialSevenNineTenIncoming.full.lean":"a950288f604f1985e57e0dfbf9a7ebf030f76125",
"helpers/standalone_gate.py":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
"helpers/export_stage_bytes.py":"690777b2d99c3ea6284581dbe5f4f1c423d58e91",
"helpers/exact_r95.py":"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c",
"scope.json":"03d79e54bf631bbcd67315577418bbf428cd5405",
"fresh2.py":"a28b31b54072046def6b68ccf7a9bbf61a966e19",
"run-binding.inactive.json":"9c86f199e1d415435e3f273d253c6cf7cd05b2d2",
"API.json":"ae1d355b5578bcfb1711fb07d5e153c29557e752",
"Contract.json":"72f4ef28c47e20d59f9c0efebe5cd15de22d52df",
"Notes.md":"b4c870043220d2c348c9abb432440159a6b736af"};
ck("thirteen_full_pairs",input.files.length===13&&input.inverse.pairs.length===13&&Object.keys(F).length===13);
let stages=0,changed=0;
for(const[path,want]of Object.entries(expected)){
const f=F[path],p=P[path];ck("selected_bytes:"+path,!!f&&!!p&&pin(f.record).computed_git_blob===want&&hash(f.body,f.record));
let s=p.before.body,good=hash(s,p.before.record)&&hash(p.after.body,p.after.record)&&p.after.body===f.body;
for(const d of p.stages){good=good&&hash(s,d.before_record)&&U.utf8Encode(s.slice(0,d.offset_utf16),U.LIMITS.logical_record_bytes).length===d.offset_utf8&&s.slice(d.offset_utf16,d.offset_utf16+d.before.length)===d.before;s=s.slice(0,d.offset_utf16)+d.after+s.slice(d.offset_utf16+d.before.length);good=good&&hash(s,d.after_record);stages++;}
good=good&&s===p.after.body;
for(const d of [...p.stages].reverse()){good=good&&s.slice(d.offset_utf16,d.offset_utf16+d.after.length)===d.after;s=s.slice(0,d.offset_utf16)+d.before+s.slice(d.offset_utf16+d.after.length);}
ck("forward_inverse:"+path,good&&s===p.before.body);if(p.before.body!==p.after.body)changed++;
}
ck("exact22_positions",stages===22&&changed===7&&eq(input.inverse.counts,{pairs:13,changed:7,literal:6,stages:22,positions:22}));
ck("whole_inverse_pin",hash(JSON.stringify(input.inverse,null,2)+"\n",input.inverse_record));
ck("all15_evidence_bodies",input.evidence.length===15&&Object.keys(E).length===15&&input.evidence.every(e=>hash(e.body,e.record)));
ck("utility_body_pin",hash(input.utility.body,input.utility.record));
const q=j(F["scope.json"].body),b=j(P["scope.json"].before.body),src=F["fresh2.py"].body,old=P["fresh2.py"].before.body;
const api=j(F["API.json"].body),ct=j(F["Contract.json"].body),binding=j(F["run-binding.inactive.json"].body),hist=q.retry_history,budget=q.retry_budget,n4=q.targets[0],sp=q.targets[1];
ck("literal89d0_6ee_origin",pin(P["fresh2.py"].before.record).computed_git_blob==="89d0c96efd1e209c5730eb9c564379dda5c1ba97"&&pin(P["scope.json"].before.record).computed_git_blob==="6ee47fc6b84f1a0c56f1e8ae58479d2b570e7ab3");
let repair=P[n4.source.path].before.body;
for(const[anchor,addition]of[
["  obtain ⟨hLow2, hHigh1⟩ := folded_carry_transition v V 1 (by omega) hv.2.2.2.1\n","  simp only [Nat.reduceAdd, hL1] at hLow2\n"],
["  have hEmit2 := growing_next_emission v V 1 hv (by omega) hG\n","  simp only [Nat.reduceAdd] at hEmit2\n"],
["  have hEmit3 := growing_next_emission v V 2 hv (by omega) hG\n","  simp only [Nat.reduceAdd] at hEmit3\n"]]){ck("exact_repair_anchor:"+addition.trim(),once(repair,anchor));repair=repair.replace(anchor,anchor+addition);}
ck("only_three_insertions118_bytes",repair===F[n4.source.path].body&&id(repair).bytes-id(P[n4.source.path].before.body).bytes===118);
for(let i=0;i<2;i++){const r=q.targets[i],o=b.targets[i],t=r.full_statements[0],source=F[r.source.path].body,audit=F[r.audit.path].body;
ck("literal_full_type:"+i,eq(r.full_statements,o.full_statements)&&r.full_statements.length===1&&t.explicit_arguments===[7,9][i]&&t.argument_names.length===[7,9][i]);
ck("full_header_and_call:"+i,once(source,t.public_header+" := by")&&once(audit,t.full_header+t.header_delimiter)&&once(audit,t.full_call));
ck("same_audit:"+i,eq(r.audit,o.audit)&&P[r.audit.path].before.body===audit&&t.audit_git_blob===pin(r.audit).computed_git_blob);
ck("same_Foundation_import:"+i,eq(r.imports,["P196.Foundations.LychrelDigitSums"])&&eq(r.imports,o.imports));
ck("same_native_limits_and_sidecar:"+i,eq(r.module_limits,{native_wall_seconds:1190,native_cpu_seconds:1190,cleanup_wall_seconds:3})&&eq(r.stage_limits,{wall_seconds:1200,cpu_seconds:1200})&&eq(r.auxiliary_ilean,o.auxiliary_ilean));
}
ck("spatial_whole_source_unchanged",P[sp.source.path].before.body===F[sp.source.path].body);
const clone=j(JSON.stringify(q));delete clone.retry_history;delete clone.retry_budget;clone.status=b.status;clone.qualification=b.qualification;
for(const r of clone.targets)delete r.prior_native_debit;
for(const k of ["bytes","sha256","git_blob","source","selected_repair_packet"])clone.targets[0][k]=b.targets[0][k];
for(const k of ["source_repair_peer","source_owner_review","source_current_owner"])delete clone.targets[0][k];
clone.fixed_input_files[0]=b.fixed_input_files[0];
ck("exhaustive_scope_delta",eq(clone,b));
ck("fixed2_2_16_6_and25_60_to27_66",q.counts.fresh_modules===2&&q.counts.new_full_endpoints===2&&q.counts.explicit_arguments===16&&q.counts.native_stages===6&&q.counts.retained_parent_objects===25&&q.counts.retained_parent_context_files===60&&q.counts.final_context_objects===27&&q.counts.final_context_files===66);
const bb=j(JSON.stringify(binding)),bo=j(P["run-binding.inactive.json"].before.body);bb.controller_record=bo.controller_record;bb.scope_record=bo.scope_record;
ck("binding_only_two_identity_updates",eq(bb,bo)&&eq(pin(binding.controller_record),pin(F["fresh2.py"].record))&&eq(pin(binding.scope_record),pin(F["scope.json"].record)));
ck("future_execution_carrier_NULL",["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"].every(k=>binding[k]===null)&&["future_carrier","future_base","future_source","future_run","future_job"].every(k=>hist[k]===null)&&q.future_current_execution===null&&q.future_compact_authority===null);
ck("scope_pin_in_controller",src.includes("SPEC = "+JSON.stringify({bytes:F["scope.json"].record.bytes,sha256:F["scope.json"].record.sha256,git_blob:F["scope.json"].record.computed_git_blob})));

const section=(s,a,z)=>{const x=s.indexOf(a),y=s.indexOf(z,x+a.length);if(x<0||y<0)throw Error("Absent source boundary");return s.slice(x,y);};
ck("CompactInput_literal",section(src,"class CompactInput:","class FreshTwo(")===section(old,"class CompactInput:","class FreshTwo("));
const method=(s,n)=>{const t=section(s,"class FreshTwo(","\ndef main("),a=t.indexOf("    def "+n+"(");if(a<0)throw Error("Missing method "+n);const re=/^    def /gm;re.lastIndex=a+8;const m=re.exec(t);return t.slice(a,m?m.index:t.length);};
for(const n of ["auxiliary_unchanged","process","export","validate_parent_receipt","prepare","observed_compiler"])ck("literal_native_sidecar_method:"+n,method(src,n)===method(old,n));
const rem=method(src,"remaining"),run=method(src,"run"),close=method(src,"close_receipt");
ck("aggregate_debit_before_module_limits",rem.includes('wall -= prior["wall_seconds"]')&&rem.includes('cpu -= prior["cpu_seconds"]')&&rem.indexOf('wall -= prior["wall_seconds"]')<rem.indexOf('module = getattr'));
ck("prior_module_debit_shared_with_same_caps",rem.includes('module["native_wall_seconds"] - prior_module["wall_seconds"]')&&rem.includes('module["native_cpu_seconds"] - prior_module["cpu_seconds"] - used_cpu')&&rem.includes('wall, cpu = min(wall, module_wall), min(cpu, module_cpu)'));
ck("remaining_positive_guards",rem.includes('require(wall > 0, "Original326 plus current aggregate wall budget exhausted")')&&rem.includes('require(cpu >= 1, "Original326 plus current aggregate CPU budget exhausted")')&&rem.includes('require(module_wall > 0')&&rem.includes('require(module_cpu >= 1'));
ck("module_clock_not_reset_between_stages",once(run,"self.module_started = time.monotonic()")&&once(run,"self.module_cpu_start = g.resource.getrusage")&&run.indexOf("self.module_started = time.monotonic()")<run.indexOf('for kind in ("compile", "replay", "audit")'));
ck("remaining_before_module_and_final_success",run.includes('                self.remaining()\n                self.accepted[row["module"]]')&&run.includes('        self.remaining()\n        self.status = "TWO_NEW_MODULES_TWO_FULL_ENDPOINTS16_ACCEPTED"'));
ck("history_preserved_in_success_and_failure",run.includes('"prior_native_history": self.scope["retry_history"]')&&close.includes('"prior_native_history": self.scope["retry_history"]')&&run.includes('"prior_native_budget_debits": self.scope["retry_budget"]')&&close.includes('"prior_native_budget_debits": self.scope["retry_budget"]'));
ck("current_cost_separate_from_cumulative_debit",run.includes('"charged_native_wall_seconds": self.active_module_debit["wall_seconds"] + wall_elapsed')&&run.includes('"charged_native_cpu_seconds": self.active_module_debit["cpu_seconds"] + cpu_elapsed')&&run.includes('"wall_elapsed_including_stage_evidence_seconds": wall_elapsed')&&run.includes('"measured_child_cpu_seconds": cpu_elapsed'));
ck("fixed_integer_debits",eq(budget.aggregate_debit,{wall_seconds:10,cpu_seconds:1})&&eq(budget.per_module_debits,[{module:n4.module,wall_seconds:2,cpu_seconds:1},{module:sp.module,wall_seconds:0,cpu_seconds:0}])&&q.targets.every((r,i)=>eq(r.prior_native_debit,budget.per_module_debits[i])));
const attempt=rawj(E["original326/attempt-result.json"].body),proc=rawj(E["original326/stages/01-compile/process-result.json"].body),obs=attempt.module_budget_observations[n4.module];
const actual={compile_elapsed_seconds:token(proc.elapsed_seconds),module_measured_child_cpu_seconds:token(obs.measured_child_cpu_seconds),module_wall_including_stage_evidence_seconds:token(obs.wall_elapsed_including_stage_evidence_seconds),attempt_aggregate_wall_seconds:token(attempt.aggregate_native_wall_seconds),start_child_system_seconds:token(obs.start_child_system_seconds),start_child_user_seconds:token(obs.start_child_user_seconds)};
ck("all_six_original_decimal_tokens_literal",eq(hist.exact_observed_decimal_literals,actual));
const frac=s=>{const m=/^(\d+)(?:\.(\d+))?$/.exec(s);if(!m)throw Error("Not a nonnegative exact decimal");const z=m[2]||"";return[BigInt(m[1]+z),10n**BigInt(z.length)];};
const le=(s,n)=>{const[a,b]=frac(s);return a<=BigInt(n)*b;};
const sumLE=(ss,n)=>{let a=0n,b=1n;for(const s of ss){const[x,y]=frac(s);a=a*y+x*b;b*=y;}return a<=BigInt(n)*b;};
ck("2wall1CPU_covers_whole_prior_module",le(actual.module_wall_including_stage_evidence_seconds,2)&&le(actual.module_measured_child_cpu_seconds,1));
ck("10wall1CPU_covers_saved_aggregate",le(actual.attempt_aggregate_wall_seconds,10)&&sumLE([actual.start_child_system_seconds,actual.start_child_user_seconds,actual.module_measured_child_cpu_seconds],1));
ck("module_cost_not_only_process_elapsed",actual.module_wall_including_stage_evidence_seconds==="1.2318235139999842"&&actual.compile_elapsed_seconds==="0.6584205209999254");
ck("prior_failed_no_new_object",attempt.status==="FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE"&&Object.keys(attempt.accepted_fresh_modules).length===0&&Object.keys(attempt.present_fresh_objects).length===0&&Object.keys(attempt.module_budget_observations).length===1&&proc.returncode===1&&proc.status==="FAILED");
ck("original_raw_record_joins",eq(pin(hist.original_attempt_record),pin(E["original326/attempt-result.json"].record))&&eq(pin(hist.original_process_record),pin(E["original326/stages/01-compile/process-result.json"].record))&&eq(pin(proc.stdout),pin(E["original326/stages/01-compile/stdout.bin"].record))&&eq(pin(proc.stderr),pin(E["original326/stages/01-compile/stderr.bin"].record)));
const aux=rawj(E["original326/n4-ilean-original.json"].body);
ck("failed_partial_ilean_not_accepted",aux.status==="FAILED_OR_PARTIAL_COMPILER_OUTPUT"&&aux.part_of_strict_context===false&&hist.original_outcome.partial_ilean_is_acceptance===false&&hist.original_outcome.process_context_after===null);
ck("separate_earlier_spatial_minus9_retained",hist.prior_spatial_failure.exit_code===-9&&hist.prior_spatial_failure.elapsed_seconds_literal==="28.735116752002796"&&hist.prior_spatial_failure.cause==="UNKNOWN"&&hist.prior_spatial_failure.local_owner_charge_reset===false&&budget.earlier_spatial_minus_nine_charge_reset===false&&E.spatial_historical_repair_packet.body.includes("28.735116752002796"));
ck("zero326_spatial_not_zero_lifetime_claim",budget.original326_spatial_not_started===true&&hist.prior_spatial_failure.original326_debit_is_not_a_zero_lifetime_cost_claim===true&&hist.original_outcome.spatial_started===false);
const owner=j(E.owner358_repair_review.body),external=j(E.external295_summary.body);
ck("owner358_295_source_reviews_bind_selected_repair",owner.status==="PASS_EXACT_SOURCE_REPAIR_UNCOMPILED"&&external.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&eq(pin(owner.selected_source),pin(n4.source))&&eq(pin(external.selected_source),pin(n4.source))&&external.reproduction.checks===155);
ck("295_whole_packet_authenticated_no_rerun",eq(pin(external.packet),pin(E.external295_whole.record))&&input.external_source_control.focused295_receipt===pin(E.external295_summary.record).computed_git_blob&&input.external_source_control.focused295_whole===pin(E.external295_whole.record).computed_git_blob);
ck("owner358_legacy82_slot_distinguished",hist.owner_attribution.current_owner===358&&hist.owner_attribution.historical_owner===82&&hist.owner_attribution.legacy_owner_review_82_slot_preserved===true);
ck("contract_runtime10_bindings",ct.runtime_files.length===10&&ct.runtime_files.every(r=>F[r.path]&&eq(pin(r.record),pin(F[r.path].record))));
ck("contract_history_budget_exact",eq(ct.retry_history,hist)&&eq(ct.retry_budget,budget));
ck("six114_first_host_unbound",ct.carrier_plan.six_source_component_changed===false&&ct.carrier_plan.six_source114_component_first==="21d1757076de0dc7b06cf3dc4b533fb2e2a88b93"&&["future_current_carrier","future_source","future_base","future_run","future_job"].every(k=>ct.carrier_plan[k]===null)&&ct.carrier_plan.host_authored_here===false&&ct.carrier_plan.old_provider_endpoint_reacquisition===false);
ck("no_old_suites_or_runtime_actions",eq(input.inherited_checks_executed,[])&&eq(input.external_source_control.inherited_suites_rerun,[])&&input.Python_executed===false&&input.Python_AST_executed===false&&input.Lean_executed===false&&["native_actions","provider_requests","ref_mutations","workflow_actions"].every(k=>input[k]===0));
return{schema:"p196-n4-spatial-retry-independent-focused-checks-v1",status:"PASS_SOURCE_ONLY_RETRY_DELTA_NO_NATIVE_AUTHORITY",input_record:{bytes:2187138,computed_git_blob:"5994e810ebf77875ba894f665d2124b2ce64ed06",sha256:"ddb3c17fae7e8463c0ae0e4de321a260b4defa4d074497e01c773fe142f48598"},selected_controller:expected["fresh2.py"],selected_scope:expected["scope.json"],selected_binding:expected["run-binding.inactive.json"],total:checks.length,passed:checks.length,failed:0,checks,review_authorship:"This lane did not author the N4 repair, spatial theorem or retry delta; inherited engine/host authorship is disclosed. No old suite was repeated.",native_or_provider_actions:0,inherited_suites_rerun:[],future_native_authority:null};
}
