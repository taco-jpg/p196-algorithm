function reviewSource289(I,R,H){
const rows=[],N=R.normalizer(I.definitions),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const check=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});
const s=I.source,a=I.audit,p=I.parent,pa=I.parentAudit;
const name="same_selected_six_column_reentry_finite_departure",pn="same_selected_base_one_five_zero_lower_four_return";
const sd=R.declaration(s,name),ad=R.declaration(a,name+"_literal"),pd=R.declaration(p,pn);
const pan=Array.from(pa.matchAll(/^theorem (\w+)/gm),m=>m[1]);check("accepted_parent_literal_inventory",pan.length===1);
const pad=R.declaration(pa,pan[0]);
check("exact_source_direct_vs_carrier",I.sourceDirect===s);
check("exact_audit_direct_vs_carrier",I.auditDirect===a);
check("sole_actual_parent_import",eq(Array.from(s.matchAll(/^import (.+)$/gm),m=>m[1]),["OneEightLow111BaseOneFiveZeroLowerFourReturnCore"]));
check("one_public_endpoint",eq(Array.from(s.matchAll(/^theorem (\w+)/gm),m=>m[1]),[name]));
check("one_full_literal_endpoint",eq(Array.from(a.matchAll(/^theorem (\w+)/gm),m=>m[1]),[name+"_literal"]));
check("full_original22_counts",sd.groups.length===22&&ad.groups.length===22&&pd.groups.length===22&&pad.groups.length===22);
sd.groups.forEach((g,i)=>{
check("current_literal_input_"+i,g.name===ad.groups[i].name&&eq(N(g.ast),N(ad.groups[i].ast)));
check("accepted_parent_input_"+i,g.name===pd.groups[i].name&&eq(N(g.ast),N(pd.groups[i].ast)));
});
check("whole_current_result_literal",eq(N(sd.resultAst),N(ad.resultAst)));
check("whole_accepted_parent_retained",sd.resultAst[0]==="op"&&sd.resultAst[1]==="∧"&&eq(N(sd.resultAst[2]),N(pd.resultAst)));
check("whole_parent_literal_join",eq(N(sd.resultAst[2]),N(pad.resultAst)));
check("current_new_result_exact",eq(N(sd.resultAst[3]),N(R.parse("SixColumnFirstDeparture P U W L finish"))));
check("literal_exact_application",ad.body.replace(/\s+/g," ").trim()==="by exact "+name+" "+sd.groups.map(g=>g.name).join(" "));
for(const [label,body,suffix]of [["source",s,""],["audit",a,"_literal"]]){
check(label+"_checks",eq(Array.from(body.matchAll(/^#check (\w+)/gm),m=>m[1]),[name+suffix]));
check(label+"_axioms",eq(Array.from(body.matchAll(/^#print axioms (\w+)/gm),m=>m[1]),[name+suffix]));
}
for(const n of ["SixColumnReentryGuard","SixColumnDeparture","SixColumnFirstDeparture"]){
const d=R.defFrom(s,n),t=I.definitions[n];check(n+"_complete_definition",eq(d.params,t.params)&&eq(N(d.ast),N(t.ast)));
}
for(const [n,body]of [["BaseOneFiveZeroLowerFourReturn",p],["LowerFourMatchedExit",I.source242],["LowerFourRunState",I.source242],["Admissible",I.foundation]]){
const d=R.defFrom(body,n),t=I.definitions[n];check("actual_"+n+"_definition",eq(d.params,t.params)&&eq(N(d.ast),N(t.ast)));
}
const helperResults={
index_shift:"finish+6*(count+1)=(finish+6)+6*count",
no_zero_fuel:"False",
advance_fuel:"W-(finish+6)≤fuel",
advance_rank:"W-(finish+6)<W-finish",
entry_room:"finish+2<W",
exact_return_step:"LowerFourMatchedExit P U W L (finish+6) ∧ (finish+6)+2<W ∧ (P ((finish+6)+1)=0 ∨ P ((finish+6)+1)=1)",
explicit_departure:"SixColumnDeparture P U L finish",
immediate_departure:"SixColumnFirstDeparture P U W L finish",
prepend_return:"SixColumnFirstDeparture P U W L finish",
finite_departure_by_fuel:"∀ finish,W-finish≤fuel → LowerFourMatchedExit P U W L finish → SixColumnFirstDeparture P U W L finish"};
for(const[n,result]of Object.entries(helperResults))check("helper_complete_result_"+n,eq(N(R.declaration(s,n).resultAst),N(R.parse(result))));
const er=R.declaration(s,"exact_return_step").body;
check("same_existing_return_witness",er.includes("returnFinish,packet,same,base")&&er.includes("packet.2.2.2.2")&&er.includes("packet.2.1")&&er.includes("returnFinish=finish+6 := same"));
check("return_rewrite_all_fields",er.includes("rw [sameIndex] at state room base"));
const im=R.declaration(s,"immediate_departure").body;
check("immediate_count_zero",im.includes("refine ⟨0,")&&im.includes("Or.inl rfl")&&im.includes("Nat.not_lt_zero"));
const pre=R.declaration(s,"prepend_return").body;
check("prepend_count_successor",pre.includes("refine ⟨count+1,"));
check("prepend_final_index_once",pre.includes("finish+6*(count+1)=(finish+6)+6*count"));
check("preserve_endpoint_and_not_guard",pre.includes("exact lastEntry")&&pre.includes("exact lastNot")&&pre.includes("exact lastDeparture"));
check("later_base_zero_preserved",pre.includes("rcases lastBase with zero | positive")&&pre.includes("exact current.2.2"));
check("all_entries_not_endpoint_only",pre.includes("intro t ht")&&pre.includes("exact entries t before"));
check("all_edges_retained",pre.includes("exact edges t before")&&pre.includes("⟨guard,returned,advance_rank"));
const fuel=R.declaration(s,"finite_departure_by_fuel").body;
check("nat_fuel_induction",fuel.includes("induction fuel with"));
check("zero_fuel_uses_existing_room",fuel.includes("no_zero_fuel W finish bound")&&fuel.includes("entry_room"));
check("only_positive_dispatch_recurses",fuel.includes("have returned := step finish state guard")&&fuel.includes("have tail := ih (finish+6)"));
check("recursive_bound_is_derived",fuel.includes("advance_fuel W finish fuel bound current.2.1"));
check("failure_returns_immediate",fuel.includes("exact immediate_departure P U W L finish state guard"));
check("one_current_parent_and_one_generic_dispatch",(sd.body.match(/same_selected_base_one_five_zero_lower_four_return/g)||[]).length===2);
check("all_six_physical_guards_consumed",sd.body.includes("guard.1 guard.2.1 guard.2.2.1")&&sd.body.includes("guard.2.2.2.1 guard.2.2.2.2.1 guard.2.2.2.2.2"));
check("fixed_context_no_reset",sd.body.includes("P U W L i hP hU hT hR hQ hLW hGrowP hPU hP0")&&sd.body.includes("hcU hcT hcR hcQ hcB hcC hsmall state"));
check("original_parent_returned",sd.body.includes("exact ⟨parent,finite_departure_by_fuel"));
check("fuel_is_exact_initial_width_difference",sd.body.includes("(W-finish) finish (Nat.le_refl (W-finish)) atExit"));
const clean=R.strip(s).replace(/^#print axioms.*$/gm,"");
check("no_admission_or_native_decision",!/\b(sorry|admit|axiom|native_decide|by_contra|unsafe)\b/.test(clean));
check("no_reserved_repeat_binder",!/\brepeat\b/.test(clean));
for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"])check("source_option_"+o,s.includes("set_option "+o)&&a.includes("set_option "+o));
const admission=I.admission;
check("actual_parent_status",admission.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
check("actual_parent_source_pin",admission.source.git_blob_sha1===H.fingerprint(p).git_blob_sha1);
check("actual_parent_audit_pin",admission.full_literal_audit.git_blob_sha1===H.fingerprint(pa).git_blob_sha1);
check("actual_parent_run_tuple",admission.native.run_id===52726960748&&admission.native.job_id===163186564530&&admission.native.run_attempt===1&&admission.native.head==="46db8875e737ff0bed11c41a5e913dadf72fa6b4");
check("actual_parent_three_gates",eq(admission.native.three_stages.map(x=>x.kind),["compile","default_replay","full_literal_audit"]));
const guard=N(R.defFrom(s,"SixColumnReentryGuard").ast),depart=N(R.defFrom(s,"SixColumnDeparture").ast);
function split(x,op){return x[0]==="op"&&x[1]===op?[x[2],...split(x[3],op)]:[x];}
const atoms=split(guard,"∧"),alternatives=split(depart,"∨");
check("six_guard_atoms",atoms.length===6);check("six_ordered_departures",alternatives.length===6);
const atomIndex=new Map(atoms.map((x,i)=>[JSON.stringify(x),i]));
function ev(x,bits){if(x[0]==="op"&&x[1]==="∧")return ev(x[2],bits)&&ev(x[3],bits);if(x[0]==="op"&&x[1]==="∨")return ev(x[2],bits)||ev(x[3],bits);if(x[0]==="op"&&(x[1]==="="||x[1]==="≠")){const k=atomIndex.get(JSON.stringify(["op","=",x[2],x[3]]));if(k===undefined)throw Error("unrecognized physical guard atom");return x[1]==="="?bits[k]:!bits[k];}throw Error("unexpected Boolean AST");}
const cases=[];for(let m=0;m<64;m++){const bits=Array.from({length:6},(_,i)=>!!(m&(1<<i))),g=ev(guard,bits),truth=alternatives.map(x=>ev(x,bits)),first=bits.findIndex(x=>!x);cases.push({bits,guard:g,departure:ev(depart,bits),true_alternatives:truth.flatMap((b,i)=>b?[i]:[]),first_failure:first,pass:ev(depart,bits)===!g&&truth.filter(Boolean).length===(g?0:1)&&(g||truth[first])});}
check("guard_partition_all64",cases.length===64&&cases.every(x=>x.pass));
const first=N(R.defFrom(s,"SixColumnFirstDeparture").ast);
check("existential_count_retained",first[0]==="bind"&&first[1]==="∃");
const raw=R.defFrom(s,"SixColumnFirstDeparture").raw.body;
check("every_prior_entry_closed_interval",raw.includes("∀ t,t≤count → LowerFourMatchedExit"));
check("every_prior_full_return_open_interval",raw.includes("∀ t,t<count →")&&raw.includes("BaseOneFiveZeroLowerFourReturn P U W L (finish+6*t)"));
check("strict_rank_on_each_edge",raw.includes("W-(finish+6*(t+1))<W-(finish+6*t)"));
check("immediate_or_later_zero_one",raw.includes("(count=0 ∨ P ((finish+6*count)+1)=0 ∨")&&raw.includes("P ((finish+6*count)+1)=1)"));
return{schema:"SOURCE289_INDEPENDENT_CURRENT_REVIEW_V1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),records:rows,logical_partition:{count:64,passed:cases.filter(x=>x.pass).length,records:cases,qualification:"Synthetic Boolean guard assignments, not actual digit trajectories or a Lean execution."},native:false,author_suite_rerun:false,old_suite_rerun:false};
}