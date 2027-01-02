function checkNative36ObserverPreparation(d,H){
 const checks=[],findings=[],add=(name,pass)=>{const row={name,pass:!!pass};checks.push(row);if(!pass)findings.push(row);},eq=(a,b)=>H.equal(a,b);
 for(const[k,w]of Object.entries(d))if(w&&w.pin&&typeof w.raw==="string"){add("whole exact input "+k,eq(H.textPin(w.raw),w.pin));if(w.data!==undefined)add("literal parsed input "+k,eq(JSON.parse(w.raw),w.data));}
 const P=Function(d.plan_builder.raw+";return buildNative36ObserverPreparation;")()(d,H);
 const S=Function(d.source_builder.raw+";return deriveNative36ObserverSource;")()(d.prior_source35,d.plan,H);
 add("complete plan builder output",P.raw===d.plan.raw);
 add("complete source builder output",S.source===d.source.raw);
 add("complete plan inverse",eq(P.inverse,d.plan_inverse.data));
 add("complete source inverse",eq(S.inverse,d.source_inverse.data));
 let f=d.prior_source35.raw;for(const[i,e]of d.source_inverse.data.ordered_edits.entries()){add("exact source forward slice "+i,f.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
 add("full source forward equality",f===d.source.raw);
 let r=d.source.raw;for(const[i,e]of [...d.source_inverse.data.ordered_edits].reverse().entries()){add("exact source inverse slice "+i,r.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}
 add("full source reverse equality",r===d.prior_source35.raw);
 add("only eleven current namespace/plan edits",d.source_inverse.data.ordered_edits.length===11&&d.source_inverse.data.ordered_edits.every(e=>e.label==="Fresh route excluding subsequent digits"||e.label==="Exact unbound immutable plan"));
 const previous=d.prior35_source_inverse.data;let q=d.prior_source35.raw;
 for(const[i,e]of [...previous.ordered_edits].reverse().entries()){add("prior35 exact source inverse slice "+i,q.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);q=q.slice(0,e.at_utf16)+e.before+q.slice(e.at_utf16+e.after.length);}
 add("unentered35 source derives from complete actual34 observer",q===d.actual34_source.raw&&eq(previous.before,d.actual34_source.pin)&&eq(previous.after,d.prior_source35.pin));
 const p=d.plan.data,old=d.prior_plan35.data,m=d.manifest.data;
 for(const k of ["counts","excluded_source_count","limits","targets","expected_runtime","allowed_axioms","original_hash_utf8_helpers","execution","official_sdk_modules","historical_native11_pre_entry","held_base_safety_actual_authority","unbound_fields"])add("literal observer-plan field "+k,eq(p[k],old[k]));
 add("full current manifest baseline",eq(p.baseline,m.baseline)&&eq(p.expected_inputs_verified.baseline,m.baseline)&&eq(p.expected_restore.authority,m.baseline));
 add("exact current controls",eq(p.frozen.controller,d.controller.pin)&&eq(p.frozen.manifest,d.manifest.pin)&&eq(p.frozen.workflow,d.workflow.pin));
 add("all nine full input tuples literal",eq(p.expected_inputs_verified.verified,old.expected_inputs_verified.verified)&&eq(p.targets,m.build_order));
 add("all195 complete restore projections literal",eq(p.expected_restore.providers,old.expected_restore.providers)&&p.expected_restore.providers.length===195&&p.expected_restore.object_bytes===105690600);
 for(const[k,v]of Object.entries(old.expected_restore))if(k!=="authority")add("literal restoration gate "+k,eq(p.expected_restore[k],v));
 for(const[k,v]of Object.entries(old.prior_actual_authority))add("literal complete prior actual authority "+k,eq(p.prior_actual_authority[k],v));
 add("no new actual adoption inserted",eq(p.prior_actual_authority.adoption,old.prior_actual_authority.adoption)&&p.prior_actual_authority.native35_zero_entry_history.new_adoption_created===false);
 add("complete actual35 zero-entry proof and uninvoked plan",eq(p.prior_actual_authority.native35_zero_entry_history,{closure:d.zero35.pin,history:d.zero35.data,new_adoption_created:false,observer_invoked:false,adopter_invoked:false}));
 add("root syntax job stays separate from native origin",p.syntax_only_preflight.not_the_current_native_origin===true&&eq(p.syntax_only_preflight.result,d.python_result.pin)&&eq(p.syntax_only_preflight.receipt,d.python_receipt.pin));
 for(const k of ["id","job_id","head","stage"])add("unassigned actual origin "+k,p.expected_run[k]===null);
 for(const k of ["control_peer","release","activation"])add("unassigned actual control "+k,p.frozen[k]===null);
 for(const k of ["stage_commit","peer","release"])add("unassigned actual activation "+k,p.original_activation[k]===null);
 for(const k of ["publisher_invocations","actual_native_activations","activation_receipt","publisher_entry","publication_result","initial_stage_checkpoint","initial_stage_readback","actual_activation_parent","actual_activation_head"])add("unassigned current publication "+k,p.current_publication_history[k]===null);
 add("no actual stage guessed",p.root_stage_readback===null);
 const runtime=s=>s.split("\n").filter(x=>x.includes('const suffix="/native'));
 add("exact native311 runtime path through actual34/35/36",eq(runtime(d.source.raw),runtime(d.actual34_source.raw))&&runtime(d.source.raw).length===1&&runtime(d.source.raw)[0].includes("native311-runtime-"));
 add("exact fresh observer schema and source plan pin",p.schema==="P196_FINITE196_NATIVE36_OBSERVER_PLAN_V1"&&p.input_contract.schema==="P196_FINITE196_NATIVE36_OBSERVER_INPUT_V1"&&d.source.raw.includes("const EXPECTED_PLAN="+JSON.stringify(d.plan.pin)+";"));
 new Function(d.source.raw);add("JavaScript syntax construction only; observer not invoked",true);
 return{schema:"P196_NATIVE36_UNBOUND_OBSERVER_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_UNBOUND_PREPARATION_ONLY",subject:{source:d.source.pin,plan:d.plan.pin},comparisons:checks.length,checks,findings,
 prior_actual_source:d.actual34_source.pin,retained_unentered35:{source:d.prior_source35.pin,plan:d.prior_plan35.pin,zero_entry_closure:d.zero35.pin},
 current_controls:{manifest:d.manifest.pin,controller:d.controller.pin,workflow:d.workflow.pin},
 execution:{actual_observer_invocations:0,actual_adopter_invocations:0,source_type_compiler_invocations:0,native_invocations:0,publisher_invocations:0,original_endpoints:0,ref_actions:0}};
}
