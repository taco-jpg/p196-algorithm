function correctThirdPreimageCheckoutSize(base,stage,finding,draftReadback,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),F=clone(base),f=F.files,c=F.config,history="history/checkout_size_guard_correction_0001/",before={},checks=[];
 for(const v of Object.values(f))v.existing_blob=true;
 const json=(p,x)=>{const raw=JSON.stringify(x,null,2)+"\n";f[p]={raw,pin:H.pinText(raw),existing_blob:false};return f[p].pin;},pin=p=>f[p].pin,desc=p=>({path:p,...pin(p)});
 const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
 const save=p=>{if(!before[p]){before[p]=clone(f[p]);f[history+"before/"+p]={...clone(f[p]),existing_blob:true};}};
 const edit=(p,label,from,to,n)=>{save(p);const old=f[p],count=old.raw.split(from).length-1;if(count!==n)throw Error("current narrow selector "+p+" "+count);const parts=old.raw.split(from),offsets=[];let text=parts[0];for(let i=1;i<parts.length;i++){offsets.push(text.length);text+=to+parts[i];}let inverse=text;for(let i=offsets.length-1;i>=0;i--)inverse=inverse.slice(0,offsets[i])+from+inverse.slice(offsets[i]+to.length);if(inverse!==old.raw)throw Error("current inverse "+p);f[p]={raw:text,pin:H.pinText(text),existing_blob:false};return{label,from,to,count:n,result_offsets:offsets,before:old.pin,after:f[p].pin};};
 const addendum=[];
 addendum.push({path:"restore_inputs.py",operation:edit("restore_inputs.py","Exact current checkout maximum; retain strict upper bound","800836","1442482",4)});
 const oldPlan=JSON.parse(f["plan.json"].raw),plan=clone(oldPlan);save("plan.json");plan.restorer_sha256=pin("restore_inputs.py").sha256;json("plan.json",plan);
 addendum.push({path:"run_first_compile.py",operation:edit("run_first_compile.py","Bind current plan after exact checkout maximum correction",before["plan.json"].pin.sha256,pin("plan.json").sha256,1)});
 const aggregate=clone(JSON.parse(f["derivation/current_program_derivatives.json"].raw));
 for(const row of addendum){const d=aggregate.programs.find(x=>x.path===row.path);if(!d)throw Error("missing original derivative");d.operations.push(row.operation);d.result=pin(row.path);const p="derivation/programs/"+row.path.replaceAll("/","__")+".json";save(p);json(p,d);}
 aggregate.operations=aggregate.programs.reduce((n,d)=>n+d.operations.length,0);aggregate.substitutions=aggregate.programs.reduce((n,d)=>n+d.operations.reduce((a,e)=>a+e.count,0),0);
 save("derivation/current_program_derivatives.json");json("derivation/current_program_derivatives.json",aggregate);
 const named=JSON.parse(f["metadata/named_dispatch_fields.json"].raw);save("metadata/named_dispatch_fields.json");named.bindings=named.bindings.map(row=>({...row,identity:row.path==="source_manifest.json"?null:clone(pin(row.path))}));json("metadata/named_dispatch_fields.json",named);
 const dispatch=JSON.parse(f["activation_dispatch_contract.json"].raw);save("activation_dispatch_contract.json");dispatch.bindings=named.bindings;json("activation_dispatch_contract.json",dispatch);
 const ops=clone(base.required_operations_fields),dec=clone(base.required_decoder_fields);
 Object.assign(ops,{restorer_sha256:pin("restore_inputs.py").sha256,plan_sha256:pin("plan.json").sha256,coordinator_sha256:pin("run_first_compile.py").sha256,source_manifest_sha256:null});
 Object.assign(dec,{plan_sha256:pin("plan.json").sha256,source_manifest_sha256:null});
 f[history+"finding.json"]={raw:finding.raw,pin:finding.pin,existing_blob:true};
 const readbackRaw=JSON.stringify(draftReadback,null,2)+"\n";f[history+"blocked_draft_exact_readback.json"]={raw:readbackRaw,pin:H.pinText(readbackRaw),existing_blob:false};
 for(const p of ["source_manifest.json","review_request.json","owned_decoder/review_request.json","validation/current_resolved_summary.json","README.md"])save(p);
 eq("current_exact_source_unchanged",pin("compile_source/"+c.name+".lean.txt"),c.source);
 eq("requirements_unchanged",pin("requirements.json"),base.files["requirements.json"].pin);
 eq("index_unchanged",pin("checkout_payload_index.json"),base.files["checkout_payload_index.json"].pin);
 const index=JSON.parse(f["checkout_payload_index.json"].raw);eq("index_current_maximum",index.maximum_payload_bytes,1442482);
 eq("strict_maximum_occurrences",f["restore_inputs.py"].raw.split("1442482").length-1,4);
 eq("obsolete_maximum_absent",f["restore_inputs.py"].raw.includes("800836"),false);
 eq("row_bounds_updated",f["restore_inputs.py"].raw.split("0 <= row['bytes'] <= 1442482").length-1,3);
 eq("declared_maximum_equality_updated",f["restore_inputs.py"].raw.includes("index['maximum_payload_bytes'] == 1442482"),true);
 eq("strict_restoration_status_retained",f["restore_inputs.py"].raw.includes("requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'"),true);
 eq("plan_restorer_current",plan.restorer_sha256,pin("restore_inputs.py").sha256);
 eq("plan_only_restorer_pin_changed",Object.keys(plan).filter(k=>JSON.stringify(plan[k])!==JSON.stringify(oldPlan[k])),["restorer_sha256"]);
 eq("coordinator_current_plan",f["run_first_compile.py"].raw.includes(pin("plan.json").sha256),true);
 eq("coordinator_old_plan_absent",f["run_first_compile.py"].raw.includes(before["plan.json"].pin.sha256),false);
 const changedProgramPaths=addendum.map(x=>x.path).sort();
 for(const d of stage.derivations)if(!changedProgramPaths.includes(d.path))eq("unaffected_program:"+d.path,pin(d.path),base.files[d.path].pin);
 for(const row of addendum){const d=aggregate.programs.find(x=>x.path===row.path);eq("new_derivative_result:"+row.path,d.result,pin(row.path));eq("old_derivative_prefix_retained:"+row.path,d.operations.slice(0,-1),stage.derivations.find(x=>x.path===row.path).operations);}
 eq("cumulative_program_counts",[aggregate.program_count,aggregate.operations,aggregate.substitutions],[10,94,159]);
 const allowedOps=new Set(["restorer_sha256","plan_sha256","coordinator_sha256","source_manifest_sha256"]),allowedDec=new Set(["plan_sha256","source_manifest_sha256"]);
 eq("only_required_ops_dependency_pins_change",Object.keys(ops).filter(k=>JSON.stringify(ops[k])!==JSON.stringify(base.required_operations_fields[k])).sort(),[...allowedOps].sort());
 eq("only_required_decoder_dependency_pins_change",Object.keys(dec).filter(k=>JSON.stringify(dec[k])!==JSON.stringify(base.required_decoder_fields[k])).sort(),[...allowedDec].sort());
 eq("consumer_field_counts_unchanged",[Object.keys(ops).length,Object.keys(dec).length],[124,49]);
 for(const field of ["restorer_sha256","plan_sha256","coordinator_sha256"]){const row=named.bindings.find(x=>x.field===field);eq("dispatch_current:"+field,row.identity,pin(row.path));}
 eq("activation_contract_current_bindings",dispatch.bindings,named.bindings);
 eq("existing_source_predicate_calls",F.subject_programs_executed,0);
 const failures=checks.filter(x=>!x.pass);if(failures.length){return{failed:failures,checks,files:f,before,addendum};}
 const checkData={schema:c.base_schema+"-checkout-size-current-delta-checks-v1",status:"PASS",passed:checks.length,failed:[],checks,accepted_checks_replayed:0,subject_calls:0};
 json(history+"current_delta_checks.json",checkData);
 const correction={schema:c.base_schema+"-checkout-size-correction-v1",status:"FOUR_EXACT_MAXIMUM_LITERALS_CORRECTED_INERT",blocked_draft:finding.data.subject,finding:desc(history+"finding.json"),accepted_prior_source_and_data_checks_retained:1133,accepted_prior_outer_checks_retained:647,prior_coverage_gap:"The initial successful static rows did not cover the inherited 800836-byte maximum. They are retained, not rerun or described as covering this guard.",new_current_delta_checks:checks.length,operative_changes:addendum,dependent_plan_change:{before:before["plan.json"].pin,after:pin("plan.json"),only_field:"/restorer_sha256"},required_operations_fields_changed:[...allowedOps],required_decoder_fields_changed:[...allowedDec],source_unchanged:true,source_programs_executed:0,compiler_calls:0,original_calls:0,decoder_calls:0,activation_calls:0,ref_calls:0};
 json(history+"correction_contract.json",correction);
 const summary=JSON.parse(before["validation/current_resolved_summary.json"].raw);Object.assign(summary,{status:"PASS_CURRENT_STATIC_BINDINGS_AFTER_CHECKOUT_SIZE_CORRECTION",retained_source_data_successes:1133,retained_outer_successes:647,retained_prior_draft_status:"BLOCKED_BY_UNCOVERED_CHECKOUT_MAXIMUM",current_checkout_size_delta_successes:checks.length,total_successful_current_comparisons:1133+checks.length,coverage_gap:correction.prior_coverage_gap,unresolved_failures:0,current_correction_contract:desc(history+"correction_contract.json")});json("validation/current_resolved_summary.json",summary);
 const extra="\n## Exact checkout maximum correction\n\nThe first inert draft "+finding.data.subject.commit+" retained four 800,836-byte checkout maximum literals. That static blocker is preserved as THIRD-AUTHOR-C03; no target was activated. The current child changes only those four strict maxima to the exact 1,442,482-byte maximum, with the resulting plan/coordinator/dispatch/manifest/request pins rebound. All other programs, source bytes and inputs remain unchanged. The earlier 1,133 source/data and 647 outer successes are retained as partial coverage and were not replayed; "+checks.length+" narrow current delta checks resolve the specific guard and dependent pins. Actual compilation and resource use remain unmeasured.\n";
 f["README.md"]={raw:before["README.md"].raw+extra,pin:H.pinText(before["README.md"].raw+extra),existing_blob:false};
 F.required_operations_fields=ops;F.required_decoder_fields=dec;F.current_checks=1133+checks.length;F.correction={history,checkData,correction,before,addendum};return F;
}
return correctThirdPreimageCheckoutSize;
