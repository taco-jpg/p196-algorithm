function deriveDiagnosticSuccessor(t,G){
const oldD={text:t.old_diagnostic,pin:G.textPin(t.old_diagnostic)},newD={text:t.corrected_diagnostic,pin:G.textPin(t.corrected_diagnostic)},root=JSON.parse(t.root_correction);
if(oldD.text.split(root.inverse.before).length!==2||oldD.text.replace(root.inverse.before,root.inverse.after)!==newD.text)throw Error("diagnostic delta");
const ci=JSON.parse(t.old_inputs);ci.workflow_operations.push({label:"corrected_diagnostic_native625_sha256",before:oldD.pin.sha256,after:newD.pin.sha256,expected_count:1});
const out=eval("("+t.old_generator+")")(ci,G);
out.inverse.diagnostic={baseline:oldD.pin,current:newD.pin,root_authority:G.textPin(t.root_correction),groups:[{label:"native_context_prefix",regions:[{before:root.inverse.before,after:root.inverse.after,baseline_start_utf16:root.inverse.offsets[0],current_start_utf16:root.inverse.offsets[0]}]}],forward_exact:true,reverse_exact:true};
out.inverse.qualification+=" The diagnostic additionally changes only its native_id literal from carry624 to carry625, matching the unchanged wrapper; the workflow updates its exact helper digest. All diagnostic file/context/action guards and limits remain unchanged.";
const inverse=JSON.stringify(out.inverse,null,2)+"\n",ai=JSON.parse(t.old_API_inputs);let changed=0;
for(const f of ai.files)if(G.textPin(f.current_text).git_blob===oldD.pin.git_blob){f.current_text=newD.text;changed++;}if(changed!==1)throw Error("API helper slots");ai.inverse=G.textPin(inverse);
const api=JSON.stringify(eval("("+t.old_API_generator+")")(ai,G),null,2)+"\n",runtime=JSON.parse(t.old_runtime);
runtime.rows.find(r=>r.pin.git_blob===G.textPin(t.old_workflow).git_blob).pin=G.textPin(out.workflow);
runtime.rows.find(r=>r.pin.git_blob===oldD.pin.git_blob).pin=newD.pin;
runtime.diagnostic_correction={root_authority:G.textPin(t.root_correction),baseline_diagnostic:oldD.pin,current_diagnostic:newD.pin,held_candidate:"9d15d70ebfd8c131ba8ecfcb94a440eced5a60c1",no_ref_activated:true};
const rt=JSON.stringify(runtime,null,2)+"\n",contract=JSON.parse(t.old_contract);
contract.workflow=G.textPin(out.workflow);contract.api=G.textPin(api);contract.inverse=ai.inverse;contract.runtime=G.textPin(rt);contract.diagnostic_correction=runtime.diagnostic_correction;contract.diagnostic_scope="Read-only failure display, exact native625 context; no source/proof/strict-gate or resource change. Historical candidate remains immutable and unactivated.";
return{core_inputs:JSON.stringify(ci,null,2)+"\n",workflow:out.workflow,inverse,API_inputs:JSON.stringify(ai,null,2)+"\n",api,runtime:rt,contract:JSON.stringify(contract,null,2)+"\n",unchanged_outer:out.outer,unchanged_wrapper:out.wrapper};
}