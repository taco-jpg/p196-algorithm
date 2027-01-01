function checkGuard27CorrectedFreeze(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p}),P=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),J=n=>JSON.parse(I[n].raw);
 for(const [n,w]of Object.entries(I)){eq("Refreeze whole identity "+n,H.textPin(w.raw),P(w.pin));ok("Refreeze full readback "+n,w.readback===true);}
 const v=J("refreeze_inverse"),it=J("activation_corrected_interface"),a=J("authority"),fa=J("frozen_authority");
 eq("Historical freeze retained",v.superseded_initial_freeze,P(I.freeze_inverse.pin));eq("Precise preentry correction",v.preentry_correction,P(I.activation_correction_inverse.pin));eq("Corrected interface",v.current_interface,P(I.activation_corrected_interface.pin));eq("Same Root frozen authority",v.authority_unchanged_from_initial_freeze,P(I.frozen_authority.pin));eq("Exact prescribed five fields",v.exact_fields,it.root_freeze_fields);
 eq("Authority still exactly two assignments",fa,{...a,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true});
 eq("Two current refrozen documents",v.files.map(r=>r.name),["controller","workflow"]);
 for(const n of ["controller","workflow"]){const r=v.files.find(r=>r.name===n);eq("Refreeze before pin "+n,r.before,P(I["activation_corrected_"+n].pin));eq("Refreeze after pin "+n,r.after,P(I["refrozen_"+n].pin));eq("Refreeze complete before "+n,r.before_text,I["activation_corrected_"+n].raw);eq("Refreeze complete after "+n,r.after_text,I["refrozen_"+n].raw);}
 const cc=I.activation_corrected_controller.raw,fc=I.refrozen_controller.raw,cw=I.activation_corrected_workflow.raw,fw=I.refrozen_workflow.raw;
 let constructed=cc.replace('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(P(I.authority.pin)),"AUTHORITY_PIN="+JSON.stringify(P(I.frozen_authority.pin)));
 eq("Only two current controller freeze assignments",constructed,fc);
 eq("Only workflow controller identity assignment",cw.replace("CONTROLLER_PIN="+JSON.stringify(P(I.activation_corrected_controller.pin)),"CONTROLLER_PIN="+JSON.stringify(P(I.refrozen_controller.pin))),fw);
 eq("Current controller backward exact",fc.replace('PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"').replace("AUTHORITY_PIN="+JSON.stringify(P(I.frozen_authority.pin)),"AUTHORITY_PIN="+JSON.stringify(P(I.authority.pin))),cc);
 eq("Current workflow backward exact",fw.replace("CONTROLLER_PIN="+JSON.stringify(P(I.refrozen_controller.pin)),"CONTROLLER_PIN="+JSON.stringify(P(I.activation_corrected_controller.pin))),cw);
 eq("Whole corrected versus superseded frozen controller",fc,I.frozen_controller.raw.replace('"original-guard26-ACTIVATE.json"','"original-guard27-ACTIVATE.json"'));
 eq("Whole corrected versus superseded frozen workflow",fw,I.frozen_workflow.raw.replace("CONTROLLER_PIN="+JSON.stringify(P(I.frozen_controller.pin)),"CONTROLLER_PIN="+JSON.stringify(P(I.refrozen_controller.pin))));
 const reader=fc.split("\n").find(l=>l.includes('raw=(Path(os.environ["RUNNER_TEMP"])'))?.match(/\/"([^"]+)"/)?.[1],writer=fw.match(/\(root\/"([^"]+)"\)\.write_bytes\(activation_raw\)/)?.[1];
 eq("Final actual reader writer join",reader,writer);eq("Final live activation filename",reader,"original-guard27-ACTIVATE.json");eq("Refreeze records exact basename",v.current_live_activation_temp_basename,reader);eq("Refreeze records uppercase stage basename",v.required_controller_stage_basename,"CONTROLLER.py");
 eq("No obsolete live26 paths under final freeze",fc.match(/original-guard26-[^"'\s]*/g)||[],[]);
 const write=fw.match(/\(root\/"([^"]+)"\)\.write_bytes\(raw\)/)?.[1],exec=fw.match(/run: python3 "\$RUNNER_TEMP\/([^"]+)"/)?.[1];eq("Final written controller execution join",write,exec);eq("Final controller temp basename",exec,"original-guard27-controller.py");
 eq("Manifest unchanged through refreeze",fa.manifest,J("authority").manifest);eq("Selection unchanged through refreeze",fa.selection,J("authority").selection);eq("936 context unchanged through refreeze",fa.current_consumption_context,J("authority").current_consumption_context);eq("No execution in refreeze",v.source_provider_type_execution,0);eq("No ref action in refreeze",v.refs,0);
 return{schema:"P196_GUARD27_CORRECTED_ROOT_FREEZE_INDEPENDENT_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),execution:0};
}
