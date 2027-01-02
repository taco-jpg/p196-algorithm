function assembleNative48Controller(input,H){
 const prior=input.prior_controller.raw, old=JSON.parse(input.prior_manifest.raw), m=JSON.parse(input.manifest.raw);
 let c=prior;const regions=[];
 function replace(name,before,after){const start=c.indexOf(before);if(start<0||c.indexOf(before,start+before.length)>=0)throw Error(name+": unique old region");regions.push({name,start_utf16:start,before,after});c=c.slice(0,start)+after+c.slice(start+before.length);}
 function fullFunction(name){const a=c.indexOf("\ndef "+name+"(");if(a<0)throw Error(name);const b=c.indexOf("\ndef ",a+2);return c.slice(a+1,b<0?c.length:b+1);}
 for(const [name,before,after] of [
 ["proof workflow route",'\nWORKFLOW_PATH="'+old.workflow_path+'"','\nWORKFLOW_PATH="'+m.workflow_path+'"'],
 ["proof checkpoint route",'\nCHECKPOINT_ROOT="'+old.checkpoint_root+'"','\nCHECKPOINT_ROOT="'+m.checkpoint_root+'"'],
 ["execution workflow route",'\nEXECUTION_WORKFLOW_PATH="'+old.workflow_path+'"','\nEXECUTION_WORKFLOW_PATH="'+m.workflow_path+'"'],
 ["execution checkpoint route",'\nEXECUTION_CHECKPOINT_ROOT="'+old.checkpoint_root+'"','\nEXECUTION_CHECKPOINT_ROOT="'+m.checkpoint_root+'"'],
 ["exact current manifest pin","MANIFEST_PIN="+JSON.stringify(input.prior_manifest.pin),"MANIFEST_PIN="+JSON.stringify(input.manifest.pin)],
 ["exact current counts","EXPECTED_COUNTS="+JSON.stringify(old.counts),"EXPECTED_COUNTS="+JSON.stringify(m.counts)],
 ["current exclusions","CURRENT_CONSUMED_COUNT=1183","CURRENT_CONSUMED_COUNT=1189"],
 ["output route",'OUT=Path(os.environ["RUNNER_TEMP"])/("p196-finite196-native47-"+os.environ["GITHUB_RUN_ID"])','OUT=Path(os.environ["RUNNER_TEMP"])/("p196-finite196-native48-"+os.environ["GITHUB_RUN_ID"])'],
 ["input route",'INPUTS=OUT.parent/("finite196-native47-inputs-"+os.environ["GITHUB_RUN_ID"])','INPUTS=OUT.parent/("finite196-native48-inputs-"+os.environ["GITHUB_RUN_ID"])']
 ])replace(name,before,after);
 const write=fullFunction("write_api");replace("evidence publication route",write,write.replaceAll("native47","native48"));
 const guard=fullFunction("activation_guard");replace("current activation consumer namespace",guard,guard.replaceAll("NATIVE47","NATIVE48"));
 replace("current manifest schema",'"P196_FINITE196_NATIVE47_MANIFEST_V1"','"P196_FINITE196_NATIVE48_MANIFEST_V1"');
 const frozen=input.historical_preparation;
 replace("freeze exact historical47 and append current233 blocks",prior.slice(frozen.before_span.offset,frozen.before_span.end),frozen.preload_utf8+frozen.prepared_utf8+input.authority_block.raw+input.physical_block.raw+input.selection_block.raw);
 const restore=fullFunction("restore_qualified");replace("copied authority origin label",restore,restore.replaceAll("COPIED_ACTUAL229_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL233_EXISTING_SCOPE_NO_REEXECUTION"));
 const main=fullFunction("main");replace("current batch output namespace",main,main.replaceAll("native47","native48").replaceAll("NATIVE47","NATIVE48"));
 const preserve=fullFunction("preserve_current_evidence");replace("current preserved evidence namespace",preserve,preserve.replaceAll("native47","native48").replaceAll("NATIVE47","NATIVE48"));
 let reverse=c;for(const r of regions.slice().reverse()){if(reverse.slice(r.start_utf16,r.start_utf16+r.after.length)!==r.after)throw Error("reverse "+r.name);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}
 if(reverse!==prior)throw Error("whole reverse");
 return{controller_utf8:c,controller:H.textPin(c),inverse:{schema:"P196_FINITE196_NATIVE48_CONTROLLER_EXACT_WHOLE_INVERSE_V1",status:"COMPLETE_FORWARD_AND_REVERSE_RECONSTRUCTION",before:input.prior_controller.pin,after:H.textPin(c),manifest:input.manifest.pin,regions,whole_forward_exact:true,whole_reverse_exact:true,source_type_runtime_gates_unchanged:true,old_source_type_invocations:0,old_original_endpoint_requests:0}};
}
