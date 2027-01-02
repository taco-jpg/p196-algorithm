function deriveNative44Controller(input,H){
 const original=input.prior_controller.raw;let current=original;const regions=[];
 const edit=(name,before,after)=>{const at=current.indexOf(before);if(at<0||current.indexOf(before,at+1)>=0)throw Error("Nonunique exact region "+name);regions.push({name,start_utf16:at,before,after});current=current.slice(0,at)+after+current.slice(at+before.length);};
 const line=(name,before,after)=>edit(name,"\n"+before+"\n","\n"+after+"\n");
 const fn=name=>{const a=current.indexOf("def "+name+"(");if(a<0)throw Error(name);const b=current.indexOf("\ndef ",a+5);return current.slice(a,b<0?undefined:b);};
 line("workflow route",'WORKFLOW_PATH=".github/workflows/research-494839-finite196-native43-once.yml"','WORKFLOW_PATH=".github/workflows/research-494839-finite196-native44-once.yml"');
 line("checkpoint route",'CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native43"','CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native44"');
 line("execution workflow route",'EXECUTION_WORKFLOW_PATH=".github/workflows/research-494839-finite196-native43-once.yml"','EXECUTION_WORKFLOW_PATH=".github/workflows/research-494839-finite196-native44-once.yml"');
 line("execution checkpoint route",'EXECUTION_CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native43"','EXECUTION_CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native44"');
 const mline=/^MANIFEST_PIN=.*$/m.exec(current)[0];line("exact fresh manifest pin",mline,"MANIFEST_PIN="+JSON.stringify(input.manifest.pin));
 const countline=/^EXPECTED_COUNTS=.*$/m.exec(current)[0];line("exact actual221 and ten target counts",countline,"EXPECTED_COUNTS="+JSON.stringify(input.counts));
 line("current1171 exclusions","CURRENT_CONSUMED_COUNT=1163","CURRENT_CONSUMED_COUNT=1171");
 line("output directory",'OUT=Path(os.environ["RUNNER_TEMP"])/("p196-finite196-native43-"+os.environ["GITHUB_RUN_ID"])','OUT=Path(os.environ["RUNNER_TEMP"])/("p196-finite196-native44-"+os.environ["GITHUB_RUN_ID"])');
 line("input cache directory",'INPUTS=OUT.parent/("finite196-native43-inputs-"+os.environ["GITHUB_RUN_ID"])','INPUTS=OUT.parent/("finite196-native44-inputs-"+os.environ["GITHUB_RUN_ID"])');
 edit("immutable publication user agent",'"User-Agent": "p196-finite196-native43-evidence"','"User-Agent": "p196-finite196-native44-evidence"');
 const activation=fn("activation_guard");edit("activation protocol namespace",activation,activation.replace(/NATIVE43(?![0-9])/g,"NATIVE44"));
 edit("fresh proof manifest schema",'require(m["schema"] == "P196_FINITE196_NATIVE43_MANIFEST_V1" and','require(m["schema"] == "P196_FINITE196_NATIVE44_MANIFEST_V1" and');
 const preload='    prior_manifest43 = json.loads(get_blob(m["baseline"]["native43_original_manifest"]))\n';
 edit("preload literal original43 manifest",'    providers43 = json.loads(get_blob(m["baseline"]["actual214"]))',preload+'    providers43 = json.loads(get_blob(m["baseline"]["actual214"]))');
 const start=current.indexOf("    # Nine fresh source/type/API/peer tuples under actual214/current1163."),end=current.indexOf('    available = {p["module"] for p in providers}',start);
 if(start<0||end<0)throw Error("exact old selection boundary");
 const selection=current.slice(start,end);let frozen=selection;const freezes=[];
 for(const[before,after]of [['m["build_order"]','prior_manifest43["build_order"]'],['m["counts"]','prior_manifest43["counts"]'],['EXPECTED_COUNTS','prior_manifest43["counts"]'],['CURRENT_CONSUMED_COUNT','prior_manifest43["current_consumption"]["count"]'],['m["current_consumption"]','prior_manifest43["current_consumption"]'],['m["current_parent_qualification"]','prior_manifest43["current_parent_qualification"]'],['m["current_source_metadata_adjuncts"]','prior_manifest43["current_source_metadata_adjuncts"]']]){
 const count=frozen.split(before).length-1,expected=before==='m["current_parent_qualification"]'?2:1;if(count!==expected)throw Error("current-to-historical freeze "+before+" "+count);frozen=frozen.split(before).join(after);freezes.push({before,after,count});
 }
 edit("freeze exact historical selection and add actual221 authority",selection,frozen+input.authority_block.raw+input.physical_block.raw+input.selection_block.raw);
 const restore=fn("restore_qualified");edit("copied authority origin label",restore,restore.replace("COPIED_ACTUAL214_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL221_EXISTING_SCOPE_NO_REEXECUTION"));
 const main=fn("main");edit("fresh output namespace in main",main,main.replace(/native43(?![0-9])/g,"native44").replace(/NATIVE43(?![0-9])/g,"NATIVE44"));
 const preserve=fn("preserve_current_evidence");edit("fresh immutable evidence namespace",preserve,preserve.replace(/native43(?![0-9])/g,"native44").replace(/NATIVE43(?![0-9])/g,"NATIVE44"));
 let reverse=current;for(const r of [...regions].reverse()){if(reverse.slice(r.start_utf16,r.start_utf16+r.after.length)!==r.after)throw Error("reverse "+r.name);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}
 if(reverse!==original)throw Error("whole inverse");
 return {source:current,inverse:{schema:"P196_NATIVE44_COMPLETE_CONTROLLER_INVERSE_V1",before:input.prior_controller.pin,after:H.textPin(current),manifest:input.manifest.pin,regions,historical_selection_freezes:freezes,authority_block:input.authority_block.pin,physical_block:input.physical_block.pin,selection_block:input.selection_block.pin,whole_forward_reconstruction:true,whole_reverse_reconstruction:true,execution:{controller_invocations:0,source_compiler_invocations:0,type_compiler_invocations:0,observer_invocations:0,adopter_invocations:0}}};
}
