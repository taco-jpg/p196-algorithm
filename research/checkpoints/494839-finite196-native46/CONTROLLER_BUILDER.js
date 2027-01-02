function deriveNative46Controller(input,H){
 const original=input.prior_controller.raw;let current=original;const regions=[];
 const edit=(name,before,after)=>{const at=current.indexOf(before);if(at<0||current.indexOf(before,at+1)>=0)throw Error("Nonunique exact region "+name);regions.push({name,start_utf16:at,before,after});current=current.slice(0,at)+after+current.slice(at+before.length);};
 const line=(name,before,after)=>edit(name,"\n"+before+"\n","\n"+after+"\n");
 const fn=name=>{const match=new RegExp("^def "+name+"\\(","m").exec(current);if(!match)throw Error(name);const a=match.index,b=current.indexOf("\ndef ",a+5);return current.slice(a,b<0?undefined:b);};
 line("proof workflow route",'WORKFLOW_PATH=".github/workflows/research-494839-finite196-native44-once.yml"','WORKFLOW_PATH=".github/workflows/research-494839-finite196-native46-once.yml"');
 line("proof checkpoint route",'CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native44"','CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native46"');
 line("execution workflow route",'EXECUTION_WORKFLOW_PATH=".github/workflows/research-494839-finite196-native45-once.yml"','EXECUTION_WORKFLOW_PATH=".github/workflows/research-494839-finite196-native46-once.yml"');
 line("execution checkpoint route",'EXECUTION_CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native45"','EXECUTION_CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native46"');
 line("exact fresh manifest pin",/^MANIFEST_PIN=.*$/m.exec(current)[0],"MANIFEST_PIN="+JSON.stringify(input.manifest.pin));
 line("exact actual225 and nine target counts",/^EXPECTED_COUNTS=.*$/m.exec(current)[0],"EXPECTED_COUNTS="+JSON.stringify(input.counts));
 line("current1177 exclusions","CURRENT_CONSUMED_COUNT=1171","CURRENT_CONSUMED_COUNT=1177");
 line("output directory",'OUT=Path(os.environ["RUNNER_TEMP"])/("p196-finite196-native45-"+os.environ["GITHUB_RUN_ID"])','OUT=Path(os.environ["RUNNER_TEMP"])/("p196-finite196-native46-"+os.environ["GITHUB_RUN_ID"])');
 line("input cache directory",'INPUTS=OUT.parent/("finite196-native45-inputs-"+os.environ["GITHUB_RUN_ID"])','INPUTS=OUT.parent/("finite196-native46-inputs-"+os.environ["GITHUB_RUN_ID"])');
 edit("immutable publication user agent",'"User-Agent": "p196-finite196-native45-evidence"','"User-Agent": "p196-finite196-native46-evidence"');
 const activation=fn("activation_guard");edit("activation protocol namespace",activation,activation.replace(/NATIVE45(?![0-9])/g,"NATIVE46"));
 edit("fresh proof manifest schema",'require(m["schema"] == "P196_FINITE196_NATIVE44_MANIFEST_V1" and','require(m["schema"] == "P196_FINITE196_NATIVE46_MANIFEST_V1" and');
 const preload='    prior_manifest44 = json.loads(get_blob(m["baseline"]["native44_original_manifest"]))\n';
 edit("preload literal original45 proof manifest44",'    providers44 = json.loads(get_blob(m["baseline"]["actual221"]))',preload+'    providers44 = json.loads(get_blob(m["baseline"]["actual221"]))');
 const start=current.indexOf("    # Physical actual221 authority and completed original43 data adoption."),end=current.indexOf('    available = {p["module"] for p in providers}',start);
 if(start<0||end<0)throw Error("exact old physical and selection boundary");
 const selection=current.slice(start,end);let frozen=selection;const freezes=[];
 for(const[before,after,expected]of [
 ['m["source_packet_checkpoint"]','prior_manifest44["source_packet_checkpoint"]',1],
 ['m["build_order"]','prior_manifest44["build_order"]',1],
 ['m["counts"]','prior_manifest44["counts"]',1],
 ['EXPECTED_COUNTS','prior_manifest44["counts"]',1],
 ['CURRENT_CONSUMED_COUNT','prior_manifest44["current_consumption"]["count"]',1],
 ['m["current_consumption"]','prior_manifest44["current_consumption"]',3],
 ['m["current_parent_qualification"]','prior_manifest44["current_parent_qualification"]',2],
 ['m["current_source_metadata_adjuncts"]','prior_manifest44["current_source_metadata_adjuncts"]',1]]){
  const count=frozen.split(before).length-1;if(count!==expected)throw Error("current-to-historical freeze "+before+" "+count);
  frozen=frozen.split(before).join(after);freezes.push({before,after,count});
 }
 edit("freeze exact historical44 proof selection and add actual225 authority",selection,frozen+input.authority_block.raw+input.physical_block.raw+input.selection_block.raw);
 const restore=fn("restore_qualified");edit("copied authority origin label",restore,restore.replace("COPIED_ACTUAL221_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL225_EXISTING_SCOPE_NO_REEXECUTION"));
 const main=fn("main");edit("fresh output namespace in main",main,main.replace(/native45(?![0-9])/g,"native46").replace(/NATIVE45(?![0-9])/g,"NATIVE46"));
 const preserve=fn("preserve_current_evidence");edit("fresh immutable evidence namespace",preserve,preserve.replace(/native45(?![0-9])/g,"native46").replace(/NATIVE45(?![0-9])/g,"NATIVE46"));
 let reverse=current;for(const r of [...regions].reverse()){if(reverse.slice(r.start_utf16,r.start_utf16+r.after.length)!==r.after)throw Error("reverse "+r.name);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}
 if(reverse!==original)throw Error("whole inverse");
 return {source:current,inverse:{schema:"P196_NATIVE46_COMPLETE_CONTROLLER_INVERSE_V1",before:input.prior_controller.pin,after:H.textPin(current),manifest:input.manifest.pin,regions,historical_selection_freezes:freezes,authority_block:input.authority_block.pin,physical_block:input.physical_block.pin,selection_block:input.selection_block.pin,whole_forward_reconstruction:true,whole_reverse_reconstruction:true,execution:{controller_invocations:0,source_compiler_invocations:0,type_compiler_invocations:0,observer_invocations:0,adopter_invocations:0}}};
}
