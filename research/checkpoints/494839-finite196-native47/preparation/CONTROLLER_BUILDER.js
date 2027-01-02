function deriveNative47Controller(input,H){
 const original=input.prior_controller.raw;let current=original;const regions=[];
 const edit=(name,before,after)=>{const at=current.indexOf(before);if(at<0||current.indexOf(before,at+1)>=0)throw Error("Nonunique exact region "+name);regions.push({name,start_utf16:at,before,after});current=current.slice(0,at)+after+current.slice(at+before.length);};
 const line=(name,before,after)=>edit(name,"\n"+before+"\n","\n"+after+"\n");
 const fn=name=>{const match=new RegExp("^def "+name+"\\(","m").exec(current);if(!match)throw Error(name);const a=match.index,b=current.indexOf("\ndef ",a+5);return current.slice(a,b<0?undefined:b);};
 const historical=JSON.parse(input.historical_preparation.raw);
 if(!H.equal(historical.retained_controller,input.prior_controller.pin)||!H.equal(historical.retained_manifest,input.prior_manifest.pin))throw Error("Exact historical46 preparation identities");
 line("proof workflow route",'WORKFLOW_PATH=".github/workflows/research-494839-finite196-native46-once.yml"','WORKFLOW_PATH=".github/workflows/research-494839-finite196-native47-once.yml"');
 line("proof checkpoint route",'CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native46"','CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native47"');
 line("execution workflow route",'EXECUTION_WORKFLOW_PATH=".github/workflows/research-494839-finite196-native46-once.yml"','EXECUTION_WORKFLOW_PATH=".github/workflows/research-494839-finite196-native47-once.yml"');
 line("execution checkpoint route",'EXECUTION_CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native46"','EXECUTION_CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native47"');
 line("exact fresh manifest pin",/^MANIFEST_PIN=.*$/m.exec(current)[0],"MANIFEST_PIN="+JSON.stringify(input.manifest.pin));
 line("exact actual229 and ten target counts",/^EXPECTED_COUNTS=.*$/m.exec(current)[0],"EXPECTED_COUNTS="+JSON.stringify(input.counts));
 line("current1183 exclusions","CURRENT_CONSUMED_COUNT=1177","CURRENT_CONSUMED_COUNT=1183");
 line("output directory",'OUT=Path(os.environ["RUNNER_TEMP"])/("p196-finite196-native46-"+os.environ["GITHUB_RUN_ID"])','OUT=Path(os.environ["RUNNER_TEMP"])/("p196-finite196-native47-"+os.environ["GITHUB_RUN_ID"])');
 line("input cache directory",'INPUTS=OUT.parent/("finite196-native46-inputs-"+os.environ["GITHUB_RUN_ID"])','INPUTS=OUT.parent/("finite196-native47-inputs-"+os.environ["GITHUB_RUN_ID"])');
 edit("immutable publication user agent",'"User-Agent": "p196-finite196-native46-evidence"','"User-Agent": "p196-finite196-native47-evidence"');
 const activation=fn("activation_guard");edit("activation protocol namespace",activation,activation.replace(/NATIVE46(?![0-9])/g,"NATIVE47"));
 edit("fresh proof manifest schema",'require(m["schema"] == "P196_FINITE196_NATIVE46_MANIFEST_V1" and','require(m["schema"] == "P196_FINITE196_NATIVE47_MANIFEST_V1" and');
 const span=original.slice(historical.before_span.offset,historical.before_span.end);
 if(!H.equal(H.textPin(span),historical.before_span.pin)||!H.equal(H.textPin(historical.prepared_utf8),historical.prepared_pin))throw Error("Historical46 complete span identities");
 let forward=span;
 for(const r of historical.inverse_regions){if(forward.slice(r.offset,r.offset+r.before.length)!==r.before)throw Error("historical forward "+r.offset);forward=forward.slice(0,r.offset)+r.after+forward.slice(r.offset+r.before.length);}
 if(forward!==historical.prepared_utf8)throw Error("Historical46 preparation reconstructs");
 edit("preload original46 and freeze historical selection then add actual229",span,historical.preload_utf8+historical.prepared_utf8+input.authority_block.raw+input.physical_block.raw+input.selection_block.raw);
 const restore=fn("restore_qualified");edit("copied authority origin label",restore,restore.replace("COPIED_ACTUAL225_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL229_EXISTING_SCOPE_NO_REEXECUTION"));
 const main=fn("main");edit("fresh output namespace in main",main,main.replace(/native46(?![0-9])/g,"native47").replace(/NATIVE46(?![0-9])/g,"NATIVE47"));
 const preserve=fn("preserve_current_evidence");edit("fresh immutable evidence namespace",preserve,preserve.replace(/native46(?![0-9])/g,"native47").replace(/NATIVE46(?![0-9])/g,"NATIVE47"));
 let reverse=current;for(const r of [...regions].reverse()){if(reverse.slice(r.start_utf16,r.start_utf16+r.after.length)!==r.after)throw Error("reverse "+r.name);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}
 if(reverse!==original)throw Error("whole inverse");
 return {source:current,inverse:{schema:"P196_NATIVE47_COMPLETE_CONTROLLER_INVERSE_V1",before:input.prior_controller.pin,after:H.textPin(current),manifest:input.manifest.pin,regions,historical_preparation:input.historical_preparation.pin,historical_selection_freezes:historical.inverse_regions,authority_block:input.authority_block.pin,physical_block:input.physical_block.pin,selection_block:input.selection_block.pin,whole_forward_reconstruction:true,whole_reverse_reconstruction:true,execution:{controller_invocations:0,source_compiler_invocations:0,type_compiler_invocations:0,observer_invocations:0,adopter_invocations:0}}};
}
