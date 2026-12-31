function(controlPin){
 const prior=load("Root197Remote62WorkflowText"),oldPin=load("Root197Remote62ControlPin"),oldCapture=load("Root197Native63CapturePredecessorText"),capture=load("Root197Native63CaptureText");
 let selected=prior;const edits=[];
 function replace(from,to,expected){const count=selected.split(from).length-1;if(count!==expected)throw Error("Workflow edit mismatch "+from.slice(0,70)+" "+count+" vs "+expected);selected=selected.split(from).join(to);edits.push({from,to,count});}
 for(const [from,to] of [["original62","original63"],["native62","native63"],["hosted62","hosted63"],["inputs62","inputs63"]])replace(from,to,selected.split(from).length-1);
 replace("    timeout-minutes: 23\n","    timeout-minutes: 19\n",1);
 replace("Verify33 original cases","Verify39 original cases",1);
 replace(JSON.stringify(oldPin),JSON.stringify(controlPin),1);
 const shiftedCapture=oldCapture.replaceAll("original62","original63").replaceAll("native62","native63");
 replace(shiftedCapture,capture,1);
 const oldArchive="            /research/checkpoints/e8-prefix-certificate-recovery/continuation197/checkpoint137/archives/Root197_Native61_Original_NewCases.zip\n";
 const newArchive="            /research/checkpoints/e8-prefix-certificate-recovery/continuation197/checkpoint139/archives/Root197_Native62_Original_NewCases.zip\n";
 replace(oldArchive,oldArchive+newArchive,1);
 let recovered=selected;
 for(const e of [...edits].reverse()){if(recovered.split(e.to).length-1!==e.count)throw Error("Workflow inverse count mismatch");recovered=recovered.split(e.to).join(e.from);}
 if(recovered!==prior)throw Error("Workflow inverse mismatch");
 if(selected.includes("root197-compact-math-original62")||selected.includes("root197-compact-math-native62")||!selected.includes(capture))throw Error("Stale workflow target");
 return {text:selected,edits,predecessor:load("Root197Remote62WorkflowPin"),native_ceiling_minutes:19,cleanup_ceiling_minutes:4,verification_step_minutes:20,capture:load("Root197Native63CapturePin"),cases:39,providers:214,archives:44,inverse_recovered_literal_predecessor:true};
}
