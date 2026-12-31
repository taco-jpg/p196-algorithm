function(controlPin){
 const prior=load("Root197Remote64WorkflowText"),oldPin=load("Root197Remote64ControlPin"),oldCapture=load("Root197Native64CaptureText"),capture=load("Root197Native65CaptureText");
 let selected=prior;const edits=[];
 function replace(before,after,expected){const count=selected.split(before).length-1;if(count!==expected)throw Error("Workflow edit multiplicity");selected=selected.split(before).join(after);edits.push({before,after,count});}
 for(const [a,b]of [["original64","original65"],["native64","native65"],["hosted64","hosted65"],["inputs64","inputs65"]])replace(a,b,selected.split(a).length-1);
 replace("    timeout-minutes: 17\n","    timeout-minutes: 12\n",1);
 replace("Verify44 original cases","Verify45 original cases",1);
 replace(JSON.stringify(oldPin),JSON.stringify(controlPin),1);
 const shifted=oldCapture.replaceAll("original64","original65").replaceAll("native64","native65");replace(shifted,capture,1);
 const oldArchiveLine="            /"+load("Root197ArchivesAfter63").at(-1).path+"\n";
 replace(oldArchiveLine,oldArchiveLine+"            /"+load("Root197ArchivesAfter64").at(-1).path+"\n",1);
 let recovered=selected;for(const e of edits.slice().reverse()){if(recovered.split(e.after).length-1!==e.count)throw Error("Workflow inverse count");recovered=recovered.split(e.after).join(e.before);}
 if(recovered!==prior)throw Error("Workflow inverse mismatch");
 if(!selected.includes(capture)||selected.includes("root197-compact-math-original64")||selected.includes("root197-compact-math-native64"))throw Error("Workflow target mismatch");
 return{text:selected,edits,predecessor:load("Root197Remote64WorkflowPin"),native_ceiling_minutes:12,cleanup_ceiling_minutes:4,verification_step_minutes:20,nominal_total_seconds_plus_rounding:961,remaining_original_seconds:974,capture:load("Root197Native65CapturePin"),cases:45,providers:216,archives:45,exact_inverse:true};
}