function(controlPin){
 const prior=load("Root197Remote63WorkflowText"),oldPin=load("Root197Remote63ControlPin"),oldCapture=load("Root197Native63CaptureText"),capture=load("Root197Native64CaptureText");
 let selected=prior;const edits=[];
 function replace(before,after,expected){const count=selected.split(before).length-1;if(count!==expected)throw Error("Workflow edit multiplicity");selected=selected.split(before).join(after);edits.push({before,after,count});}
 for(const [a,b]of [["original63","original64"],["native63","native64"],["hosted63","hosted64"],["inputs63","inputs64"]])replace(a,b,selected.split(a).length-1);
 replace("    timeout-minutes: 19\n","    timeout-minutes: 17\n",1);
 replace("Verify39 original cases","Verify44 original cases",1);
 replace(JSON.stringify(oldPin),JSON.stringify(controlPin),1);
 const shifted=oldCapture.replaceAll("original63","original64").replaceAll("native63","native64");
 replace(shifted,capture,1);
 let recovered=selected;for(const e of edits.slice().reverse()){if(recovered.split(e.after).length-1!==e.count)throw Error("Workflow inverse count");recovered=recovered.split(e.after).join(e.before);}
 if(recovered!==prior)throw Error("Workflow inverse mismatch");
 if(!selected.includes(capture)||selected.includes("root197-compact-math-original63")||selected.includes("root197-compact-math-native63"))throw Error("Workflow target mismatch");
 return{text:selected,edits,predecessor:load("Root197Remote63WorkflowPin"),native_ceiling_minutes:17,cleanup_ceiling_minutes:4,verification_step_minutes:20,nominal_total_seconds_plus_rounding:1261,remaining_original_seconds:1288,capture:load("Root197Native64CapturePin"),cases:44,providers:214,archives:44,exact_inverse:true};
}
