function(controlPin){
 const prior=load("Root197Remote65WorkflowText"),oldPin=load("Root197Remote65ControlPin"),oldCapture=load("Root197Remote65CaptureText"),capture=load("Root197Native66CaptureText");
 let selected=prior;const edits=[];
 function replace(before,after,expected){const count=selected.split(before).length-1;if(count!==expected)throw Error("Workflow edit multiplicity");selected=selected.split(before).join(after);edits.push({before,after,count});}
 for(const [a,b]of [["original65","original66"],["native65","native66"],["hosted65","hosted66"],["inputs65","inputs66"]])replace(a,b,selected.split(a).length-1);
 replace("name: Root197 Compact original66 measured repairs and exact continuations","name: Root197 Compact original66 four-frame obstruction and measured Middle repair",1);
 replace("    timeout-minutes: 12\n","    timeout-minutes: 8\n",1);
 replace("    timeout-minutes: 4\n    permissions:\n      contents: write\n","    timeout-minutes: 3\n    permissions:\n      contents: write\n",1);
 replace("Verify45 original cases","Verify44 original cases",1);
 replace(JSON.stringify(oldPin),JSON.stringify(controlPin),1);
 const shifted=oldCapture.replaceAll("original65","original66").replaceAll("native65","native66");replace(shifted,capture,1);
 const oldArchiveLine="            /"+load("Root197Remote65Control").archives.at(-1).path+"\n";
 replace(oldArchiveLine,oldArchiveLine+"            /"+load("Root197ArchivesAfter65").at(-1).path+"\n",1);
 let recovered=selected;for(const e of edits.slice().reverse()){if(recovered.split(e.after).length-1!==e.count)throw Error("Workflow inverse count");recovered=recovered.split(e.after).join(e.before);}
 if(recovered!==prior)throw Error("Workflow inverse mismatch");
 if(!selected.includes(capture)||selected.includes("root197-compact-math-original65")||selected.includes("root197-compact-math-native65"))throw Error("Workflow target mismatch");
 return{text:selected,edits,predecessor:load("Root197Remote65WorkflowPin"),native_ceiling_minutes:8,cleanup_ceiling_minutes:3,verification_step_minutes:20,nominal_total_seconds_plus_rounding:661,remaining_original_seconds:721,capture:load("Root197Native66CapturePin"),cases:44,providers:218,archives:46,exact_inverse:true};
}
