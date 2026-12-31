function(controlPin){
 const prior=load("Root197Remote66WorkflowText"),oldPin=load("Root197Remote66ControlPin"),oldCapture=load("Root197Native66CaptureText"),capture=load("Root197Native67CaptureText");
 let selected=prior;const edits=[];
 function replace(before,after,expected){const count=selected.split(before).length-1;if(count!==expected)throw Error("Workflow edit multiplicity");selected=selected.split(before).join(after);edits.push({before,after,count});}
 for(const [a,b]of [["original66","original67"],["native66","native67"],["hosted66","hosted67"],["inputs66","inputs67"]])replace(a,b,selected.split(a).length-1);
 replace("name: Root197 Compact original67 four-frame obstruction and measured Middle repair","name: Root197 Compact original67 measured Frame and RightJoin repairs",1);
 replace("    timeout-minutes: 8\n","    timeout-minutes: 5\n",1);
 replace("    timeout-minutes: 3\n    permissions:\n      contents: write\n","    timeout-minutes: 2\n    permissions:\n      contents: write\n",1);
 replace("Verify44 original cases","Verify43 original cases",1);
 replace(JSON.stringify(oldPin),JSON.stringify(controlPin),1);
 const shifted=oldCapture.replaceAll("original66","original67").replaceAll("native66","native67");replace(shifted,capture,1);
 const oldArchiveLine="            /"+load("Root197Remote66Control").archives.at(-1).path+"\n";
 replace(oldArchiveLine,oldArchiveLine+"            /"+load("Root197ArchivesAfter66").at(-1).path+"\n",1);
 let recovered=selected;for(const e of edits.slice().reverse()){if(recovered.split(e.after).length-1!==e.count)throw Error("Workflow inverse count");recovered=recovered.split(e.after).join(e.before);}
 if(recovered!==prior)throw Error("Workflow inverse mismatch");
 if(!selected.includes(capture)||selected.includes("root197-compact-math-original66")||selected.includes("root197-compact-math-native66"))throw Error("Workflow target mismatch");
 return{text:selected,edits,predecessor:load("Root197Remote66WorkflowPin"),native_ceiling_minutes:5,cleanup_ceiling_minutes:2,verification_step_minutes:20,nominal_total_seconds_plus_rounding:421,remaining_original_seconds:429,capture:load("Root197Native67CapturePin"),cases:43,providers:219,archives:47,exact_inverse:true};
}
