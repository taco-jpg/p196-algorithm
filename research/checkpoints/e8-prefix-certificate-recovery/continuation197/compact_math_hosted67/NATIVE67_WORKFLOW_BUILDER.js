function(controlPin){
 const prior=load("Root197Remote67Original43WorkflowText"),oldPin=load("Root197Remote67Original43ControlPin"),oldCapture=load("Root197Native67CaptureText"),capture=load("Root197Native67Revision02CaptureText");
 let selected=prior;const edits=[];
 function replace(before,after,expected){const count=selected.split(before).length-1;if(count!==expected)throw Error("Workflow amendment multiplicity");selected=selected.split(before).join(after);edits.push({before,after,count});}
 replace("name: Root197 Compact original67 measured Frame and RightJoin repairs","name: Root197 Compact original67 direct late-exit obstruction and measured repairs",1);
 replace("Verify43 original cases","Verify44 original cases",1);
 replace(JSON.stringify(oldPin),JSON.stringify(controlPin),1);
 replace(oldCapture,capture,1);
 let recovered=selected;for(const e of edits.slice().reverse()){if(recovered.split(e.after).length-1!==e.count)throw Error("Workflow amendment inverse count");recovered=recovered.split(e.after).join(e.before);}
 if(recovered!==prior||!selected.includes(capture))throw Error("Workflow amendment inverse mismatch");
 return{text:selected,edits,predecessor:load("Root197Remote67Original43WorkflowPin"),native_ceiling_minutes:5,cleanup_ceiling_minutes:2,verification_step_minutes:20,nominal_total_seconds_plus_rounding:421,remaining_original_seconds:429,capture:load("Root197Native67Revision02CapturePin"),cases:44,providers:219,archives:47,exact_inverse:true};
}
