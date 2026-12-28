(function DeriveFifthAppend02(input,texts,H,G,P){
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const get=k=>texts[input.pins[k].git_blob];
 const oldWrapper=get("wrapper"),oldOuter=get("outer"),oldWorkflow=get("workflow"),outer=JSON.parse(oldOuter);
 const selected=Object.fromEntries(["profile","adapter","append_plan","output_packer"].map(k=>[k,input.pins[k]]));
 const py=x=>x===null?"None":typeof x==="boolean"?(x?"True":"False"):typeof x==="string"?JSON.stringify(x):typeof x==="number"?JSON.stringify(x):Array.isArray(x)?"["+x.map(py).join(",")+"]":"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+":"+py(v)).join(",")+"}";
 function diff(a,b,path=[]){if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){return[...new Set([...Object.keys(a),...Object.keys(b)])].sort().flatMap(k=>diff(a[k],b[k],[...path,Array.isArray(a)?Number(k):k]));}return[{path,before:a,after:b}];}
 const oldStatic=clone(outer);delete oldStatic.runner;
 if(!eq(P.extract(oldWrapper,"PLAN_STATIC").value,oldStatic))throw Error("Executed wrapper/outer static contract mismatch");
 const profile=JSON.parse(get("profile")),embedded=P.extract(oldWrapper,"APPEND_PROFILE").value;
 const embeddedDelta=diff(embedded,profile);
 const expectedDelta=[
 {path:["fifth","expected_complete_record","provenance","native_source_binding","base_commit"],before:"8a4befbde3cb808e83ac470d0ae6cdf4e139331d",after:"d788998ed6ac44d7ec5c3549ab48990e47ec417d"},
 {path:["fifth","expected_complete_record","provenance","original_source_binding","options",0],before:"set_option autoImplicit False",after:"set_option autoImplicit false"},
 {path:["fifth","expected_complete_record","provenance","original_source_binding","options",1],before:"set_option Elab.async False",after:"set_option Elab.async false"}
 ];
 if(!eq(embeddedDelta,expectedDelta))throw Error("Unexpected embedded-profile repair");
 outer.branch=input.branch;outer.workflow_path=input.workflow_path;
 outer.helpers.result_content.sha256=selected.output_packer.sha256;
 outer.helpers.result_content.bytes=selected.output_packer.bytes;
 outer.helpers.append_controller.sha256=selected.adapter.sha256;
 outer.helpers.append_controller.bytes=selected.adapter.bytes;
 outer.append_intake.controller.sha256=selected.adapter.sha256;outer.append_intake.controller.bytes=selected.adapter.bytes;
 outer.append_intake.plan.sha256=selected.append_plan.sha256;outer.append_intake.plan.bytes=selected.append_plan.bytes;
 outer.append_intake.profile.sha256=selected.profile.sha256;outer.append_intake.profile.bytes=selected.profile.bytes;
 const currentStatic=clone(outer);delete currentStatic.runner;
 const replacements={BRANCH:input.branch,WORKFLOW:input.workflow_path,OUTPUT_TRANSPORT:selected.output_packer.sha256,HELPERS:outer.helpers,APPEND_CONTROL:outer.append_intake,APPEND_PROFILE:profile,PLAN_STATIC:currentStatic};
 let wrapper=oldWrapper;const spans=[];
 for(const[name,value]of Object.entries(replacements)){const e=P.extract(oldWrapper,name),after=py(value);if(e.raw===after)throw Error("Unexpected empty wrapper replacement "+name);spans.push({name,before_start_utf16:e.start_utf16,before_end_utf16:e.end_utf16,before:e.raw,after,before_value:e.value,after_value:value,json_leaf_changes:diff(e.value,value)});}
 for(const s of [...spans].sort((a,b)=>b.before_start_utf16-a.before_start_utf16))wrapper=wrapper.slice(0,s.before_start_utf16)+s.after+wrapper.slice(s.before_end_utf16);
 let shift=0;for(const s of [...spans].sort((a,b)=>a.before_start_utf16-b.before_start_utf16)){s.after_start_utf16=s.before_start_utf16+shift;s.after_end_utf16=s.after_start_utf16+s.after.length;shift+=s.after.length-s.before.length;if(wrapper.slice(s.after_start_utf16,s.after_end_utf16)!==s.after)throw Error("Wrapper inverse coordinate");}
 const wrapperPin=G.textPin(wrapper);outer.runner.sha256=wrapperPin.sha256;outer.runner.bytes=wrapperPin.bytes;
 const outerText=JSON.stringify(outer,null,2)+"\n",outerPin=G.textPin(outerText);
 const wfSpecs=[
 ["subject_label","name: E8 accepted Fifth03 append to actual Sixth625 with original Carry624 proof context","name: E8 accepted Fifth03 append02 to actual Sixth625 with original Carry624 proof context",1],
 ["branch","research/e8-fifth-after-sixth625-intake01",input.branch,3],
 ["workflow_path",".github/workflows/research-e8-fifth-after-sixth625-intake01.yml",input.workflow_path,3],
 ["plan_digest",input.pins.outer.sha256,outerPin.sha256,1],
 ["concurrency","e8-fifth-after-sixth625-intake01-exclusive","e8-fifth-after-sixth625-intake02-exclusive",1],
 ["artifact_names","name: e8-fifth-after-sixth625-intake01","name: e8-fifth-after-sixth625-intake02",3]
 ];
 const wfSpans=[];for(const[name,before,after,count]of wfSpecs){let pos=0,found=0;while((pos=oldWorkflow.indexOf(before,pos))!==-1){wfSpans.push({name,before_start_utf16:pos,before_end_utf16:pos+before.length,before,after});found++;pos+=before.length;}if(found!==count)throw Error("Workflow group count "+name+" "+found+" != "+count);}
 const sorted=wfSpans.sort((a,b)=>a.before_start_utf16-b.before_start_utf16);for(let i=1;i<sorted.length;i++)if(sorted[i-1].before_end_utf16>sorted[i].before_start_utf16)throw Error("Overlapping workflow regions");
 let workflow=oldWorkflow;for(const s of [...sorted].reverse())workflow=workflow.slice(0,s.before_start_utf16)+s.after+workflow.slice(s.before_end_utf16);
 shift=0;for(const s of sorted){s.after_start_utf16=s.before_start_utf16+shift;s.after_end_utf16=s.after_start_utf16+s.after.length;shift+=s.after.length-s.before.length;}
 const inverse={schema:"p196.e8-fifth-after-sixth625-intake02.exact-controls-inverse.v1",baseline_execution:input.baseline_execution,wrapper:{before:input.pins.wrapper,after:wrapperPin,spans},outer:{before:input.pins.outer,after:outerPin,before_text:oldOuter,after_text:outerText,json_leaf_changes:diff(JSON.parse(oldOuter),outer)},workflow:{before:input.pins.workflow,after:G.textPin(workflow),groups:wfSpecs.map(([name,before,after,count])=>({name,before,after,count})),spans:sorted},embedded_profile_delta:embeddedDelta,retained_runtime_namespaces:{control_prefix:"research/ci/e8_fifth_after_sixth625_intake01_v1",source_checkout:"e8-fifth-after-sixth625-intake01-source",work_root:"e8-fifth-after-sixth625-intake01",reason:"Retain every executed runtime function, fixed plan reference, reassembler DIRECTORY_REL, 和 original helper path. The new workflow/ref/artifact namespace is intake02; parent ROOT166 lacks the selected runtime namespace, so installation is additive."},accepted_source_object_changes:0,actual626:null};
 return{wrapper,outer:outerText,workflow,inverse};
})
