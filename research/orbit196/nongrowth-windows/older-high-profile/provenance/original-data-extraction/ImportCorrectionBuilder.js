function correctOlderHighHashlibImport(input,U){
 const need=(p,m)=>{if(!p)throw Error(m);},id=s=>U.rawIdentity(U.utf8Encode(s,33554432)),wrap=s=>({body:s,record:id(s)});
 const current=JSON.parse(JSON.stringify(input)),history={},pairs=[];
 const patch=(name,spans)=>{
   const before=current.files[name];let s=before.body;
   const steps=spans.map(([from,to],i)=>{
     const start=s.indexOf(from);need(start>=0&&s.indexOf(from,start+from.length)<0,"Unique correction "+name);
     const old=s;s=s.slice(0,start)+to+s.slice(start+from.length);
     return {stage:i+1,offset:start,removed:from,inserted:to,before_record:id(old),after_record:id(s)};});
   const after=wrap(s);current.files[name]=after;history[before.record.computed_git_blob]=before;history[after.record.computed_git_blob]=after;
   pairs.push({path:name,before_record:before.record,after_record:after.record,steps});
 };
 const oldController=current.files["older_high_data.py"].record.computed_git_blob;
 patch("older_high_data.py",[["import contextlib\n","import contextlib\nimport hashlib\n"]]);
 const newController=current.files["older_high_data.py"].record.computed_git_blob;
 const oldWorkflow=current.files["workflow.inactive.yml"].record.computed_git_blob;
 patch("workflow.inactive.yml",[[oldController,newController]]);
 const newWorkflow=current.files["workflow.inactive.yml"].record.computed_git_blob;
 patch("run-activation.json",[[oldController,newController],[oldWorkflow,newWorkflow]]);
 current.activation=JSON.parse(current.files["run-activation.json"].body);
 const oldInverse=JSON.parse(input.inverse.body),inverse=JSON.parse(input.inverse.body);
 Object.assign(inverse.body_pool,history);
 for(const p of inverse.pairs){if(!current.files[p.path])continue;const after=current.files[p.path];p.after_record=after.record;p.forward_source_record=after.record;
   if(p.mode==="MUTATION"){p.steps[0].after_length=after.body.length;p.steps[0].inserted=after.body;}}
 inverse.source_history={initial_complete_inverse_record:input.inverse.record,
   correction:"Add the missing hashlib import required by copied acquire(); update only derived controller/workflow/activation identities. No source/spec/native/custody policy change.",
   source_checker233_did_not_check_import_completeness:true,all_initial_bodies_retained:true};
 current.inverse=wrap(JSON.stringify(inverse,null,2)+"\n");
 const correction={schema:"p196-older-high-data-hashlib-source-correction-v1",status:"SOURCE_ONLY_ONE_IMPORT_AND_DEPENDENT_PINS",
   initial_complete_inverse:input.inverse,body_pool:history,pairs,pair_count:3,stage_count:4,position_count:4,
   source_correction_invocations:1,native_processes:0,provider_requests:0,actual_invocations:0};
 return {current,correction:wrap(JSON.stringify(correction,null,2)+"\n")};
}
