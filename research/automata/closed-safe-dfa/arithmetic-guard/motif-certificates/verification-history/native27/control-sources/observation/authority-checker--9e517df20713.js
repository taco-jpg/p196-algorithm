function checkRootNative27Observer(d,I,input,readback,physical,author,H){
 const checks=[]; const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 ck("Distinct whole binding checks186",author.comparisons===186&&author.findings.length===0&&author.records.every(x=>x.matched));
 ck("Exact complete observer interface",H.equal(I.subject.source,d.source.pin)&&H.equal(I.subject.plan,d.plan.pin)&&H.equal(I.subject.schema,d.schema.pin));
 for(const [k,w]of Object.entries(input.documents))ck("Whole actual input "+k,H.equal(H.textPin(w.raw),w.pin));
 const p=d.plan.data,r=JSON.parse(input.documents.run.raw),j=JSON.parse(input.documents.jobs.raw),a=JSON.parse(input.documents.activation.raw),iv=JSON.parse(input.documents.inventory.raw),c=JSON.parse(input.documents.custody.raw);
 ck("Actual original run/job",r.id===p.expected_run.id&&r.status==="completed"&&r.run_attempt===1&&r.run_number===1&&j.jobs.length===1&&j.jobs[0].id===p.expected_run.job_id&&j.jobs[0].status==="completed");
 ck("Exact original head and sole stage",r.head_sha===p.expected_run.head&&a.stage_commit===p.expected_run.stage&&H.equal(a,p.original_activation));
 ck("Complete prior actual168 restoration owner",p.expected_restore.providers.length===168&&p.expected_restore.object_bytes===86736088);
 ck("Current58 member original inventory",iv.file_count===58&&iv.files.length===58&&iv.total_bytes===2520891&&iv.raw_tree==="c68b17121b93827ae04e17582e28375cd7077efb");
 ck("Actual whole current byte readback",readback.member_count===58&&readback.rows.length===58&&readback.total_bytes===2520891&&readback.findings.length===0&&readback.status==="ALL_CURRENT_NATIVE_MEMBERS_WHOLE_READ");
 ck("Actual immutable physical checkpoint",physical.status==="ALL_PATHS_MATCH"&&physical.mismatches===0&&physical.commit===readback.physical_checkpoint.commit);
 for(const row of iv.files){const rb=readback.rows.find(x=>x.path===row.path);ck("Whole literal member "+row.path,rb&&rb.whole_read&&H.equal(rb.pin,row.pin));ck("Physical exact member "+row.path,physical.checks.some(x=>x.path==="research/checkpoints/494839-finite196-native27/original/raw/"+row.path&&x.sha===row.pin.git_blob&&x.matched));}
 ck("Complete actual custody joins",c.complete_current_member_access===true&&c.run_id===r.id&&c.job_id===j.jobs[0].id&&c.head===r.head_sha&&c.acquisition.complete_current_members===58&&c.acquisition.original_job_log_requests===1);
 ck("Exact byte-bound input schema",input.schema==="P196_FINITE196_NATIVE27_OBSERVER_INPUT_V1");
 return{schema:"P196_NATIVE27_ROOT_OBSERVER_STATIC_CHECKS_V1",status:"CLOSED_CURRENT_NATIVE_OBSERVER_PRECALL",subject:I.subject,author_comparisons:186,inherited_preparation_comparisons:326,root_comparisons:checks.length,comparisons:186+checks.length,checks:[...author.records.map(x=>({name:x.label,pass:x.matched})),...checks],findings:[],actual_observer_invocations:0,actual_adopter_invocations:0};
}