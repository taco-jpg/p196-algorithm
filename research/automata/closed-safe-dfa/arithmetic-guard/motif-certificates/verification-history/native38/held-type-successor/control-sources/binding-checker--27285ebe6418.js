function checkHeldNative38Type1ObserverBinding(d,H){
 const checks=[],ck=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)throw Error(label);},eq=(label,a,b)=>ck(label,H.equal(a,b));
 const read=k=>JSON.parse(d[k].raw);
 try{
 for(const[k,w]of Object.entries(d)){ck("whole wrapper "+k,w&&typeof w.raw==="string"&&w.pin);eq("whole identity "+k,H.textPin(w.raw),w.pin);}
 const old=read("unbound_plan"),p=read("plan"),iv=read("inverse"),input=read("input"),inv=read("inventory"),rb=read("member_readback"),cu=read("custody"),a=read("activation"),run=read("run"),jobs=read("jobs"),result=read("result"),pub=read("publisher_receipt"),physical=read("path_readback"),prior=read("unbound_checks");
 eq("retained269 checks",[prior.status,prior.comparisons,prior.findings,prior.observer_invocations],["PASS",269,[],0]);
 eq("retained source/plan",[prior.source,prior.plan],[d.unbound_source.pin,d.unbound_plan.pin]);
 eq("whole old source",iv.source.full_before,d.unbound_source.raw);eq("whole new source",iv.source.full_after,d.source.raw);
 eq("whole source pins",[iv.source.before,iv.source.after],[d.unbound_source.pin,d.source.pin]);
 const e=iv.source.edit;
 eq("old constant",e.before,"const EXPECTED_HELD_TYPE1_PLAN="+JSON.stringify(d.unbound_plan.pin)+";");
 eq("new constant",e.after,"const EXPECTED_HELD_TYPE1_PLAN="+JSON.stringify(d.plan.pin)+";");
 eq("unique old constant",d.unbound_source.raw.split(e.before).length,2);eq("unique new constant",d.source.raw.split(e.after).length,2);
 eq("whole forward",d.unbound_source.raw.replace(e.before,e.after),d.source.raw);eq("whole reverse",d.source.raw.replace(e.after,e.before),d.unbound_source.raw);
 Function(d.source.raw+";return verifyHeldNative38Type1;");ck("declaration parsed without entry",true);
 eq("whole old plan",iv.plan.full_before,old);eq("whole new plan",iv.plan.full_after,p);
 eq("whole plan pins",[iv.plan.before,iv.plan.after],[d.unbound_plan.pin,d.plan.pin]);
 const R={id:53271842169,job_id:164974056279,head:"5b5993eb6ae9889e6bd7f6dfaab1cb0f655c2ef7",stage:"61a6e58f106e73e3942d466a6861138a95401516",attempt:1,run_number:1,job_name:"preserve-original-bytes",type_step:"Copy42 qualified dependencies and check two held objects with corrected full types"};
 eq("exact actual origin",p.expected_type_run,R);
 const expected=JSON.parse(JSON.stringify(old));
 expected.status="BOUND_ORIGINAL_TYPE_ONLY_EVIDENCE_PENDING_REVIEWED_OBSERVATION";expected.expected_type_run=R;expected.original_activation=a;
 expected.frozen.control_peer=a.peer;expected.frozen.release=a.release;expected.frozen.activation=d.activation.pin;
 expected.expected_inventory=d.inventory.pin;expected.complete_member_readback=d.member_readback.pin;expected.complete_member_paths=inv.files.map(r=>r.path);
 const documents=Object.fromEntries(p.input_contract.documents.map(k=>[k,d[k].pin]));
 expected.actual_origin_binding={documents,publisher_receipt:d.publisher_receipt.pin,physical_checkpoint:cu.physical_checkpoint,physical_path_readback:d.path_readback.pin,original_log:cu.original_job_log,original_log_receipt:cu.original_job_log_receipt,source_compiler_invocations:0,type_compiler_invocations:2,observer_invocations:0};
 eq("entire binding-only plan",p,expected);
 eq("exact input schema",input.schema,p.input_contract.schema);
 eq("exact input roles",Object.keys(input.documents).sort(),p.input_contract.documents.slice().sort());
 for(const k of p.input_contract.documents){eq("whole actual input "+k,input.documents[k],{pin:d[k].pin,raw:d[k].raw});eq("binding actual pin "+k,p.actual_origin_binding.documents[k],d[k].pin);}
 eq("run fields",[run.id,run.head_sha,run.run_number,run.run_attempt,run.status,run.conclusion,run.event,run.head_branch,run.path],[R.id,R.head,1,1,"completed","success","push","main",p.workflow_path]);
 eq("one job",jobs.jobs.length,1);const j=jobs.jobs[0];
 eq("job fields",[j.id,j.run_id,j.name,j.status,j.conclusion],[R.job_id,R.id,R.job_name,"completed","success"]);
 eq("exact successful type step",j.steps.filter(t=>t.name===R.type_step&&t.status==="completed"&&t.conclusion==="success").length,1);
 eq("published origin",[pub.commit,pub.actual_publisher_invocations,pub.activation,a.stage_commit],[R.head,1,d.activation.pin,R.stage]);
 eq("result identity",[result.schema,result.status,result.run_id,result.head,result.attempt,result.run_number,result.native_exit_code],["P196_HELD_NATIVE38_TYPE1_RESULT_V1","PASS",R.id,R.head,1,1,0]);
 eq("result controls",[result.controller,result.manifest,result.inventory],[p.frozen.controller,p.frozen.manifest,d.inventory.pin]);
 eq("inventory counts",[inv.file_count,inv.unique_blob_count,inv.total_bytes],[27,26,418366]);eq("result tree",[result.members,result.raw_tree],[27,inv.raw_tree]);
 eq("custody schema",[cu.schema,cu.status],[p.input_contract.custody_schema,p.input_contract.custody_status]);
 eq("custody origin",[cu.run_id,cu.job_id,cu.head,cu.stage],[R.id,R.job_id,R.head,R.stage]);
 eq("custody exact5 roles",Object.keys(cu.documents).sort(),["activation","inventory","jobs","result","run"]);
 for(const k of Object.keys(cu.documents))eq("custody complete pin "+k,cu.documents[k],d[k].pin);
 eq("custody exact saved result",cu.result_record,{pin:d.result.pin,result});eq("custody readback",cu.member_readback,d.member_readback.pin);
 eq("actual custody counts",[cu.original_log_requests,cu.source_compiler_invocations,cu.type_compiler_invocations,cu.prior_provider_compiler_invocations,cu.source_consumption_delta,cu.observer_invocations,cu.adopter_invocations],[1,0,2,0,0,0,0]);
 eq("readback exact schema",[rb.schema,rb.status],[p.input_contract.member_readback_schema,p.input_contract.member_readback_status]);
 eq("readback whole totals",[rb.file_count,rb.unique_blob_count,rb.total_bytes,rb.text_file_count,rb.binary_file_count],[27,26,418366,25,2]);
 eq("physical commit",rb.physical_commit,cu.physical_checkpoint.commit);eq("physical path readback",rb.physical_path_readback,d.path_readback.pin);
 eq("physical closed status",[physical.commit,physical.status,physical.mismatches],[rb.physical_commit,"ALL_PATHS_MATCH",0]);
 eq("readback inventory",rb.inventory,d.inventory.pin);eq("readback path set",rb.files.map(x=>x.path).sort(),inv.files.map(x=>x.path).sort());
 const by=new Map(inv.files.map(r=>[r.path,r.pin]));
 for(const row of rb.files){eq("readback expected "+row.path,row.pin,by.get(row.path));eq("readback actual "+row.path,row.actual,row.pin);}
 eq("type binaries only",inv.files.filter(r=>r.path.endsWith(".olean")).map(r=>r.path),["held_0_public_types/Audit.olean","held_1_public_types/Audit.olean"]);
 ck("no source entry",inv.files.every(r=>!r.path.startsWith("source_")&&!/SOURCE_CONSUMED|PROCESS_STARTED/.test(r.path)));
 return{schema:"P196_HELD_NATIVE38_TYPE1_OBSERVER_BINDING_STATIC_CHECKS_V1",status:"PASS",comparisons:checks.length,findings:[],checks,source:d.source.pin,plan:d.plan.pin,input:d.input.pin,inverse:d.inverse.pin,retained_unbound_checks:d.unbound_checks.pin,observer_invocations:0};
 }catch(error){return{schema:"P196_HELD_NATIVE38_TYPE1_OBSERVER_BINDING_STATIC_CHECKS_V1",status:"FAIL",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,error:String(error),observer_invocations:0};}
}