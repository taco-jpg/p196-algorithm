function checkNative45BoundObserver(I,H){
 const checks=[],findings=[],eq=(label,a,b)=>{const pass=H.equal(a,b);checks.push({label,pass});if(!pass)findings.push(label);};
 for(const k of Object.keys(I).sort())eq("whole input "+k,H.textPin(I[k].raw),I[k].pin);
 const old=JSON.parse(I.unbound_plan.raw),p=JSON.parse(I.plan.raw),pi=JSON.parse(I.plan_inverse.raw),si=JSON.parse(I.source_inverse.raw),input=JSON.parse(I.input.raw),D=input.documents;
 eq("six actual document roles",Object.keys(D).sort(),["activation","custody","inventory","jobs","result","run"]);
 for(const k of ["run","jobs","result","inventory","activation","custody"])eq("whole actual "+k,H.textPin(D[k].raw),D[k].pin);
 const run=JSON.parse(D.run.raw),jobs=JSON.parse(D.jobs.raw),result=JSON.parse(D.result.raw),inventory=JSON.parse(D.inventory.raw),activation=JSON.parse(D.activation.raw),custody=JSON.parse(D.custody.raw),saved=JSON.parse(I.saved_activation.raw);
 const peer=JSON.parse(I.root_peer.raw),release=JSON.parse(I.root_release.raw),pub=JSON.parse(I.publisher_result.raw),consumer=JSON.parse(I.consumer_result.raw),receipt=JSON.parse(I.consumer_receipt.raw),stage=JSON.parse(I.stage_readback.raw),physical=JSON.parse(I.physical_readback.raw),members=JSON.parse(I.member_readback.raw);
 eq("input schema",input.schema,"P196_FINITE196_NATIVE45_OBSERVER_INPUT_V1");eq("plan schema",p.schema,"P196_FINITE196_NATIVE45_OBSERVER_PLAN_V1");
 eq("bound status",p.status,"BOUND_ORIGINAL_CURRENT_EVIDENCE_PENDING_ROOT_OBSERVER_ENTRY");
 eq("retained unbound status",old.status,"UNBOUND_PREPARED_PENDING_ROOT_ACTUAL_ORIGINAL_EVIDENCE");
 eq("source inverse before",si.before,I.unbound_source.pin);eq("source inverse after",si.after,I.source.pin);eq("source region count",si.regions.length,1);
 let forward=I.unbound_source.raw,reverse=I.source.raw;
 for(const r of si.regions){eq("old source region",forward.slice(r.before_start_utf16,r.before_end_utf16),r.before);forward=forward.slice(0,r.before_start_utf16)+r.after+forward.slice(r.before_end_utf16);}
 for(const r of si.regions.slice().reverse()){eq("new source region",reverse.slice(r.after_start_utf16,r.after_end_utf16),r.after);reverse=reverse.slice(0,r.after_start_utf16)+r.before+reverse.slice(r.after_end_utf16);}
 eq("whole source forward",forward,I.source.raw);eq("whole source reverse",reverse,I.unbound_source.raw);
 eq("sole old plan literal",si.regions[0].before,"const EXPECTED_PLAN="+JSON.stringify(I.unbound_plan.pin)+";");
 eq("sole new plan literal",si.regions[0].after,"const EXPECTED_PLAN="+JSON.stringify(I.plan.pin)+";");
 eq("plan inverse old",pi.before,I.unbound_plan.pin);eq("plan inverse current",pi.after,I.plan.pin);
 const pf=JSON.parse(I.unbound_plan.raw),pb=JSON.parse(I.plan.raw);
 for(const r of pi.fields){eq("old presence "+r.field,Object.prototype.hasOwnProperty.call(pf,r.field),r.before_present);eq("old value "+r.field,r.before_present?pf[r.field]:null,r.before);if(r.after_present)pf[r.field]=r.after;else delete pf[r.field];}
 for(const r of pi.fields.slice().reverse()){eq("new presence "+r.field,Object.prototype.hasOwnProperty.call(pb,r.field),r.after_present);eq("new value "+r.field,r.after_present?pb[r.field]:null,r.after);if(r.before_present)pb[r.field]=r.before;else delete pb[r.field];}
 const serialize=(o,keys)=>JSON.stringify(Object.fromEntries(keys.map(k=>[k,o[k]])),null,2)+"\n";
 eq("whole plan forward",serialize(pf,pi.after_key_order),I.plan.raw);eq("whole plan reverse",serialize(pb,pi.before_key_order),I.unbound_plan.raw);
 const allowed=["status","frozen","original_activation","expected_run","root_stage_readback","current_publication_history","activation_consumer_preflight","current_original_evidence","current_origin_binding","unbound_fields","prepared_control_review","historical_native45_unbound_observer_preparation","qualification"];
 eq("thirteen changed fields",pi.fields.map(x=>x.field).sort(),allowed.slice().sort());
 for(const k of Object.keys(old).filter(k=>!allowed.includes(k)).sort())eq("literal frozen plan field "+k,p[k],old[k]);
 eq("ten targets",p.targets.length,10);for(let i=0;i<10;i++)eq("entire target "+i,p.targets[i],old.targets[i]);
 eq("33 complete types",p.counts.public_types,33);eq("33 audits",p.counts.ordered_audits,33);
 eq("whole custody",p.current_original_evidence.custody_record,custody);eq("custody exact pin",p.current_original_evidence.custody,D.custody.pin);
 eq("custody schema",custody.schema,"P196_ROOT_NATIVE45_ORIGINAL_CUSTODY_V1");eq("custody status",custody.status,"COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING");
 eq("retained tree-only custody",custody.retained_tree_only_custody,I.tree_custody.pin);
 const origin={run_id:53312807430,job_id:165103589710,head:"456705b8d3916e66a15c2b6530ccd45f46b9a86c",stage:"31489411ba4a866a9e0485c38d3f161bbf87f1f0",attempt:1,run_number:1};
 eq("custody actual origin",custody.origin,origin);eq("plan actual origin",p.current_origin_binding.origin,origin);eq("one actual job",jobs.jobs.length,1);
 const job=jobs.jobs[0];eq("run id",run.id,origin.run_id);eq("job id",job.id,origin.job_id);eq("head",run.head_sha,origin.head);eq("run completed",run.status,"completed");eq("job completed",job.status,"completed");eq("run workflow",run.path,p.workflow_path);eq("attempt",run.run_attempt,1);eq("number",run.run_number,1);
 eq("plan expected run",p.expected_run,{...old.expected_run,id:origin.run_id,head:origin.head,stage:origin.stage,job_id:origin.job_id});
 eq("exact source step",job.steps.filter(s=>s.name===p.expected_run.source_step).length,1);
 for(const k of ["run","jobs","result","inventory"])eq("authenticated "+k,custody[k],D[k].pin);
 eq("published activation",custody.activation_published,D.activation.pin);eq("saved activation",custody.activation_saved,I.saved_activation.pin);
 eq("logical activation equality",saved,activation);eq("custody logical activation",custody.activation_values_equal,true);eq("plan activation",p.original_activation,activation);
 eq("saved activation member",inventory.files.find(r=>r.path==="ACTIVATE.json").pin,I.saved_activation.pin);
 for(const k of ["controller","manifest","workflow"]){eq("frozen "+k,p.frozen[k],old.frozen[k]);eq("activation "+k,activation[k],p.frozen[k]);eq("peer "+k,peer.subject[k],p.frozen[k]);eq("release "+k,release[k],p.frozen[k]);}
 eq("peer exact status",peer.status,"CLOSED_COMPACT_FINITE196_NATIVE45_CONTROL");eq("peer findings",peer.findings,[]);
 eq("activation peer",activation.peer,I.root_peer.pin);eq("activation release",activation.release,I.root_release.pin);eq("release peer",release.peer,I.root_peer.pin);eq("release status",release.status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");
 eq("result controller",result.controller,p.frozen.controller);eq("result frozen manifest",result.manifest,p.frozen.manifest);eq("result execution schema",result.schema,"P196_FINITE196_NATIVE45_RESULT_V1");eq("frozen proof schema",p.frozen_manifest_identity.schema,"P196_FINITE196_NATIVE44_MANIFEST_V1");
 eq("publisher parent",pub.parent,origin.stage);eq("publisher head",pub.commit,origin.head);eq("publisher activation",pub.activation,D.activation.pin);eq("publisher single entry",p.current_publication_history.publisher_invocations,1);eq("single native activation",p.current_publication_history.native_activations,1);
 eq("publisher entry pin",p.current_publication_history.entry,I.publisher_entry.pin);eq("publisher result pin",p.current_publication_history.result,I.publisher_result.pin);
 eq("stage commit",stage.commit,origin.stage);eq("stage no mismatches",stage.mismatches,[]);eq("stage pin",p.root_stage_readback,I.stage_readback.pin);
 eq("consumer actual PASS",consumer.status,"PASS_EXACT_ACTIVATION_CONSUMER");eq("consumer no findings",consumer.findings,[]);eq("consumer receipt result",receipt.result,I.consumer_result.pin);
 eq("consumer bound result",p.activation_consumer_preflight.result,I.consumer_result.pin);eq("consumer bound receipt",p.activation_consumer_preflight.receipt,I.consumer_receipt.pin);eq("consumer peer",consumer.peer,I.root_peer.pin);eq("consumer release",consumer.release,I.root_release.pin);
 eq("member readback pin",custody.member_readback,I.member_readback.pin);eq("plan member pin",p.current_original_evidence.whole_member_readback,I.member_readback.pin);
 eq("physical readback",custody.physical_readback,I.physical_readback.pin);eq("physical commit",custody.physical_checkpoint.commit,physical.commit);eq("physical no mismatches",physical.mismatches,[]);
 eq("member count",custody.current_members,inventory.file_count);eq("member bytes",custody.current_bytes,inventory.total_bytes);eq("raw tree",custody.raw_tree,result.raw_tree);
 eq("whole member status",members.status,"PASS");eq("whole member count",members.member_count,82);eq("whole member bytes",members.total_bytes,2023663);eq("whole member unique",members.unique_whole_blobs,73);eq("whole binary count",members.binary_members,8);eq("member failures",members.failures,[]);eq("member findings",members.findings,[]);
 eq("complete member path set",members.members.map(r=>r.path).sort(),inventory.files.map(r=>r.path).sort());
 for(const row of members.members){eq("whole member pin "+row.path,row.pin,inventory.files.find(r=>r.path===row.path).pin);eq("whole member read "+row.path,row.whole_read,true);eq("whole member identity "+row.path,row.identity_match,true);eq("member encoding "+row.path,row.encoding,row.path.endsWith(".olean")?"strict_base64":"strict_utf8");}
 eq("one original log request",custody.original_log_requests,1);eq("zero prior compiler calls",custody.prior_provider_compiler_invocations,0);eq("custody findings",custody.findings,[]);eq("all binding fields filled",p.unbound_fields,[]);
 eq("author execution remains zero",p.execution,old.execution);eq("actual input binding",p.current_origin_binding.current_original_input,I.input.pin);
 return{schema:"P196_NATIVE45_BOUND_OBSERVER_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_PREPARATION_PENDING_ROOT_ENTRY",comparison_count:checks.length,checks,findings,source:I.source.pin,plan:I.plan.pin,input:I.input.pin,actual_observer_invocations:0,actual_native_invocations:0,original_endpoint_requests:0};
}
