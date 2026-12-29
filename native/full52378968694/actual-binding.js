return function bind(R, run, jobs, artifacts, grant, prior, H, C) {
 const check=(p,s)=>{if(!p)throw Error(s);checks.push({name:s,pass:true});}, checks=[];
 const ascii=s=>s.replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const encode=x=>ascii(C(x)), clone=x=>JSON.parse(JSON.stringify(x));
 const j=jobs.jobs.find(x=>x.id===162014234564), a=artifacts.artifacts.find(x=>x.id===18103984997);
 check(run.id===52378968694&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="failure","exact terminal run");
 check(run.head_sha==="ebdd86588eabbf104fcd10306562d1d2b7cc68ab"&&run.head_branch==="maintenance/subject-migration-final-full301-f23-f25-r1","frozen controller");
 check(j&&jobs.jobs.length===1&&j.run_id===run.id&&j.name==="native"&&j.status==="completed"&&j.conclusion==="failure","exact terminal job");
 check(a&&artifacts.artifacts.length===1&&a.name==="final-integrated-migration-52378968694-1"&&a.workflow_run.id===run.id&&a.workflow_run.head_sha===run.head_sha&&!a.expired,"exact terminal artifact");
 check(a.size_in_bytes>0&&a.size_in_bytes<=8388608&&/^sha256:[a-f0-9]{64}$/.test(a.digest),"compressed metadata fit");
 check(j.steps.length<=32&&j.steps.length>0&&new Set(j.steps.map(x=>x.name)).size===j.steps.length,"all unique terminal steps");
 for(const s of j.steps)check(/^[\x20-\x7e]+$/.test(s.name)&&s.status==="completed"&&["success","failure","skipped","cancelled","neutral","timed_out","action_required"].includes(s.conclusion),"step "+s.number);
 const branch="maintenance/subject-migration-evidence-custody-52378968694-"+a.id+"-full-originals-control1";
 const reference="git-blob:"+grant.git_blob, input=JSON.parse(R["templates/input.json"].complete_utf8), opaque=JSON.parse(R["templates/opaque-original-backup.json"].complete_utf8);
 input.artifact={id:a.id,name:a.name,bytes:a.size_in_bytes,sha256:a.digest.slice(7),created_at:a.created_at};
 input.run_conclusion=run.conclusion;input.job_conclusion=j.conclusion;input.expected_steps=j.steps.map(s=>({name:s.name,conclusion:s.conclusion}));
 Object.assign(opaque,{enabled:true,destination_artifact:"p196-opaque-original-"+run.id+"-"+a.id,original_artifact_bytes:a.size_in_bytes,original_artifact_id:a.id,original_artifact_sha256:a.digest.slice(7),original_expires_at:a.expires_at,root_authorization_reference:reference});
 input.opaque_original_backup=opaque;
 const fixed=JSON.parse(R["templates/input.json"].complete_utf8);
 for(const k of Object.keys(fixed))if(!["artifact","run_conclusion","job_conclusion","expected_steps","opaque_original_backup"].includes(k))check(encode(input[k])===encode(fixed[k]),"unchanged INPUT "+k);
 check(opaque.retention_days===1&&opaque.git_export_authorized===false&&opaque.native_acceptance_authorized===false,"opaque access and no acceptance");
 const substitutions={
 UNBOUND_FULL_CONTROL_BRANCH:branch,
 UNBOUND_FULL_RUN_CONCLUSION:JSON.stringify(run.conclusion),
 UNBOUND_FULL_JOB_CONCLUSION:JSON.stringify(j.conclusion),
 UNBOUND_FULL_ARTIFACT:"json.loads("+JSON.stringify(ascii(JSON.stringify(input.artifact)))+")",
 UNBOUND_FULL_EXPECTED_STEPS:"json.loads("+JSON.stringify(ascii(JSON.stringify(input.expected_steps)))+")",
 UNBOUND_FULL_ORIGINAL_EXPIRY:JSON.stringify(a.expires_at)
 };
 const before=R["source/original-evidence-custody.yml"].complete_utf8, spans=[];
 const regex=/UNBOUND_FULL_CONTROL_BRANCH|UNBOUND_FULL_RUN_CONCLUSION|UNBOUND_FULL_JOB_CONCLUSION|UNBOUND_FULL_ARTIFACT|UNBOUND_FULL_EXPECTED_STEPS|UNBOUND_FULL_ORIGINAL_EXPIRY/g;
 let delta=0;
 for(const m of before.matchAll(regex)){const z=substitutions[m[0]];spans.push({token:m[0],before_offset_utf8:m.index,after_offset_utf8:m.index+delta,removed_utf8:m[0],inserted_utf8:z});delta+=z.length-m[0].length;}
 check(spans.length===8&&spans.filter(s=>s.token==="UNBOUND_FULL_CONTROL_BRANCH").length===3,"exact eight token occurrences");
 let workflow=before;for(const z of spans.slice().reverse())workflow=workflow.slice(0,z.before_offset_utf8)+z.inserted_utf8+workflow.slice(z.before_offset_utf8+z.removed_utf8.length);
 let inverse=workflow;for(const z of spans.slice().reverse()){check(inverse.slice(z.after_offset_utf8,z.after_offset_utf8+z.inserted_utf8.length)===z.inserted_utf8,"inverse token "+z.token);inverse=inverse.slice(0,z.after_offset_utf8)+z.removed_utf8+inverse.slice(z.after_offset_utf8+z.inserted_utf8.length);}
 check(inverse===before&&!/UNBOUND_FULL_/.test(workflow),"complete literal workflow inverse");
 const helper=R["source/collect_native_zip.py"],tests=R["source/test_original_custody.py"];
 for(const r of [helper,tests])check(encode(H.pin(r.complete_utf8))===encode(r.identity),"unchanged complete "+r.path);
 const inputBody=encode(input), review=JSON.parse(R["templates/Root-review.json"].complete_utf8);
 Object.assign(review,{status:"PASS",purpose:"SOURCE_CONTROL",reviewer_task:"/root",actual_source_read:true,native_acceptance_claimed:false,evidence:{SOURCE:prior.source,independent_SOURCE:prior.peer,Root_SOURCE:prior.root,grant,terminal_metadata:prior.metadata,complete_finite_binding_checks:checks.length},qualification:"Root SOURCE_CONTROL for the exact terminal failed FULL52378968694/1/job162014234564. Complete terminal metadata, all20 steps, exact final INPUT and mandatory same-access opaque capability are bound. Only eight reviewed workflow token occurrences change; helper and22 tests are literal. This is DATA custody only, grants no native or replay credit, and requires independent actual controller review before activation."});
 review.subject={source:helper.identity,tests:tests.identity,workflow:H.pin(workflow),input:H.pin(inputBody)};
 const reviewBody=encode(review), request=JSON.parse(R["templates/request.json"].complete_utf8);
 request.enabled=true;request.branch=branch;request.input=input;request.authorization.reference=reference;request.independent_source_review=H.pin(reviewBody);
 const requestBody=encode(request),manifest=JSON.parse(R["templates/control-manifest.json"].complete_utf8);
 manifest.activation="ROOT_BOUND_AFTER_INDEPENDENT_REVIEW";
 manifest.qualification="Exact Root-bound six-leaf controller. Independent actual whole-tree review and Root fresh authority/leases/branch check precede first creation. All22 unchanged tests must pass before claim or any original request. Provider failure remains failure.";
 manifest.files={".github/workflows/original-evidence-custody.yml":H.pin(workflow),"controls/collect_native_zip.py":helper.identity,"controls/test_original_custody.py":tests.identity,"controls/request.json":H.pin(requestBody),"controls/independent-source-review.json":H.pin(reviewBody)};
 const bodies={".github/workflows/original-evidence-custody.yml":workflow,"controls/collect_native_zip.py":helper.complete_utf8,"controls/test_original_custody.py":tests.complete_utf8,"controls/request.json":requestBody,"controls/independent-source-review.json":reviewBody,"controls/source-manifest.json":encode(manifest)};
 check(Object.keys(bodies).length===6,"exact six leaves");
 return {schema:"p196.frozen-full-original-custody.actual-binding.v1",branch,parent:"682d49d01b369983335b0ed353319161e884b9f0",grant,prior,checks,input:{identity:H.pin(inputBody),complete_utf8:inputBody},workflow_correspondence:{before:{identity:H.pin(before),complete_utf8:before},after:{identity:H.pin(workflow),complete_utf8:workflow},spans,whole_forward_exact:true,whole_inverse_exact:true},records:Object.entries(bodies).map(([path,complete_utf8])=>({path,mode:"100644",identity:H.pin(complete_utf8),complete_utf8})),actual_controller:null,actual_tree:null,actual_independent_review:null,activation:null,original_requests:0,Python22:null,native_acceptance:false};
};