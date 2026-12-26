function buildScalarR1(old, packetRaw, reviewRaw, sha256, gitSha1, programText) {
const copy=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
const pin=s=>({bytes:unescape(encodeURIComponent(s)).length,sha256:sha256(s),git_blob:gitSha1(s)});
const checks=[],changes=[],files=copy(old.files);
const req=(v,n)=>{if(!v)throw new Error(n);checks.push(n);};
const put=(path,content)=>{files[path]={content,...pin(content)};};
function replace(path,from,to){const s=files[path].content,count=s.split(from).length-1;req(count>0,"literal "+path+" / "+from.slice(0,60));changes.push({path,from,to,count});put(path,s.split(from).join(to));}
const directory="research/checkpoints/serotine91-q5-nine-rows-r1-verification-20261224";
const branch="research/serotine91-q5-nine-rows-r1-verify-20261224";
const workflowPath=".github/workflows/serotine91-q5-nine-rows-r1.yml";
const packet=JSON.parse(packetRaw),review=JSON.parse(reviewRaw);
const scalar="P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar",short="ElevenFiveFourFiveNextScalar";
const body=x=>typeof x==="string"?x:x.content;
const source=body(packet.files[short+".lean.txt"]),audit=body(packet.files["ImportedAudit.lean.txt"]);
req(pin(packetRaw).git_blob==="5f3b185f40a67e3cd5f21a06fb81bdc2d6a408a2","exact source packet");
req(pin(reviewRaw).git_blob==="fe9e02e6b7867920c170389461f2bbeadd214f55","exact independent review");
req(review.status==="PASS_SOURCE_DELTA_API_MATH_NATIVE_PENDING"&&review.check_count===52&&review.mathematical_finding_count===13,"exact review scope");
req(JSON.stringify(pin(source))===JSON.stringify(review.source),"reviewed source bytes");
req(JSON.stringify(pin(audit))===JSON.stringify(review.audit),"reviewed audit bytes");
req(audit===old.files["audits/"+short+".lean.txt"].content,"full audit unchanged");
req(review.full_imported_audit===audit,"literal full audit in review");
const prior=JSON.parse(old.files["targets/"+short+"/support_source_review.json"].content);
const oldInput=JSON.parse(old.files["input.json"].content);
req(review.reviewed_public_type===prior.reviewed_public_type,"public type unchanged");
req(prior.full_imported_type===oldInput.modules[0].type_examples[0],"prior full example retained");
req(source.includes("set_option maxHeartbeats 4000000")&&!packet.source_repair.resource_limits_changed,"original limits retained");
for(const n of ["build_two.py","AUTHOR_STATIC_CHECKS.json","CONTROLLER_DERIVATION.json","README.md"]){put("history/original_"+n,files[n].content);delete files[n];}
put("history/scalar_original_source_review.json",old.files["targets/"+short+"/support_source_review.json"].content);
put("sources/"+short+".lean.txt",source);
put("targets/"+short+"/SOURCE_PACKET.json",packetRaw);
put("targets/"+short+"/support_source_review.json",reviewRaw);
put("R1_REPAIR.json",json({schema:"p196-q5-nine-rows-r1-repair-binding-v1",status:"SOURCE_REVIEWED_NATIVE_PENDING",original_proposal:"69674b880ca42e06342b83895d77fde1b87e45dc",source_packet:pin(packetRaw),review:pin(reviewRaw),original_failure:packet.source_repair,old_full_imported_type:prior.full_imported_type,reviewed_public_type:review.reviewed_public_type,new_native_processes_planned:6,old_native_processes:0,original_accepted_prefix:[],original_physical_started:false}));
replace("prepare_rows.py",old.directory,directory);
replace("prepare_rows.py",old.branch,branch);
replace("prepare_rows.py","59d6b686d469f09711d5300fda1dfde35890be81","5f3b185f40a67e3cd5f21a06fb81bdc2d6a408a2");
replace("prepare_rows.py","1ec7e37d863c1a1015ce248a23644720831205b7","fe9e02e6b7867920c170389461f2bbeadd214f55");
const oldGuard="            require(review['status']=='PASS_SOURCE_API_FULL1_NO_NATIVE' and review['check_count']==[52,72][index] and review['full_imported_type']==row['type_examples'][0],'Exact review scope differs')";
const newGuard=[
"            if index == 0:",
"                require(review['status']=='PASS_SOURCE_DELTA_API_MATH_NATIVE_PENDING' and review['check_count']==52 and review['mathematical_finding_count']==13 and review['full_imported_audit']==audit.decode(),'Exact repaired scalar review scope differs')",
"                prior_raw=payload['history/scalar_original_source_review.json']; prior=json.loads(prior_raw)",
"                require(pin(prior_raw)['git_blob']=='1ec7e37d863c1a1015ce248a23644720831205b7','Original full1 review differs')",
"                require(prior['status']=='PASS_SOURCE_API_FULL1_NO_NATIVE' and prior['check_count']==52 and prior['full_imported_type']==row['type_examples'][0] and prior['reviewed_public_type']==review['reviewed_public_type'],'Unchanged public type and full imported example required')",
"            else:",
"                require(review['status']=='PASS_SOURCE_API_FULL1_NO_NATIVE' and review['check_count']==72 and review['full_imported_type']==row['type_examples'][0],'Exact unchanged physical review scope differs')"].join("\n");
replace("prepare_rows.py",oldGuard,newGuard);
replace(old.driver,old.branch,branch);
replace(old.driver,"59d6b686d469f09711d5300fda1dfde35890be81","5f3b185f40a67e3cd5f21a06fb81bdc2d6a408a2");
replace(old.driver,"1ec7e37d863c1a1015ce248a23644720831205b7","fe9e02e6b7867920c170389461f2bbeadd214f55");
replace("export_console_evidence.py","r91-q5-nine-rows-","r91-q5-nine-rows-r1-");
replace("export_console_evidence.py","P196_R91_Q5_NINE_ROWS_BYTES_V1","P196_R91_Q5_NINE_ROWS_R1_BYTES_V1");
replace("save_job_outcomes.py","p196-q5-nine-rows-original-job-outcomes-v1","p196-q5-nine-rows-r1-original-job-outcomes-v1");
replace("workflow.template.yml",old.directory,directory);
replace("workflow.template.yml",old.branch,branch);
replace("workflow.template.yml",old.workflow_path,workflowPath);
replace("workflow.template.yml","r91-q5-nine-rows-","r91-q5-nine-rows-r1-");
replace("workflow.template.yml","group: serotine91-q5-nine-rows","group: serotine91-q5-nine-rows-r1");
replace("workflow.template.yml","name: serotine91-q5-nine-rows-"+"$"+"{{","name: serotine91-q5-nine-rows-r1-"+"$"+"{{");
replace("workflow.template.yml","name: Serotine91 Q5 Nine Row Scalar and Physical","name: Serotine91 Q5 Nine Row Scalar R1 and Physical");

const input=copy(oldInput);input.expected_branch=branch;
const origin={...input.source_origins[scalar],kind:"EXACT_REPAIRED_SOURCE_PACKET_WITH_INDEPENDENT_DELTA_AND_FULL1_REVIEW",packet_blob:pin(packetRaw).git_blob,packet_bytes:pin(packetRaw).bytes,packet_sha256:pin(packetRaw).sha256,review_blob:pin(reviewRaw).git_blob,review_bytes:pin(reviewRaw).bytes,review_sha256:pin(reviewRaw).sha256,source_blob:pin(source).git_blob};
input.source_origins[scalar]=origin;input.modules[0].source_origin=copy(origin);
input.modules[0].source_bytes=pin(source).bytes;input.modules[0].source_sha256=pin(source).sha256;
req(JSON.stringify(input.modules[1])===JSON.stringify(oldInput.modules[1]),"physical row unchanged");
req(JSON.stringify(input.modules[0].type_examples)===JSON.stringify(oldInput.modules[0].type_examples),"scalar full example unchanged");
put("input.json",json(input));
const control=JSON.parse(old.files["PREPARED_CONTROL_REPRODUCED.json"].content);
control.modules=copy(input.modules);control.source_origins=copy(input.source_origins);
for(const rel of Object.keys(control.files)){
let src=null;
if(rel==="work/P196/Direct196Nongrowth/"+short+".lean")src="sources/"+short+".lean.txt";
else if(rel.startsWith("provenance/")&&files[rel.slice(11)])src=rel.slice(11);
else if(files[rel])src=rel;
if(src)control.files[rel]={bytes:files[src].bytes,sha256:files[src].sha256};
}
const controlRaw=json(control),controlPin=pin(controlRaw);
put("PREPARED_CONTROL_REPRODUCED.json",controlRaw);
put("PREPARATION_FILE_MAP.json",json({status:"DATA_ONLY_DETERMINISTIC_PIN_RECONSTRUCTION",files:control.files,original_foundation_bytes_reacquired:false,generated_preparer_executed:false,generated_driver_executed:false,provider_requests:0,native_processes:0}));
for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json","ENDPOINT_PRINT_BINDING.json","sources/ElevenFiveFourFiveNextPhysical.lean.txt","audits/ElevenFiveFourFiveNextPhysical.lean.txt","audits/ElevenFiveFourFiveNextScalar.lean.txt"]){req(files[name].content===old.files[name].content,"unchanged protected file: "+name);}
let inverted=files[old.driver].content;
for(const c of changes.filter(c=>c.path===old.driver).reverse())inverted=inverted.split(c.to).join(c.from);
req(inverted===old.files[old.driver].content,"entire driver inverse delta equals original");
req(JSON.stringify(control.dependencies)===JSON.stringify(JSON.parse(old.files["PREPARED_CONTROL_REPRODUCED.json"].content).dependencies),"accepted Foundation identity unchanged");
req(!JSON.stringify(control).includes("PENDING"),"complete frozen control");
put("CONTROLLER_DERIVATION.json",json({schema:"p196-q5-nine-rows-r1-controller-delta-v1",original_proposal:"69674b880ca42e06342b83895d77fde1b87e45dc",original_native_run:51898797312,changes,unchanged_native_helper:pin(files["successor_gate.py"].content),unchanged_scope:old.scope,repair_packet:pin(packetRaw),independent_source_review:pin(reviewRaw),native_executions:0,old_native_executions:0,python_execution:false,limitation:"JS exact-data reconstruction only. Assigned hosted preparer and driver preflight must execute before any Lean process."}));
put("build_scalar_r1.js",programText+"\n");
put("README.md","# Q5 nine-row scalar R1 verification\n\nThis fresh branch verifies the reviewed scalar proof repair, then the unchanged physical wrapper. The original scalar run51898797312 failed at the four-million-heartbeat bound; it accepted no module and never started the physical wrapper.\n\nThe public statements, literal imported audits, resource limits, exact Foundation reuse and complete native stage implementation remain unchanged. The new source packet is5f3b185f40a67e3cd5f21a06fb81bdc2d6a408a2; its independent source review isfe9e02e6b7867920c170389461f2bbeadd214f55. Current preparation accepts that exact delta-review format while retaining the prior literal full1 type review.\n\nRoot's data-only generator reconstructs every prepared file pin and control. Python preparation/preflight have not yet executed locally; the original hosted workflow must pass both before native stages. Six new stages are planned, with zero old native processes. No proof, speedup or P196 resolution is claimed here.\n");
put("AUTHOR_STATIC_CHECKS.json",json({schema:"p196-q5-nine-rows-r1-js-author-checks-v1",status:"PASS_EXECUTED_EXACT_DATA_AND_INVERSE_DELTA",check_count:checks.length,checks,native_executions:0,python_execution:false}));
delete files["payload_manifest.json"];
const manifest={schema:"p196-q5-nine-rows-payload-v1",files:Object.fromEntries(Object.keys(files).sort().map(k=>[k,{bytes:files[k].bytes,sha256:files[k].sha256}]))};
put("payload_manifest.json",json(manifest));
const manifestPin=pin(files["payload_manifest.json"].content);
const workflow=files["workflow.template.yml"].content.split("__PAYLOAD_MANIFEST_SHA256__").join(manifestPin.sha256).split("__PREPARED_CONTROL_SHA256__").join(controlPin.sha256);
req(!workflow.includes("__PAYLOAD_MANIFEST")&&!workflow.includes("__PREPARED_CONTROL"),"workflow placeholders resolved");
return {schema:"p196-q5-nine-rows-r1-inactive-proposal-v1",status:"AUTHOR_DATA_CHECKED_INDEPENDENT_CONTROL_REVIEW_PENDING",repository:old.repository,directory,branch,workflow_path:workflowPath,driver:old.driver,scope:copy(old.scope),files,payload_file_count:Object.keys(files).length,manifest:manifestPin,expected_prepared_control:controlPin,workflow:{content:workflow,...pin(workflow)},candidate:null,proposed_primary_parent:"4745e0a6c18319c934634f1482749f4b6c4d6b89",branch_created:false,workflow_installed:false,activated:false,source_authorities:copy(input.source_origins),author_checks:{count:checks.length,checks},source_repair:copy(packet.source_repair),native_executions:0,old_native_executions:0,provider_proof_archives_acquired:0,limitations:["No repaired native execution yet.","Data-only reconstruction; hosted Python preparation and preflight are mandatory.","No accepted original scalar prefix exists to reuse.","Old failure custody remains authoritative and unchanged."]};
}
