function verifyE17R3(H,inputs,built) {
 const checks=[],cache=new Map(),P=s=>{if(!cache.has(s))cache.set(s,H.pinText(s));return cache.get(s);},J=x=>JSON.stringify(x);
 const check=(name,ok)=>{checks.push({name,pass:ok===true});if(ok!==true)throw Error(name);};
 const eq=(name,a,b)=>check(name,J(a)===J(b));
 const base=JSON.parse(inputs.baseline_raw),packet=JSON.parse(inputs.source_packet_raw),review=JSON.parse(inputs.delta_review_raw),rootReview=JSON.parse(inputs.baseline_controller_review_raw);
 const files=built.files,facts=built.facts,module=facts.module,short=facts.short,prefix="targets/"+short+"/",input=JSON.parse(files["input.json"]),row=input.modules[0];
 const source=files["sources/"+short+".lean.txt"],audit=files[row.audit_path],repair=JSON.parse(files["CURRENT_SOURCE_REPAIR.json"]);
 const prior=packet.files["context/R2_SOURCE.lean.txt"].content,priorReviewRaw=packet.files["context/R2_SOURCE_REVIEW.json"].content,priorReview=JSON.parse(priorReviewRaw);
 const fullRaw=packet.files["context/ORIGINAL_FULL_SOURCE_REVIEW.json"].content,full=JSON.parse(fullRaw);
 const originalPacketRaw=packet.files["context/ORIGINAL_SOURCE_PACKET.json"].content,originalPacket=JSON.parse(originalPacketRaw);
 const scope={new_module_count:1,new_endpoint_count:1,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2};
 check("Exact baseline R2 proposal",P(inputs.baseline_raw).git_blob==="ae0bd67ac071d1cde62eca69cda83d7f47342d9c");
 check("Exact Root independent R2 review",P(inputs.baseline_controller_review_raw).git_blob==="8595118eb8c2bf93394ddcbdcf588657f46b0f29");
 eq("Root baseline review packet",rootReview.packet,P(inputs.baseline_raw));
 check("Root baseline1037+15 complete PASS",rootReview.status==="PASS_INDEPENDENT_COMPLETE_RETRY_CONTROLLER_REVIEW"&&rootReview.check_count===1037&&rootReview.checks.length===1037&&rootReview.checks.every(x=>x.pass===true)&&rootReview.findings_count===15&&rootReview.findings.length===15);
 check("Baseline217 payload and exact tree",Object.keys(base.files).length===217&&base.computed_payload_tree==="c629c2b3ad08b7222146a0836a35b901732cdea2"&&rootReview.payload_tree===base.computed_payload_tree);
 check("Exact current R3 source packet",P(inputs.source_packet_raw).git_blob==="bd720d5b91150485dfde5bc30f71874f9edfec89");
 check("Exact current126+12 independent review",P(inputs.delta_review_raw).git_blob==="0ed21f10ee498773f707e94c1e450f9029ed3e26");
 check("Current independent verdict and identities",review.status==="PASS_INDEPENDENT_SOURCE_DELTA_API_MATH_REVIEW_NATIVE_PENDING"&&review.reviewer==="/root/support_witness_lean"&&review.source_author==="/root");
 check("Complete current126 passing checks",review.check_count===126&&review.checks.length===126&&review.all_checks_pass===true&&review.checks.every(x=>x.pass===true));
 check("Complete current12 findings",review.finding_count===12&&review.findings.length===12);
 for(const key of["host_probes","native","old_native","provider_original_reads","ref_mutations","new_assignment_search"])check("Current review source-only scope: "+key,review.execution[key]===0);
 eq("Current reviewed packet",review.packet,P(inputs.source_packet_raw));
 eq("Current reviewed source",review.source,P(source));eq("Current full1 audit",review.audit,P(audit));
 check("Exact current16201 source pin",P(source).bytes===16201&&P(source).sha256==="67ca36e5a9293f0ef8c6b9b9dbd905bb3f7b0df01425234ea2d8e406287227bc");
 check("Exact unchanged3630 audit",P(audit).bytes===3630&&P(audit).sha256==="065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4"&&audit===base.files[row.audit_path].content);
 for(const[path,record]of Object.entries(packet.files))eq("All current source-packet member pins: "+path,P(record.content),{bytes:record.bytes,sha256:record.sha256,git_blob:record.git_blob});
 check("Exact original source authority",P(originalPacketRaw).git_blob==="7ac333aebbff616dfea0911360ac7abb58027f00"&&P(fullRaw).git_blob==="32102c161a6b7ba73e30409a1ff00097ecf84257");
 check("Original210+17 full review remains genuine",full.check_count===210&&full.checks.length===210&&full.checks.every(x=>x.pass===true)&&full.mathematical_finding_count===17&&full.findings.length===17&&full.source_correction_requested===false);
 check("Exact prior74+8 review retained",P(priorReviewRaw).git_blob==="707b59d016c8945aeaca66fa96cb15b68009a7e2"&&priorReview.check_count===74&&priorReview.checks.length===74&&priorReview.checks.every(x=>x.pass===true)&&priorReview.finding_count===8&&priorReview.findings.length===8);
 for(const key of["bytes","sha256","git_blob"]){eq("Current original full-review binding: "+key,review.original_full_source_review[key],P(fullRaw)[key]);eq("Current prior-delta review binding: "+key,review.prior_r2_delta_review[key],P(priorReviewRaw)[key]);}
 eq("Prior R2 source matches actual baseline",prior,base.files["sources/"+short+".lean.txt"].content);
 eq("Prior R2 review matches actual baseline",priorReviewRaw,base.files[prefix+"support_source_review.json"].content);
 eq("Original full review current byte identity",files[prefix+"original_full_source_review.json"],fullRaw);
 eq("All three unchanged full audits",audit,originalPacket.files["ImportedAudit.lean.txt"].content);
 check("Single private source replacement and exact inverse",prior.split(repair.before).length===2&&prior.replace(repair.before,repair.after)===source&&source.split(repair.after).length===2&&source.replace(repair.after,repair.before)===prior);
 check("Exact private scalar declaration and unchanged header",repair.declaration==="scalar_mirrored_seven_rows"&&repair.count===1&&repair.before.split(" := by",1)[0]===repair.after.split(" := by",1)[0]);
 check("Exact2286 byte private-proof difference",P(source).bytes-P(prior).bytes===2286&&review.delta.whole_source_byte_delta===2286);
 eq("Reviewed before scalar",review.delta.before_pin,P(repair.before));eq("Reviewed after scalar",review.delta.after_pin,P(repair.after));
 check("Public proof/type/audit and caps unchanged",repair.public_statement_changed===false&&repair.public_proof_changed===false&&repair.full_audit_changed===false&&repair.limits_unchanged===true&&review.delta.exact_forward_inverse===true&&review.delta.scalar_header_unchanged===true&&review.delta.public_type_proof_audit_unchanged===true);
 check("Current public type exactly original full-review type",review.full_endpoint_type===full.full_endpoint_type);
 check("Current complete expanded example/audit exactly original",review.full_expanded_example===full.full_expanded_example&&review.full_audit===full.full_audit&&review.full_audit===audit);
 eq("Exact module/endpoints",review.endpoints,row.endpoints);check("Single correct module",review.module===module&&input.modules.length===1&&row.module===module);
 eq("Exact authorized full1 scope",input.scope,scope);eq("Baseline scope retained",base.scope,scope);
 const oldInput=JSON.parse(base.files["input.json"].content),oldRow=oldInput.modules[0];
 for(const key of Object.keys(oldRow).filter(x=>!["source_bytes","source_sha256","source_origin"].includes(x)))eq("Unchanged complete input row: "+key,row[key],oldRow[key]);
 for(const key of Object.keys(oldInput).filter(x=>!["modules","source_origins"].includes(x)))eq("Unchanged input section: "+key,input[key],oldInput[key]);
 check("Only original Foundation semantic import",row.imports.length===1&&row.imports[0]==="P196.Foundations.LychrelDigitSums"&&Object.keys(input.dependencies).length===1&&Object.hasOwn(input.dependencies,row.imports[0]));
 eq("Current origin in row and map",row.source_origin,input.source_origins[module]);
 check("Exact source packet origin",row.source_origin.packet_blob===P(inputs.source_packet_raw).git_blob&&row.source_origin.packet_bytes===P(inputs.source_packet_raw).bytes&&row.source_origin.packet_sha256===P(inputs.source_packet_raw).sha256);
 check("Exact current independent review origin",row.source_origin.review_blob===P(inputs.delta_review_raw).git_blob&&row.source_origin.review_bytes===P(inputs.delta_review_raw).bytes&&row.source_origin.review_sha256===P(inputs.delta_review_raw).sha256);
 check("Current/past source authority identities",row.source_origin.source_blob===P(source).git_blob&&row.source_origin.audit_blob===P(audit).git_blob&&row.source_origin.prior_r2_source_blob===P(prior).git_blob&&row.source_origin.prior_r2_delta_review_blob===P(priorReviewRaw).git_blob&&row.source_origin.original_full_review_blob===P(fullRaw).git_blob&&row.original_source_commit===null&&row.source_origin.source_owner_commit===null);
 const metadata=JSON.parse(files[prefix+"ENDPOINTS.json"]),oldMetadata=JSON.parse(base.files[prefix+"ENDPOINTS.json"].content);
 for(const key of Object.keys(oldMetadata).filter(x=>!["source","metadata_origin"].includes(x)))eq("Unchanged full endpoint metadata: "+key,metadata[key],oldMetadata[key]);
 eq("Current metadata source pin",metadata.source,P(source));
 const expectedAudit=row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("");
 check("Literal full audit render",audit===expectedAudit&&row.type_examples.length===1&&row.endpoints.length===1&&row.audit_layout==="batched");
 eq("Source review expanded example in input",row.type_examples,[review.full_expanded_example]);
 eq("Source review full example in metadata",metadata.type_examples,row.type_examples);
 check("Exactly six reversible Python recipes",built.recipes.length===6&&built.recipes.every(r=>r.path.endsWith(".py")));
 for(const path of [...new Set(built.recipes.map(r=>r.path))]){
  let current=base.files[path].content;const steps=built.recipes.filter(r=>r.path===path);
  for(const r of steps){eq("Recipe input identity: "+path+" "+r.label,P(current),r.input);check("Unique forward occurrence: "+path+" "+r.label,current.split(r.before).length===2);current=current.replace(r.before,r.after);eq("Recipe output identity: "+path+" "+r.label,P(current),r.output);}
  check("Whole current file reconstructs: "+path,current===files[path]);
  for(const r of [...steps].reverse()){check("Unique inverse occurrence: "+path+" "+r.label,current.split(r.after).length===2);current=current.replace(r.after,r.before);}
  check("Whole prior file reconstructs: "+path,current===base.files[path].content);
 }
 function funcs(text){const x=[...text.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(x.map((m,i)=>[m[1],text.slice(m.index,x[i+1]?.index??text.length)]));}
 const driver=files[facts.driver],oldDriver=base.files[facts.driver].content,prep=files[facts.preparer],oldPrep=base.files[facts.preparer].content;
 const df=funcs(driver),odf=funcs(oldDriver),pf=funcs(prep),opf=funcs(oldPrep),preserved=[];
 for(const name of Object.keys(odf)){check("Byte-identical driver function: "+name,df[name]===odf[name]);preserved.push(facts.driver+":"+name);}
 for(const name of Object.keys(opf).filter(x=>x!=="main")){check("Byte-identical preparer helper: "+name,pf[name]===opf[name]);preserved.push(facts.preparer+":"+name);}
 const authorityStart="            original_packet_raw=",authorityEnd="            require(review['status']=='PASS_INDEPENDENT_EXACT_SOURCE_DELTA_API_REVIEW_NATIVE_PENDING'";
 const oldStart=oldPrep.indexOf(authorityStart),oldEnd=oldPrep.indexOf(authorityEnd,oldStart);
 check("Entire original210 full-review guard preserved",oldStart>=0&&oldEnd>oldStart&&prep.includes(oldPrep.slice(oldStart,oldEnd)));
 check("Current126+12 exact review validation installed",prep.includes("review['check_count']==126")&&prep.includes("len(review['checks'])==126")&&prep.includes("review['finding_count']==12")&&prep.includes("len(review['findings'])==12")&&prep.includes("PASS_INDEPENDENT_SOURCE_DELTA_API_MATH_REVIEW_NATIVE_PENDING"));
 check("Whole-source inverse and prior review validation installed",prep.includes("source.decode().replace(after,before,1)==prior_source.decode()")&&prep.includes("review['prior_r2_delta_review']")&&prep.includes("prior_review['check_count']==74"));
 check("Literal current guard span installed unchanged",prep.includes(inputs.current_review_guards));
 check("No obsolete41-byte source-only criterion in current guards",!inputs.current_review_guards.includes("added_bytes']==41")&&!inputs.current_review_guards.includes("Exact sole unfolding insertion"));
 for(const path of["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json","export_console_evidence.py","workflow.template.yml","save_job_outcomes.py","reproduce_preparation.js"])
  check("Whole unchanged protected control: "+path,files[path]===base.files[path].content);
 const engine=files["successor_gate.py"],ef=funcs(engine),runStage=ef.run_stage.trimEnd()+"\n";
 const begin='            records.append(h.run_stage("compile"',end='            axioms = h.parse_axioms';
 const native=driver.slice(driver.indexOf(begin),driver.indexOf(end,driver.indexOf(begin)));
 check("Exact686 native span",P(native).bytes===686&&P(native).sha256==="dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5");
 check("Exact29007 engine and2118 helper",P(engine).bytes===29007&&P(engine).sha256==="a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6"&&P(runStage).bytes===2118&&P(runStage).sha256==="a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2");
 check("Strict source heartbeat/warning/thread/native caps retained",source.includes("set_option maxHeartbeats 4000000")&&native.includes('"-DwarningAsError=true", "-j1"')&&driver.includes('LEAN_NUM_THREADS="1"')&&engine===base.files["successor_gate.py"].content);
 const fm=JSON.parse(inputs.failure_files["MANIFEST.json"].content),failure=JSON.parse(inputs.failure_files["FAILURE.json"].content);
 check("Complete32 actual R2 failure files",Object.keys(inputs.failure_files).length===32&&Object.keys(fm.files).length===31&&fm.exact_original_members===24&&Object.keys(fm.explicit_absent_members).length===7);
 for(const[path,pin]of Object.entries(fm.files))eq("Every original R2 custody pin: "+path,P(inputs.failure_files[path].content),pin);
 for(const[path,entry]of Object.entries(inputs.failure_files))check("Exact original R2 raw preserved: "+path,files[built.failure_prefix+path]===entry.content);
 check("Actual original candidate/run/job/attempt",fm.candidate==="cc49db774255cb4c03688f5c28c845a69a65e079"&&fm.run===51944433947&&fm.job===160602121003&&fm.attempt===1);
 check("Original provider intake remains closed LOG1/archive0",fm.original_intake.log===1&&fm.original_intake.archive===0&&fm.original_intake.status==="CLOSED");
 check("No original acceptance or object inferred",fm.accepted_modules_added===0&&Object.values(fm.explicit_absent_members).every(x=>x.status==="ABSENT")&&!Object.keys(fm.files).some(p=>p.endsWith(".olean")));
 check("Actual original Root55 and decoder258 retained",failure.checks_passed===55&&failure.checks.length===55&&failure.checks.every(x=>x.passed===true)&&failure.decoder_checks===258&&fm.decoder_checks===258);
 const stem="original/r91-mirrored-seventeen-nine-incoming-",rawControl=inputs.failure_files[stem+"prepare/packet/control.json"].content;
 check("Actual prior prepared control equals frozen R2 bytes",rawControl===base.expected_prepared_control.content&&P(rawControl).sha256==="f0390511968f42b67c7e353c0c349c2e9bd84db76fe00f7398a4691fdc12f8db");
 for(const path of[stem+"run/control.json",stem+"preflight/control.json"])eq("Original escaped control JSON values match: "+path,JSON.parse(inputs.failure_files[path].content),JSON.parse(rawControl));
 const compile=JSON.parse(inputs.failure_files[stem+"run/modules/00-"+short+"/evidence/compile.json"].content),compileLog=inputs.failure_files[stem+"run/modules/00-"+short+"/evidence/compile.log"].content;
 eq("Actual original compile record in Root failure report",compile,failure.compile);
 check("Original compile failure and exact log",compile.status==="FAIL"&&compile.exit_code===1&&compile.source_sha256===P(prior).sha256&&compile.audit_source_sha256===P(audit).sha256&&compile.log_sha256===P(compileLog).sha256&&compileLog.includes("maximum number of heartbeats"));
 eq("Actual unchanged original strict stage limits",compile.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200});
 check("Actual original one-thread context",compile.LEAN_NUM_THREADS==="1"&&compile.command[1]==="-DwarningAsError=true"&&compile.command[2]==="-j1");
 const actualRoot=JSON.parse(inputs.failure_files[stem+"run/result.json"].content);
 check("Original accepted prefix empty and native1",actualRoot.status==="FAILED"&&actualRoot.accepted_modules.length===0&&actualRoot.native_processes===1);
 const currentReceipt=JSON.parse(inputs.failure_files[stem+"prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"].content);
 check("Actual Foundation original copy retained",currentReceipt.status==="EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE"&&currentReceipt.native_processes===0&&currentReceipt.dependency_compilations===0&&currentReceipt.dependency_replays===0&&currentReceipt.files.length===3);
 check("All prior217 bodies retained current or exact history",Object.keys(base.files).every(path=>files[path]===base.files[path].content||files[built.history_prefix+path]===base.files[path].content));
 for(const[path,entry]of Object.entries(base.files))check("Exact baseline byte custody: "+path,files[path]===entry.content||files[built.history_prefix+path]===entry.content);
 check("Prior first32 failure files remain in inherited history",Object.keys(base.files).filter(p=>p.startsWith("history/e17-original-51940486598/")).length===32);
 check("Actual primary failure commit and expected terminal branch",facts.required_primary_parent==="c564fb1a6421a38458389f75999a7eb38b91c5a8"&&facts.expected_failed_branch_head==="cc49db774255cb4c03688f5c28c845a69a65e079");
 check("Actual32 custody path membership was independently bound",inputs.failure_recovery.files===32&&inputs.failure_recovery.full_original_blob_pins_exact===true&&inputs.failure_recovery.actual_commit_membership===true&&inputs.failure_recovery.manifest_path_read.readback_exact===true);
 for(const[path,raw]of Object.entries(files))check("Safe exact current payload path: "+path,typeof raw==="string"&&!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(x=>x===".."||x==="."));
 const findings=[
  "Only the current source/review literals and the current delta/metadata guard blocks change in Python; the complete driver main and protected runtime/native functions remain exact.",
  "The original210+17 full source review remains an active requirement. Current126+12 private-proof delta and prior74+8 history are both read and exactly pinned.",
  "The private scalar proof is replaced with a byte-exact inverse; public statement, public proof, complete full1 audit and all resource limits remain unchanged.",
  "Both original E17 failure runs remain complete and distinct. R2 heartbeat failure does not imply an accepted object, replay or audit.",
  "Prior prepared-control raw bytes remain exact; original ASCII-escaped run/preflight controls are compared by JSON values with their independent raw pins retained.",
  "All217 baseline bodies and all32 new failure-custody bodies remain present. Root metadata must remain outside the strict payload.",
  "Foundation original source/object/trace are copied only. No old proof process is added.",
  "The unchanged preparation simulator projects exact new control bytes from text and approved Foundation descriptors; hosted byte validation remains mandatory.",
  "Root alone independently reviews, binds actual parent/ref/run state, activates and acquires original outcomes.",
  "No Python, AST, compiler, checker, provider acquisition, ref mutation or performance-success claim was executed or made by this author."
 ];
 return {schema:"p196-e17-r3-author-controller-review-v1",status:"PASS_EXACT_CURRENT_REVIEW_ORIGINAL_FAILURE_AND_MINIMAL_CONTROL_DELTA",
  controller_author:"/root/verification_route",independent_controller_review:false,source_author:"/root",source_reviewer:"/root/support_witness_lean",
  baseline:P(inputs.baseline_raw),source_packet:P(inputs.source_packet_raw),delta_review:P(inputs.delta_review_raw),original_full_review:P(fullRaw),prior_delta_review:P(priorReviewRaw),
  source:P(source),audit:P(audit),scope,recipes:built.recipes.length,preserved_functions:preserved,
  native_stage_block:P(native),run_stage:P(runStage),complete_engine:P(engine),
  original_failure_commit:facts.required_primary_parent,original_candidate:facts.expected_failed_branch_head,original_run:51944433947,
  original_custody_files:32,original_absent_members:7,original_provider_intake:{log:1,archive:0,status:"CLOSED"},
  checks_passed:checks.length,checks,all_checks_pass:true,findings_count:findings.length,findings,
  execution:{pure_javascript_executed:true,generated_python_executed:false,python_ast_executed:false,host_executed:false,lean_invocations:0,checker_invocations:0,old_native_invocations:0,new_native_invocations:0,provider_original_acquisitions:0,ref_mutations:0}};
}
