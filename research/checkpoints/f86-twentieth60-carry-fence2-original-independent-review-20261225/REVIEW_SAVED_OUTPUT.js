function reviewSavedTwentiethCarryOriginal(I,H) {
const F=I.files,R=I.reference,C=JSON.parse(I.context_text),A=JSON.parse(I.active_pins_text),J=p=>JSON.parse(F[p]);
const checks=[],eq=(a,b)=>H.canon(a)===H.canon(b),add=(check,passed,detail)=>checks.push(detail===undefined?{check,passed:!!passed}:{check,passed:!!passed,detail});
function fp(t,p){const f=H.fingerprint(t);return f.bytes===p.bytes&&f.sha256===p.sha256&&f.git_blob_sha1===p.git_blob_sha1;}
const M=J("ORIGINAL_PRESERVATION_MANIFEST.json"),V=J("ORIGINAL_VERIFIER_REPORT.json"),B=J("ORIGINAL_VERIFIER_INPUT_BINDINGS.json"),L=J("ORIGINAL_INVOCATION_LEDGER.json"),D=J("ORIGINAL_DECODED_FILES.json"),P=J("ORIGINAL_COMPACT_DECODE_RECEIPT.json"),run=J(C.paths.run),E=J(C.paths.export_manifest);
const SR=JSON.parse(R["twentieth_review/INDEPENDENT_SOURCE_REVIEW.json"]),IM=JSON.parse(R["accepted_imports.json"]),RM=JSON.parse(R["runtime_manifest.json"]),PC=JSON.parse(R["CURRENT_PROJECTION_CONTRACT.json"]);
const TR=J("TERMINAL_RUN_METADATA.json"),TJ=J("TERMINAL_JOB_METADATA.json"),job=TJ.jobs[0],O=I.carrier_result.object;
const actual={head:"3faf98d151e49c9c5202d24d05da47718cbcac39",run_id:52157704511,job_id:161283102178,attempt:1,workflow_id:470681040},scope={accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3};
add("actual completed carry-fence2 identity",Object.keys(actual).every(k=>B.actual[k]===actual[k]));
add("custody raw commit sole parent",I.custody_commit.sha==="0fd2a73eebaebadf5fc6ce02ce4caacd87b236c5"&&I.custody_commit.tree.sha==="0af92225217d8e356e2f1a1a0beb752f25d88b81"&&eq(I.custody_commit.parents.map(p=>p.sha),["8dbeabd5d1a66e2169863e2b674d79196087189f"]));
add("actual custody tree complete",I.custody_tree.sha==="029796aa57747e5ce8012d41c6bf825fddd562a9"&&I.custody_tree.truncated===false&&I.custody_tree.tree.length===40);
const leaves=I.custody_tree.tree.filter(x=>x.type==="blob"),rows=I.custody_rows,LM=Object.fromEntries(leaves.map(x=>[x.path,x]));
add("thirty physical leaves and twenty-nine complete texts",leaves.length===30&&rows.length===30&&Object.keys(F).length===29&&new Set(rows.map(x=>x.path)).size===30);
for(const r of rows){const l=LM[r.path];add("actual Git identity "+r.path,!!l&&l.mode===r.mode&&l.sha===r.git_blob_sha1&&l.size===r.bytes);if(r.path in F)add("whole UTF8 body "+r.path,fp(F[r.path],r));else add("sole reconstructed binary leaf",r.path===C.paths.object&&r.bytes===O.bytes&&r.sha256===O.sha256&&r.git_blob_sha1===O.git_blob_sha1);}
const root="research/checkpoints/f86-twentieth60-carry-fence2-original-success-20261225/";
add("exact thirty custody additions",I.custody_delta.files.length===30&&I.custody_delta.files.every(x=>x.status==="added"&&x.filename.startsWith(root))&&eq(I.custody_delta.files.map(x=>x.filename.slice(root.length)).sort(),rows.map(x=>x.path).sort()));
add("preservation manifest actual counts",M.status==="COMPLETE_NINE_ORIGINALS_AND_VERIFIER_DATA_PRESERVED"&&M.original_members===9&&eq(M.originals,{log:1,artifact:0,compact_decoder:1,success_verifier:1}));
add("Root saved report complete immutable identity",H.fingerprint(F["ORIGINAL_VERIFIER_REPORT.json"]).sha256==="bcf3a4db19927838221e5f75caca3b66e9063e738f34e01d9a8b4d4c710f6fc5");
add("Root13760 records all passed without reexecution",V.status==="PASS_TWENTIETH60_ORIGINAL_DATA_FOR_ROOT_ADMISSION_REVIEW"&&V.check_count===13760&&V.checks.length===13760&&V.checks.every(x=>x.passed===true)&&V.failed.length===0);
add("Root report actual identity",Object.keys(actual).every(k=>V.actual[k]===actual[k]));
add("one Root verifier and compact decode",B.verifier_invocations===1&&B.compact_decoder_invocations===1&&L.success_verifier_invocations===1&&L.decoder_invocations===1);
add("closed LOG1 ART0 ledger",B.original_log_acquisitions===1&&B.original_artifact_acquisitions===0&&L.original_log.used===1&&L.original_log.status==="CLOSED_ACQUIRED_AND_WHOLE_READ_BACK"&&L.original_artifact.used===0&&L.original_intake_owner==="Root64");
add("whole saved original log",fp(I.original_log_text,B.actual.original_log_binding));
add("one Root acquisition provenance",B.actual.original_log_binding.acquisition_owner==="root"&&B.actual.original_log_binding.original_acquisitions===1&&eq(B.actual.original_log_binding,L.original_log.binding));
add("whole frozen current context",fp(I.context_text,B.frozen_context)&&B.frozen_context.commit==="39cbf26af36ddbd3dbbdd573010f201c6947d792");
add("twelve current reference texts",Object.keys(R).length===12&&Object.keys(B.reference_identities).length===12);
for(const[p,r]of Object.entries(B.reference_identities))add("current whole reference "+p,typeof R[p]==="string"&&fp(R[p],r));
add("unchanged original verifier and codec",B.verifier_source.sha256==="0ad11b6bf4459c50c8478d4b62f863a8936da8e606799fc788ffbfbefdb2295e"&&B.codec_sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf"&&eq(B.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"]));
add("whole actual active pins",fp(I.active_pins_text,B.active_pins)&&run.pins_sha256===B.active_pins.sha256);
add("whole genuine current control review",fp(I.control_review_text,B.control_review)&&B.control_review.review_commit==="19009474886f7a066147da05546ff010c80990d8");
add("enabled execution-fence2 gate",A.enabled===true&&A.native_task_fence===2&&A.activation_blockers.length===0&&A.control_review.sha256===B.control_review.sha256&&A.files["INDEPENDENT_CONTROL_REVIEW.json"]===B.control_review.sha256);
add("actual reviewed activation parent",I.active_commit.sha===actual.head&&eq(I.active_commit.parents.map(p=>p.sha),["a3045ae411d3c900396aa2f7379b7f27e9730132"]));
const changes=I.active_delta.files;
add("only pins review and identical workflow activation changes",changes.length===3&&changes.some(x=>x.filename.endsWith("/gate_pins.json")&&x.sha===B.active_pins.git_blob_sha1)&&changes.some(x=>x.filename.endsWith("/INDEPENDENT_CONTROL_REVIEW.json")&&x.sha===B.control_review.git_blob_sha1)&&changes.some(x=>x.filename.startsWith(".github/workflows/")&&x.sha===H.fingerprint(R["WORKFLOW.yml"]).git_blob_sha1));
const disabled=JSON.parse(R["gate_pins.json"]),expectedFiles={...disabled.files,"INDEPENDENT_CONTROL_REVIEW.json":B.control_review.sha256};
add("active code and immutable maps equal reviewed map",eq(A.files,expectedFiles)&&eq(A.code_sha256,disabled.code_sha256)&&Object.keys(A.files).length===4127&&Object.keys(A.code_sha256).length===11);
add("exact60/1/1/3 scope",eq(A.new_scope,scope)&&eq(run.scope,scope)&&eq(V.scope,scope)&&eq(C.scope,scope));

add("actual GitHub run and job succeeded on exact head",TR.id===actual.run_id&&TR.head_sha===actual.head&&TR.run_attempt===1&&TR.workflow_id===actual.workflow_id&&TR.status==="completed"&&TR.conclusion==="success"&&TJ.total_count===1&&job.id===actual.job_id&&job.run_id===actual.run_id&&job.head_sha===actual.head&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="success");
add("five required workflow steps succeeded",job.steps.filter(s=>[3,4,5,6,7].includes(s.number)).length===5&&job.steps.filter(s=>[3,4,5,6,7].includes(s.number)).every(s=>s.conclusion==="success"));
const EA=JSON.parse(I.execution_authority_text),EC=EA.reservation.claim,PR=JSON.parse(I.post_execution_recovery_text);
add("whole execution authority pinned separately",H.fingerprint(I.execution_authority_text).sha256==="16d8759963f0033238f8cf899849dc041607d322d8b83f606a377b12e090e1c7");
add("execution-time genuine fence2 covers actual job",EC.agentNumber===64&&EC.owner==="bowen"&&EC.fence===2&&EC.status==="active"&&EC.updatedAt===1798398662819&&EC.expiresAt===1798399562819&&Date.parse(job.started_at)>=EC.updatedAt&&Date.parse(job.completed_at)<EC.expiresAt);
add("post-execution recovery distinct without rerun",PR.execution_claim_fence===2&&PR.current_completion_claim_fence===3&&PR.execution_finished_before_claim_expiry===true&&PR.native_runs_added===0&&PR.originals_added===0);
add("original run schema status and head",run.schema==="p196-r64-fourteen-three-nine-seven-twentieth-native-v1-receipt"&&run.status==="passed"&&run.source_commit===actual.head);
add("single exact target",run.targets.length===1&&run.targets[0].module===C.target.module&&run.targets[0].source_sha256===C.target.source_sha256&&run.targets[0].audit_sha256===C.target.audit_sha256&&run.targets[0].object_sha256===O.sha256&&run.targets[0].status==="passed");
add("original source equals current reviewed source",F[C.paths.source]===R[C.target.source_file]&&H.fingerprint(F[C.paths.source]).bytes===68294&&H.fingerprint(F[C.paths.source]).sha256==="ff303be5544132dcfad4c4790f727fcf390584402a8f8d2ac2c93ee8c1cb7e8f");
add("original full audit equals current reviewed audit",F[C.paths.audit]===R[C.target.audit_file]&&H.fingerprint(F[C.paths.audit]).bytes===14176&&H.fingerprint(F[C.paths.audit]).sha256==="d1c5a147b608a85e424a5db154395d82575ce002f9496a282ad2c07627179f6e");
add("complete source and literal imported audit types",F[C.paths.source].includes(SR.complete_source_type)&&F[C.paths.audit].includes(SR.complete_literal_audit_type)&&V.full_source_type===SR.complete_source_type&&V.full_literal_audit_type===SR.complete_literal_audit_type&&V.public_telescope===SR.public_telescope);
add("original17 binders14 premises5 implications",SR.original_binders===17&&SR.original_premises===14&&SR.conclusion_implications===5&&V.original_binders===17&&V.original_premises===14&&V.conclusion_implications===5);
add("no added public premise or source-review admission",SR.additional_public_premises===0&&eq(SR.new_public_premises,[])&&SR.native_acceptance===false&&SR.new_object===null&&SR.control_approval===false);
add("nine exact selected paths no missing member",D.length===9&&eq(D.map(x=>x.path).sort(),PC.expected_paths.slice().sort())&&P.file_count===9&&P.missing_files.length===0);
const DM=Object.fromEntries(D.map(x=>[x.path,x])),ct=new Uint32Array(256);
for(let n=0;n<256;n++){let c=n;for(let b=0;b<8;b++)c=(c>>>1)^((c&1)?0xedb88320:0);ct[n]=c>>>0;}
function crc(bytes){let c=0xffffffff;for(const b of bytes)c=(c>>>8)^ct[(c^b)&255];return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
for(const d of D){add("raw and permission mode "+d.path,d.original_zip_mode_raw===33188&&d.original_zip_mode===420&&d.original_permission_mode===420);if(d.path===C.paths.object)add("binary original four exact identities",d.bytes===O.bytes&&d.sha256===O.sha256&&d.git_blob_sha1===O.git_blob_sha1&&d.crc32===O.crc32);else add("selected original bytes and CRC "+d.path,fp(F[d.path],d)&&crc(H.utf8(F[d.path]))===d.crc32);}
add("complete independent saved-object reconstruction",I.carrier_result.status==="PASS_SAVED_BASE64_OBJECT_RECONSTRUCTION"&&I.carrier_result.failed.length===0&&I.carrier_result.check_count===31&&I.carrier_result.checks.every(x=>x.passed)&&I.carrier_result.compact_decoder_invocations===0&&eq(O,{bytes:6988112,sha256:"9427b1deb62e52a41ad63b2bf1eaef783e859aa50e1041b4e611563bcc143df2",git_blob_sha1:"17aa3a65c24c0a54f9deb6c41857c1503ee6e594",crc32:"6dc268f7"}));
add("same object in physical tree and Root report",LM[C.paths.object].sha===O.git_blob_sha1&&LM[C.paths.object].size===O.bytes&&V.new_object.sha256===O.sha256&&V.new_object.git_blob_sha1===O.git_blob_sha1);
add("compact receipt within fixed transport bounds",P.raw_bytes===8401319&&P.compressed_bytes===2553611&&P.chunk_count===111&&P.raw_bytes<=PC.raw_bytes_limit&&P.compressed_bytes<=PC.compressed_bytes_limit);
const axes=["propext","Classical.choice","Quot.sound"],stem=C.target.module.split(".").at(-1),endpoint=C.endpoint.endpoint,base="/home/runner/work/_temp/r64-fourteen-three-nine-seven-twentieth-native",rel=C.target.module.replaceAll(".","/")+".olean";
const commands=[[C.compiler,...C.flags,"-o",base+"/objects/"+rel,C.target.module.replaceAll(".","/")+".lean"],[C.checker,C.target.module],[C.compiler,...C.flags,"Audits/"+stem+".lean"]];
const names=["compile","official_replay","imported_audit"],seconds=[37.41122278499998,13.90616372400001,1.7733544429999881];
add("exact three official stages",run.stages.length===3&&eq(run.stages.map(s=>s.stage),names));
add("standard endpoint axioms only",eq(run.targets[0].endpoint_axioms,{[endpoint]:axes}));
for(let n=0;n<3;n++){
 const s=run.stages[n],path=C.prefix+"evidence/"+stem+"."+names[n]+".log",log=F[path],p=s.postcheck;
 add(names[n]+" success receipt",s.status==="passed"&&s.returncode===0&&s.seconds===seconds[n]&&s.seconds>0&&s.seconds<1200&&s.module===C.target.module);
 add(names[n]+" exact official command and isolated roots",eq(s.command,commands[n])&&s.cwd===base+"/lean"&&eq(run.project_lean_roots,[base+"/objects"])&&run.lean_path===base+"/objects");
 add(names[n]+" saved raw log hash",typeof log==="string"&&H.fingerprint(log).sha256===s.log_sha256&&s.log===stem+"."+names[n]+".log");
 if(n===1)add("official replay log exactly empty",log==="");else add(names[n]+" single full endpoint axiom report",log.trim()==="'"+endpoint+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]");
 add(names[n]+" restored links modes and same-object postcheck",p.status==="passed"&&p.accepted_import_count===60&&p.actual_link_count===60&&p.failures.length===0&&p.mode_failures.length===0&&eq(p.restored_objects,{status:"passed",count:60})&&eq(p.new_object_hashes,{[rel]:O.sha256}));
 add(names[n]+" unchanged runtime postcheck",eq(p.runtime,run.runtime_inventory_before_native));
}
add("latest postcheck equals final audit postcheck",eq(run.latest_postcheck,run.stages[2].postcheck));

add("reviewed1200 resource contract unchanged",eq(A.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864})&&eq(A.limits,C.limits)&&eq(A.limits,disabled.limits));
add("exact three new processes no old proof or key action",run.native_processes_started===3&&run.native_launch_attempts===3&&run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.canonical_activation===false&&run.version_probes===0);
add("sixty restored accepted objects and snapshot",IM.imports.length===60&&run.accepted_import_count===60&&Object.keys(run.accepted_import_snapshot).length===60&&Object.keys(run.accepted_import_links).length===60&&eq(run.accepted_import_snapshot,C.expected_snapshot));
for(const r of IM.imports){const p=r.module.replaceAll(".","/")+".olean",link=run.accepted_import_links[p];add("accepted object snapshot and link "+r.module,run.accepted_import_snapshot[p]===r.object.sha256&&link?.object_sha256===r.object.sha256&&link?.target==="/home/runner/work/_temp/r64-fourteen-three-nine-seven-twentieth-native-imports/"+p);}
add("restore permission contract with no mode failure",C.expected_restore_source_mode===292&&C.expected_restore_object_mode===292&&run.stages.every(s=>s.postcheck.mode_failures.length===0));
add("complete runtime manifest identity and counts",H.fingerprint(R["runtime_manifest.json"]).sha256===run.runtime_inventory_before_native.manifest_sha256&&RM.files.length===5145&&RM.files.filter(x=>x.type==="file").length===4672);
const rb=run.runtime_inventory_before_native;
add("runtime inventories match before and every stage",rb.status==="passed"&&rb.declared_records===5145&&rb.declared_regular_files===4672&&rb.actual_entries===5151&&Object.keys(rb.hydrator_parent_directories).length===6&&rb.missing.length===0&&rb.extra.length===0&&rb.changed.length===0&&rb.expected_records_sha256===C.runtime_records_sha256&&rb.actual_records_sha256===C.runtime_records_sha256&&eq(run.runtime,C.runtime));
add("older unknown compiler and full-Std fields stay null",run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null);
const graph=run.source_graph,nodes=Object.keys(graph),ns=new Set(nodes);let pe=0,se=0,unknown=[];
for(const ds of Object.values(graph))for(const d of ds){if(ns.has(d))pe++;else if(d==="Std")se++;else unknown.push(d);}
const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const d of graph[m]||[])if(ns.has(d))visit(d);}visit(C.target.module);
add("current61-node98-project5-Std reachable graph",eq(graph,C.expected_graph)&&eq(graph,V.source_graph)&&nodes.length===61&&pe===98&&se===5&&unknown.length===0&&reached.size===61&&eq(graph[C.target.module],C.target.source_imports));
add("correct successful export schema with old binaries excluded",E.schema==="p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1"&&E.job_status==="success"&&E.old_import_roots_exported===false&&E.provider_cache_exported===false&&E.runtime_binary_archive_exported===false);
add("sole allowed new object",eq(E.allowed_new_objects,[C.paths.object]));
add("eleven exact historical binary omissions",eq(E.omitted_regular_files.map(x=>x.path).sort(),C.export_omission_expectation.historical_objects.slice().sort())&&E.omitted_regular_files.every(x=>x.reason==="not_the_new_object"));
for(const d of D.filter(x=>x.path!==C.paths.export_manifest))add("selected original export inventory "+d.path,E.members[d.path]?.bytes===d.bytes&&E.members[d.path]?.sha256===d.sha256);
const bp="r64-fourteen-three-nine-seven-twentieth-bootstrap/",omitted=new Set(E.omitted_regular_files.map(x=>x.path)),mismatches=[];
for(const[p,sha]of Object.entries(A.files)){const q=bp+p;if(!omitted.has(q)&&E.members[q]?.sha256!==sha)mismatches.push(p);}
add("all current exported gate pins correspond",mismatches.length===0,{checked:Object.keys(A.files).length,omitted_historical:11,mismatches});
add("actual active pins exported exactly",E.members[bp+"gate_pins.json"]?.bytes===B.active_pins.bytes&&E.members[bp+"gate_pins.json"]?.sha256===B.active_pins.sha256);
add("trace and replay key explicitly absent",run.targets[0].trace_sha256===null&&run.targets[0].canonical_replay_key===null&&V.trace===null&&V.canonical_replay_key===null&&!(C.paths.trace in E.members)&&!DM[C.paths.trace]);
const bootstrap=JSON.parse(F[C.paths.bootstrap_log]);
add("original bootstrap passed before native",bootstrap.status==="preflight_passed"&&eq(bootstrap.scope,scope)&&bootstrap.native_processes_started===0);
add("selected projection not full archive inflation",V.archive_full_inflation_claimed===false&&C.export_omission_expectation.full_original_archive_digest_not_recomputed_from_projection===true);
add("preparation wording preserved and expressly phase-qualified",V.qualifications[9].includes("no verifier or decoder has run for this retry")&&V.qualifications[11].includes("remain zero/null")&&L.decoder_invocations===1&&L.success_verifier_invocations===1);
add("Root admission remains separate",V.native_acceptance===false&&M.native_acceptance===false);
const failed=checks.filter(x=>!x.passed);
return {schema:1,status:failed.length?"FAIL_SAVED_TWENTIETH60_ORIGINAL_REVIEW":"PASS_SAVED_TWENTIETH60_ORIGINAL_REVIEW",actual,scope,check_count:checks.length,failed,checks,object:O,stages:run.stages.map(s=>({stage:s.stage,status:s.status,returncode:s.returncode,seconds:s.seconds})),graph:{nodes:nodes.length,project_edges:pe,standard_edges:se,reachable:reached.size},root_verifier_records_observed:13760,root_verifier_records_reexecuted:0,own_compact_decoder_invocations:0,own_success_verifier_invocations:0,own_original_provider_requests:0,own_native_executions:0,resource_evidence:"Reviewed executed controller and original stage receipts; no physical resource-prefix log asserted.",phase_qualification:"Frozen report qualifications9 and11 describe prior preparation only. Current original ledger is LOG1/ART0/decoder1/verifier1. Execution fence2 and post-execution completion fence3 remain distinct.",native_admission_issued:false,global_result:"P196_UNDECIDED"};
}
