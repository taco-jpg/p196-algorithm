function reconcileOriginal61Complete(ctx,H){
 const checks=[], findings=[], rows=[], proposal=[];
 const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const same=(a,b)=>canon(a)===canon(b);
 const check=(name,ok,detail)=>{const r={name,pass:!!ok};if(!ok){r.detail=detail;findings.push(r)}checks.push(r);return !!ok};
 const id=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const get=p=>ctx.files[p], json=p=>get(p)?.parsed;
 const ix=ctx.index.parsed, pub=ctx.publication.parsed, sel=ctx.selection.parsed, ss=sel.subjects;
 const m=json("originals/RESTORE_MANIFEST.json"),b=json("originals/BATCH_RECEIPT.json"),a=json("originals/AUTHORIZATION.json"),restore=json("originals/RESTORE_RECEIPT.json"),runtime=json("originals/RUNTIME.json"),sdk=json("originals/OFFICIAL_SDK_IMPORTS.json");
 const registry=ctx.registry.parsed,ledger=ctx.ledger.parsed, byPath=new Map(ix.files.map(f=>[f.path,f])),pubByPath=new Map(pub.published_files.map(f=>[f.path,f]));
 const binaryQualification="Candidate object and ZIP bytes are bound by exact original receipt/index/publication identities; this independent pass did not fetch binary objects or archive bytes.";
 check("index.unique_paths",byPath.size===ix.files.length);
 check("index.file_count",ix.file_count===ix.files.length);
 check("publication.schema",pub.schema==="P196_NATIVE61_IMMUTABLE_EVIDENCE_PUBLICATION_V1");
 check("publication.exact_file_index",same(id(pub.complete_file_index),ctx.index.identity));
 check("publication.dispositions_unassessed",pub.source_dispositions==="NOT_ASSESSED");
 check("publication.original_batch_not_synthesized",pub.original_batch_synthesized===false);
 check("publication.zero_compilers",pub.compiler_or_provider_invocations===0);
 check("publication.zero_refs",pub.git_ref_updates===0);
 check("publication.no_auto_retry",pub.automatic_retry===false);
 check("publication.artifact",pub.artifact_id===18290573226);
 check("publication.zip_identity",/^[0-9a-f]{40}$/.test(pub.whole_original_zip.git_blob)&&pub.whole_original_zip.bytes===36339707&&pub.whole_original_zip.sha256==="ed94054934eacc6ab6ad48570fdc5bac06dc03e757e3e4052bfc0f574f9bffb5");
 check("publication.published_count",pub.published_file_count===pub.published_files.length);
 check("publication.zip_only_count",pub.zip_only_file_count===pub.zip_only_files.length);
 check("publication.complete_partition_count",pub.published_files.length+pub.zip_only_files.length===ix.files.length+1);
 const publicationPaths=new Set();
 for(const f of [...pub.published_files,...pub.zip_only_files]){
   check("publication.unique:"+f.path,!publicationPaths.has(f.path));publicationPaths.add(f.path);
   if(f.path==="FILE_INDEX.json"){check("publication.index_leaf",same(id(f),ctx.index.identity));continue}
   if(f.path==="original_artifact.zip"){check("publication.zip_leaf",same(id(f),id(pub.whole_original_zip))&&same(id(f),id(byPath.get(f.path)||{})));continue}
   check("publication.indexed:"+f.path,!!byPath.get(f.path)&&same(id(f),id(byPath.get(f.path))));
   if("published_git_blob"in f)check("publication.exact_git:"+f.path,f.published_git_blob===f.git_blob);
 }
 for(const [path,v] of Object.entries(ctx.files)){
   const f=byPath.get(path);
   check("text.index_identity:"+path,!!f&&same(v.identity,id(f)));
   check("text.bytes:"+path,H.utf8ByteLength(v.raw)===v.identity.bytes);
   check("text.sha256:"+path,H.sha256Text(v.raw)===v.identity.sha256);
   check("text.git_identity:"+path,same(H.textPin(v.raw),v.identity));
   check("text.published:"+path,!!pubByPath.get(path)&&same(id(pubByPath.get(path)),v.identity));
 }
 check("selection.count76",ss.length===76);
 check("selection.ordered_index",ss.every((s,i)=>s.index===i));
 check("selection.unique_sources",new Set(ss.map(s=>s.source.git_blob)).size===76);
 check("selection.unique_modules",new Set(ss.map(s=>s.module)).size===76);
 check("selection.audits545",ss.reduce((n,s)=>n+s.audits.length,0)===545);
 check("selection.manifest_subjects_exact",same(ss,m.subjects));
 check("selection.original_copy",same(id(byPath.get("originals/NATIVE61_FROZEN_SUBJECTS.json")||{}),ctx.selection.identity));
 check("selection.authorization_pin",same(a.selection_pin,ctx.selection.identity));
 check("selection.authorization_targets",same(a.targets,ss.map(s=>s.source.git_blob)));
 check("manifest.original_hash",a.manifest_sha256===get("originals/RESTORE_MANIFEST.json").identity.sha256);
 check("manifest.original_blob",same(get("originals/RESTORE_MANIFEST.json").identity,ctx.expected.manifest));
 check("manifest.registry_exact",same(m.providers,registry));
 check("manifest.provider_count",m.provider_count===1053&&registry.length===1053);
 check("registry.unique_modules",new Set(registry.map(r=>r.module)).size===1053);
 check("registry.authorization_count",a.accepted_provider_count===1053);
 check("registry.no_provider_replay",a.accepted_provider_invocations===0&&b.accepted_provider_invocations===0&&restore.accepted_compiler_invocations===0&&restore.accepted_kernel_replays===0);
 check("ledger.original_copy",same(id(byPath.get("originals/CUMULATIVE_CONSUMPTION.json")||{}),ctx.ledger.identity));
 check("ledger.authorization_pin",same(a.current_cumulative_consumption,ctx.ledger.identity));
 check("ledger.count732",ledger.count===732&&ledger.consumed_source_ids.length===732&&new Set(ledger.consumed_source_ids).size===732&&a.cumulative_consumed_count===732);
 check("ledger.no_selected_reentry",ss.every(s=>!ledger.consumed_source_ids.includes(s.source.git_blob)));
 check("registry.no_selected_source_reentry",ss.every(s=>!registry.some(r=>r.source.git_blob===s.source.git_blob)));
 check("restore.status",restore.status==="EXACT_ACCEPTED_COPIES");
 check("restore.count",restore.objects.length===1053);
 const restored=new Map(restore.objects.map(r=>[r.module,r]));
 check("restore.unique_modules",restored.size===1053);
 for(const r of registry){const x=restored.get(r.module);
   check("restore.source:"+r.module,x&&same(x.source,r.source));
   check("restore.object:"+r.module,x&&same(x.object,r.object));
   check("restore.provider:"+r.module,x&&x.provider===r.provider.kind);
   check("restore.readonly:"+r.module,x?.mode==="0444");
 }
 const limits={timeout_seconds:1200,address_space_bytes:6442450944,jobs:1};
 check("runtime.limits",same(m.limits,limits));
 check("runtime.archive",same(runtime.archive,m.runtime.archive));
 check("runtime.executable",same(runtime.executable,m.runtime.executable));
 check("runtime.no_version_probe",runtime.version_probe_invocations===0);
 check("runtime.original_version",runtime.version_from_original==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)");
 check("sdk.status",sdk.status==="PINNED_OFFICIAL_RUNTIME_MODULES");
 check("sdk.exact_names",same(sdk.modules.map(x=>x.module),["Std","Lean"]));
 check("sdk.archive",same(sdk.runtime_archive,m.runtime.archive));
 check("sdk.executable",same(sdk.executable,m.runtime.executable));
 check("sdk.zero_invocations",sdk.compiler_invocations===0&&sdk.kernel_replays===0);
 for(const x of sdk.modules){check("sdk.path:"+x.module,x.runtime_relative_path==="lib/lean/"+x.module+".olean");check("sdk.object_shape:"+x.module,/^[0-9a-f]{40}$/.test(x.object.git_blob)&&/^[0-9a-f]{64}$/.test(x.object.sha256)&&x.object.bytes>0)}
 const run=json("metadata/native_run.json"),job=json("metadata/native_job.json");
 const head="b8f7a2c459c5af1d562e60a01ed7861e8e501750",runId=52868908296,jobId=163669065132;
 check("metadata.run",run.id===runId&&run.head_sha===head&&run.run_attempt===1&&run.run_number===61&&run.workflow_id===472486473&&run.status==="completed"&&run.conclusion==="failure");
 check("metadata.job",job.id===jobId&&job.run_id===runId&&job.head_sha===head&&(!("run_attempt" in job)||job.run_attempt===1)&&job.status==="completed"&&job.conclusion==="failure");
 check("metadata.authorization",a.head===head&&String(a.run_id)===String(runId));
 check("metadata.publication",pub.native_run===runId&&pub.native_job===jobId&&pub.native_head===head);
 check("metadata.original_compiler_step_once",job.steps.filter(x=>x.name==="Restore exact providers and verify selected new sources").length===1);
 check("metadata.original_evidence_preserved",job.steps.some(x=>x.name==="Preserve original receipts, full logs, exact sources, and candidate objects"&&x.conclusion==="success"));
 check("batch.count76",b.selected_source_count===76);
 check("batch.automatic_reentry_false",b.automatic_reentry_allowed===false);
 const resultMap=new Map(b.results.map(r=>[r.module,r])),blockedMap=new Map(b.blocked.map(r=>[r.module,r])),installedMap=new Map(b.installed_new_suppliers.map(r=>[r.module,r]));
 check("batch.unique_results",resultMap.size===b.results.length);
 check("batch.unique_blocked",blockedMap.size===b.blocked.length);
 check("batch.unique_installed",installedMap.size===b.installed_new_suppliers.length);
 check("batch.complete_partition",resultMap.size+blockedMap.size===76&&ss.every(s=>resultMap.has(s.module)!==blockedMap.has(s.module)));
 check("batch.ordered_results",same(b.results.map(r=>r.module),ss.filter(s=>resultMap.has(s.module)).map(s=>s.module)));
 check("batch.ordered_blocked",same(b.blocked.map(r=>r.module),ss.filter(s=>blockedMap.has(s.module)).map(s=>s.module)));
 check("batch.raw_uninvoked",same(b.uninvoked,b.blocked.map(r=>r.source.git_blob)));
 const available=new Set([...registry.map(r=>r.module),"Std","Lean"]),consumed=[],allowedAxioms=new Set(["propext","Classical.choice","Quot.sound"]);
 let totalAudits=0,pass=0,reject=0,timeout=0,uninvoked=0;
 for(const s of ss){
   const i=s.index,prefix="originals/source_"+i+"/",sourceFiles=ix.files.filter(f=>f.path.startsWith(prefix)),missing=s.imports.filter(x=>!available.has(x));
   const r=resultMap.get(s.module),blocked=blockedMap.get(s.module);
   check("subject.relative_source:"+i,s.relative_source===s.module.replaceAll(".","/")+".lean");
   check("subject.sdk_boundary:"+i,s.imports.every(x=>x.startsWith("P196.")||x==="Std"||x==="Lean"));
   const evidence={};for(const f of sourceFiles)evidence[f.path.slice(prefix.length)]=id(f);
   if(blocked){
     uninvoked++;const u=json(prefix+"UNINVOKED.json");
     check("uninvoked.exact_batch:"+i,same(u,blocked));
     check("uninvoked.source:"+i,u?.module===s.module&&same(u?.source,s.source));
     check("uninvoked.status:"+i,u?.status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER"&&u.original_invocations===0);
     check("uninvoked.missing:"+i,missing.length>0&&same(u?.missing_modules,missing),{expected:missing,actual:u?.missing_modules});
     check("uninvoked.only_record:"+i,sourceFiles.length===1&&sourceFiles[0].path===prefix+"UNINVOKED.json");
     check("uninvoked.not_installed:"+i,!installedMap.has(s.module));
     rows.push({index:i,module:s.module,source:s.source,classification:"EXPLICIT_UNINVOKED",raw_status:u?.status,missing_modules:missing,files:evidence,invocations:0});continue;
   }
   check("invoked.dependencies_available:"+i,missing.length===0,missing);
   const receipt=json(prefix+"RECEIPT.json"),marker=json(prefix+"SOURCE_CONSUMED.json"),src=get(prefix+"SOURCE.lean.txt"),stdout=get(prefix+"STDOUT.txt"),stderr=get(prefix+"STDERR.txt");
   check("invoked.receipt_batch:"+i,same(receipt,r));
   check("invoked.module_source:"+i,receipt?.module===s.module&&same(receipt?.source,s.source));
   check("invoked.schema:"+i,receipt?.schema==="P196_SINGLE_NEW_CLOUD_ORIGINAL_V1");
   check("invoked.exact_one:"+i,receipt?.original_invocations===1&&receipt.accepted_provider_invocations===0);
   check("invoked.limits:"+i,same(receipt?.limits,limits)&&same(marker?.limits,limits));
   check("invoked.source_bytes:"+i,same(src?.identity,s.source));
   const importLines=src.raw.split(/\r?\n/).map(x=>x.trim()).filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).split(/\s+/));
   const auditLines=src.raw.split(/\r?\n/).map(x=>x.trim()).filter(x=>x.startsWith("#print axioms "));
   const optionLines=src.raw.split(/\r?\n/).map(x=>x.trim()).filter(x=>x.startsWith("set_option "));
   check("invoked.imports:"+i,same(importLines,s.imports));
   check("invoked.audit_commands:"+i,same(auditLines,s.literal_ordered_audits));
   check("invoked.options:"+i,same(optionLines,s.options));
   check("invoked.marker_target:"+i,same(marker?.target,s));
   check("invoked.marker_before_entry:"+i,marker?.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false&&marker.unknown_outcome_requires_preservation===true);
   const output="/home/runner/work/_temp/p196-native311-originals/source_"+i+"/"+s.module.split(".").at(-1)+".olean";
   const command=["/home/runner/work/_temp/native311-runtime-52868908296/lean-4.19.0-linux/bin/lean","-j","1","-o",output,s.relative_source];
   check("invoked.command:"+i,same(marker?.command,command),{expected:command,actual:marker?.command});
   check("invoked.stdout:"+i,same(receipt?.stdout,{bytes:stdout.identity.bytes,sha256:stdout.identity.sha256}));
   check("invoked.stderr:"+i,same(receipt?.stderr,{bytes:stderr.identity.bytes,sha256:stderr.identity.sha256}));
   check("invoked.elapsed:"+i,typeof receipt.elapsed_seconds==="number"&&Number.isFinite(receipt.elapsed_seconds)&&receipt.elapsed_seconds>=0);
   consumed.push(s.source.git_blob);
   if(receipt.status==="PASS"){
     pass++;check("pass.exit_object:"+i,receipt.exit_code===0&&receipt.adoptable_object===true&&receipt.candidate_object?.bytes>0);
     check("pass.stderr_empty:"+i,stderr.raw==="");
     const auditPattern=/'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g;
     const audits=[...stdout.raw.matchAll(auditPattern)].map(x=>({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(t=>t.trim()).filter(Boolean)}));
     const residual=stdout.raw.replace(auditPattern,"").split(/\r?\n/).map(x=>x.trim()).filter(Boolean);
     let allowedResidual=residual.length===0;
     if(residual.length){
       const esc=s.relative_source.replace(/[.*+?^\x24{}()|[\]\\]/g,"\\$&");
       const warning=new RegExp("^"+esc+":\\d+:\\d+: warning: unused variable \u0060[^\u0060]+\u0060$");
       const exactWarningPairs=residual.length%2===0&&residual.every((x,j)=>j%2===0?warning.test(x):x==="note: this linter can be disabled with \u0060set_option linter.unusedVariables false\u0060");
       const reviewed=(ctx.non_audit_stdout_reviews||[]).filter(x=>x.index===i);
       const exactReviewedSimpa=i===35&&same(s.source,{"git_blob":"a1bda73e00da7cdbe2c7895151064afa4d55c93a","bytes":9929,"sha256":"026e60a368264297f6b839e32b076735cf9290388f9518a8fb38c6f38fc495cf"})&&same(stdout.identity,{"git_blob":"67a7d0971ac0605c358b111dec66687b3c902641","bytes":1375,"sha256":"8d39d3cf3052963ae50e5b79fc0d17d33c315d9b05874125272b01b581e343d0"})&&same(residual,["P196/W20ScalarT240/Terminal2ElevenNineLowEightFifteenReturnAlgebra.lean:96:2: warning: try 'simp' instead of 'simpa'","note: this linter can be disabled with `set_option linter.unnecessarySimpa false`"])&&reviewed.length===1&&reviewed[0].status==="ROOT_REVIEWED_EXACT_UNNECESSARY_SIMPA_WARNING";
       allowedResidual=(exactWarningPairs||exactReviewedSimpa)&&reviewed.length===1&&same(reviewed[0].source,s.source)&&same(reviewed[0].stdout,stdout.identity)&&same(reviewed[0].lines,residual);
     }
     check("pass.stdout_fully_accounted:"+i,allowedResidual,{residual});
     check("pass.no_error_or_sorry:"+i,!/\bsorryAx\b|\berror:|\bpanic\b/i.test(stdout.raw));
     check("pass.ordered_audit_names:"+i,same(audits.map(x=>x.declaration),s.audits),{expected:s.audits,actual:audits.map(x=>x.declaration)});
     check("pass.ordered_receipt_audits:"+i,same(audits,receipt.printed_axioms));
     for(const audit of audits)check("pass.standard_axioms:"+i+":"+audit.declaration,audit.axioms.every(x=>allowedAxioms.has(x))&&new Set(audit.axioms).size===audit.axioms.length,audit);
     totalAudits+=audits.length;
     const installed=json(prefix+"INSTALLED_SUPPLIER.json"),objectPath=prefix+s.module.split(".").at(-1)+".olean",object=byPath.get(objectPath);
     check("pass.installed_batch:"+i,same(installed,installedMap.get(s.module)));
     check("pass.installed_source:"+i,installed?.module===s.module&&same(installed?.source,s.source));
     check("pass.installed_object:"+i,same(installed?.object,receipt.candidate_object)&&!!object&&same(id(object),receipt.candidate_object));
     check("pass.published_object:"+i,!!pubByPath.get(objectPath)&&same(id(pubByPath.get(objectPath)),receipt.candidate_object));
     check("pass.installed_readonly:"+i,installed?.mode==="0444"&&installed.accepted_provider_invocations===0);
     check("pass.installed_audits:"+i,same(installed?.audits,audits));
     check("pass.exact_files:"+i,sourceFiles.length===7&&Object.keys(evidence).every(x=>["INSTALLED_SUPPLIER.json","RECEIPT.json","SOURCE.lean.txt","SOURCE_CONSUMED.json","STDERR.txt","STDOUT.txt",s.module.split(".").at(-1)+".olean"].includes(x)));
     check("pass.new_module:"+i,!available.has(s.module));
     available.add(s.module);
     proposal.push({module:s.module,source:s.source,imports:s.imports,object:receipt.candidate_object,destination:s.module.replaceAll(".","/")+".olean",provider:{kind:"direct_authenticated_git_blob",object_blob:receipt.candidate_object,receipt:get(prefix+"RECEIPT.json").identity,receipt_mode:"native",adoptable_object_required:true,original_run:runId,original_job:jobId}});
     rows.push({index:i,module:s.module,source:s.source,classification:"CONSUMED_COMPLETE_PASS",raw_status:"PASS",files:evidence,invocations:1,ordered_audits:audits,object:receipt.candidate_object});
   }else{
     if(receipt.status==="TIMEOUT")timeout++;else reject++;
     check("rejected.status_exit:"+i,["REJECTED","TIMEOUT"].includes(receipt.status)&&Number.isInteger(receipt.exit_code)&&receipt.adoptable_object===false);
     check("rejected.not_installed:"+i,!installedMap.has(s.module));
     const failedObjectPath=prefix+s.module.split(".").at(-1)+".olean",failedObject=byPath.get(failedObjectPath);
     if(receipt.candidate_object){
       check("rejected.candidate_preserved:"+i,!!failedObject&&same(id(failedObject),receipt.candidate_object));
       check("rejected.candidate_published:"+i,!!pubByPath.get(failedObjectPath)&&same(id(pubByPath.get(failedObjectPath)),receipt.candidate_object));
     }else check("rejected.no_candidate:"+i,!failedObject);
     const failedNames=["RECEIPT.json","SOURCE.lean.txt","SOURCE_CONSUMED.json","STDERR.txt","STDOUT.txt",...(receipt.candidate_object?[s.module.split(".").at(-1)+".olean"]:[])];
     check("rejected.exact_files:"+i,sourceFiles.length===failedNames.length&&Object.keys(evidence).every(x=>failedNames.includes(x)));
     rows.push({index:i,module:s.module,source:s.source,classification:receipt.status==="TIMEOUT"?"CONSUMED_COMPLETE_TIMEOUT":"CONSUMED_COMPLETE_REJECTED",raw_status:receipt.status,files:evidence,invocations:1,exit_code:receipt.exit_code,stderr_text:stderr.raw,audit_error:receipt.audit_error??null,candidate_object_preserved_unadopted:receipt.candidate_object??null});
   }
 }
 check("summary.exact_invocations",consumed.length===b.results.length&&new Set(consumed).size===consumed.length);
 check("summary.complete_76",pass+reject+timeout+uninvoked===76&&rows.length===76);
 check("summary.clean_audit_count",totalAudits<=545&&Number.isInteger(totalAudits));
 check("summary.installed_passes",installedMap.size===pass&&proposal.length===pass);
 check("summary.1053_baseline_proposal",registry.length===1053&&registry.length+proposal.length===1053+pass);
 const projectedConsumption=[...ledger.consumed_source_ids,...consumed];
 check("summary.732_ordered_basis",projectedConsumption.length===732+consumed.length&&new Set(projectedConsumption).size===projectedConsumption.length);
 const qualified=findings.length===0;
 const proposedLedger=qualified?{schema:ledger.schema,status:"PROPOSED_AFTER_ORIGINAL61_ROOT_ADOPTION_REQUIRED",count:projectedConsumption.length,consumed_source_ids:projectedConsumption,basis:ctx.ledger.identity,original61:{original_run:runId,original_job:jobId,head,added:consumed.length,explicit_uninvoked:uninvoked,unknown:0},automatic_reentry_allowed:false}:null;
 return {schema:"P196_ORIGINAL61_INDEPENDENT_RECEIPT_RECONCILIATION_V1",status:qualified?"CLOSED_STATIC_EVIDENCE_QUALIFICATION_NO_ADOPTION":"OPEN_FINDINGS_NO_ADOPTION",checks,findings,summary:{selected:76,expected_audits:545,invoked:qualified?consumed.length:null,pass:qualified?pass:null,rejected:qualified?reject:null,timeout:qualified?timeout:null,uninvoked:qualified?uninvoked:null,clean_pass_audits:qualified?totalAudits:null,unknown:qualified?0:76,accepted_baseline:1053,proposed_accepted:qualified?1053+proposal.length:null,global_consumption_baseline:732,proposed_consumption:qualified?projectedConsumption.length:null},reported_disposition_counts:{invoked:consumed.length,pass,rejected:reject,timeout,uninvoked,qualification:qualified?"EXACT_ALL_BINDINGS_CLOSED":"RAW_REPORTS_ONLY_PENDING_FINDINGS"},rows,proposed_provider_additions:qualified?proposal:[],proposed_registry:qualified?[...registry,...proposal]:null,consumed_source_additions:qualified?consumed:[],proposed_consumption:proposedLedger,binary_qualification:binaryQualification,root_adoption_required:true,proposal_is_not_adoption:true,parallel_stock_consumption_qualification:"Only the exact 732 prior identities and entered Original61 source identities are proposed. Any later disjoint stock consumption must be reconciled and merged explicitly by Root.",execution_qualification:"Only this JavaScript text/JSON/hash reconciliation may be run on supplied immutable evidence. It never invokes original or reviewed Lean, a controller, provider, or source; it performs no network, log, archive, object, workflow or ref operation."};
}

const ORIGINAL61_BASELINE={
  "original": {
    "native_run_id": 52868908296,
    "native_job_id": 163669065132,
    "native_head": "b8f7a2c459c5af1d562e60a01ed7861e8e501750",
    "native_attempt": 1,
    "artifact_id": 18290573226,
    "artifact_bytes": 36339707,
    "artifact_sha256": "ed94054934eacc6ab6ad48570fdc5bac06dc03e757e3e4052bfc0f574f9bffb5",
    "native_run_number": 61,
    "native_workflow_id": 472486473,
    "native_workflow_path": ".github/workflows/research-494839-native311-once.yml",
    "native_job_name": "originals",
    "native_run_conclusion": "failure",
    "native_job_conclusion": "failure",
    "artifact_name": "p196-494839-native311-52868908296-1"
  },
  "evidence_root": "research/checkpoints/494839-native61-evidence-52868908296",
  "selected_sources": 76,
  "ordered_audits": 545,
  "accepted_provider_count": 1053,
  "consumed_source_count": 732,
  "fixed_inputs": {
    "selection": {
      "git_blob": "69cfb7ba883fdc4d848d1f89bcc9869a3e0c437c",
      "bytes": 739333,
      "sha256": "b1b0a5598ffa81ca99c5d915c709d9593c513502258679763a4e914cacb6b1f5"
    },
    "registry": {
      "git_blob": "c9202697927620ca6e36cb90a4c255edb1bcd29d",
      "bytes": 1939748,
      "sha256": "7f567049b8da6f9e608e56dcf1a3a419f4877db5c32e3e0c85d9956e98845cc5"
    },
    "ledger": {
      "git_blob": "fbd2357d748d752891b6c2da11bebdde2dee6888",
      "bytes": 35732,
      "sha256": "3da7752b9aa0960443f14f77a42d35f062b2a132fe58693ebb1ba1595384cf25"
    },
    "canonical60": {
      "git_blob": "aa83b3e2392f958cf7c57afbdd421017eaacfd08",
      "bytes": 131995,
      "sha256": "6594ac560e2d44c40b9684ecb91a98c8541ced3e02e0757e5b544d726da8bbc5"
    },
    "adoption60": {
      "git_blob": "a210d538beb0fc819dca1bd932ce64288d0fc292",
      "bytes": 108725,
      "sha256": "a1c05d676ecd34226bd735cf763b94eb27d8f9506d3151cd6acb0e5ad45d6862"
    },
    "root_recovery_activation": {
      "git_blob": "af403287dd752711e5bad00f8ffac4853492f877",
      "bytes": 3488,
      "sha256": "8b96da1b0943c4351c2593c9a17f91c418d26b9f3f7df9e9af7e8a7e8011210e"
    }
  },
  "recovery_script": {
    "git_blob": "6055e79402d452b5381a53cb9246800027e9cd8b",
    "bytes": 40120,
    "sha256": "1e81b81babbcfb0a7be93497bf664c83414434663ababf8abe962da0b5086d29"
  },
  "recovery_workflow": {
    "git_blob": "fb91874fa753889c4b178843ffb42b6bd94de50c",
    "bytes": 1257,
    "sha256": "7da201164caa64ad75e8b87bce827e9ba8432c99f456afcbfdad294448003ec3"
  },
  "recovery_activation_git_blob": "af403287dd752711e5bad00f8ffac4853492f877",
  "publication_policy": {
    "automatic_retry": false,
    "endpoint": "/repos/taco-jpg/p196-algorithm/git/blobs",
    "git_ref_updates": false,
    "issue_or_comment_writes": false,
    "max_blob_bytes": 67108864,
    "max_blob_posts": 1024,
    "max_published_raw_bytes": 268435456,
    "minimum_post_interval_seconds": 1,
    "mode": "IMMUTABLE_GIT_BLOBS_ONLY",
    "source_or_provider_execution": false
  },
  "bounded_text": {
    "max_total_bytes": 16777216,
    "max_single_text_bytes": 8388608
  },
  "required_future_pins": {
    "manifest": null,
    "publication": null,
    "file_index": null,
    "recovery_summary": null
  }
};

function original61TextPlan(index){
 const primary=["originals/RESTORE_MANIFEST.json","originals/BATCH_RECEIPT.json","originals/AUTHORIZATION.json","originals/RESTORE_RECEIPT.json","originals/RUNTIME.json","originals/OFFICIAL_SDK_IMPORTS.json","originals/CUMULATIVE_CONSUMPTION.json","originals/NATIVE61_FROZEN_SUBJECTS.json","metadata/native_run.json","metadata/native_job.json","metadata/native_job_normalized.json","metadata/original_artifact.json","metadata/recovery_activation.json","EVIDENCE_EXPORT.json","ORIGINAL_RECORD_PRESENCE.json"];
 const fileMap=new Map(index.files.map(f=>[f.path,f]));
 const sourcePattern=/^originals\/source_(\d+)\/(UNINVOKED\.json|RECEIPT\.json|SOURCE_CONSUMED\.json|INSTALLED_SUPPLIER\.json|SOURCE\.lean\.txt|STDOUT\.txt|STDERR\.txt)$/;
 const selected=index.files.filter(f=>{const match=f.path.match(sourcePattern);return match&&Number(match[1])<76;}).map(f=>f.path);
 const failures=index.files.filter(f=>f.path.startsWith("originals/")&&f.path.toUpperCase().endsWith("FAILURE.JSON")).map(f=>f.path);
 const paths=[...new Set([...primary,...selected,...failures])];
 const missing=paths.filter(p=>!fileMap.has(p)),records=paths.filter(p=>fileMap.has(p)).map(p=>fileMap.get(p));
 return {schema:"P196_ORIGINAL61_BOUNDED_TEXT_PLAN_V1",paths,records,missing_required_paths:missing,total_text_bytes:records.reduce((n,f)=>n+f.bytes,0),binary_reads_required:false,whole_zip_or_accepted_source_copies_required:false};
}
function reconcileOriginal61(ctx,H){
 const B=ORIGINAL61_BASELINE,checks=[],findings=[];
 const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const same=(a,b)=>canon(a)===canon(b);
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const validPin=x=>x&&/^[0-9a-f]{40}$/.test(x.git_blob)&&Number.isSafeInteger(x.bytes)&&x.bytes>=0&&/^[0-9a-f]{64}$/.test(x.sha256);
 const check=(name,ok,detail)=>{const v={name,pass:!!ok};if(!ok){v.detail=detail;findings.push(v);}checks.push(v);return !!ok;};
 const held=(status,detail)=>({schema:"P196_ORIGINAL61_INDEPENDENT_RECEIPT_RECONCILIATION_V1",status,checks,findings,summary:{selected:76,expected_audits:545,unknown:76,accepted_baseline:1053,global_consumption_baseline:732},detail,proposed_provider_additions:[],proposed_registry:null,consumed_source_additions:[],proposed_consumption:null,root_adoption_required:true,proposal_is_not_adoption:true,missing_records_are_not_zero_execution_evidence:true,execution_qualification:"No original or reviewed compiler, controller, provider or source is invoked. This helper only checks supplied text, JSON and byte identities."});
 try{
   const expected=ctx.expected||{},pending=["manifest","publication","file_index","recovery_summary"].filter(k=>!validPin(expected[k]));
   if(pending.length)return held("PREPARATION_ONLY_AWAITING_EXACT_ORIGINAL_RECOVERY",{missing_pins:pending});
   const normalized={...ctx,expected,files:{},non_audit_stdout_reviews:[]};
   const verifiedJson=(name,item,exact)=>{
     if(!check("input.present:"+name,item&&typeof item.raw==="string"&&validPin(item.identity)))throw new Error("Missing immutable input "+name);
     check("input.pin:"+name,same(item.identity,exact));
     check("input.raw_identity:"+name,same(H.textPin(item.raw),exact));
     const parsed=JSON.parse(item.raw);
     if("parsed"in item)check("input.parsed_equal_raw:"+name,same(item.parsed,parsed));
     return {raw:item.raw,identity:item.identity,parsed};
   };
   for(const [name,exact] of Object.entries(B.fixed_inputs))normalized[name]=verifiedJson(name,ctx[name],exact);
   normalized.index=verifiedJson("file_index",ctx.index,expected.file_index);
   normalized.publication=verifiedJson("publication",ctx.publication,expected.publication);
   normalized.recovery_summary=verifiedJson("recovery_summary",ctx.recovery_summary,expected.recovery_summary);
   if(findings.length)return held("HOLD_IMMUTABLE_INPUT_MISMATCH",{stage:"top_level_inputs"});
   const rec=normalized.canonical60.parsed,ad=normalized.adoption60.parsed,sel=normalized.selection.parsed,reg=normalized.registry.parsed,ledger=normalized.ledger.parsed;
   check("canonical60.record_registry",same(rec.accepted_registry_after,B.fixed_inputs.registry));
   check("canonical60.record_consumption",same(rec.consumption_after,B.fixed_inputs.ledger));
   check("canonical60.adoption_registry",same(ad.accepted_registry_after,B.fixed_inputs.registry));
   check("canonical60.adoption_consumption",same(ad.consumption_after,B.fixed_inputs.ledger));
   check("canonical60.record_adoption_counts",same(rec.counts,ad.counts)&&same(rec.counts,{"selected":72,"pass":15,"rejected":7,"timeout":0,"uninvoked":50,"consumed":22,"unknown":0,"clean_audits":100,"accepted_before":1038,"proposed_accepted_after":1053,"consumed_before":710,"proposed_consumed_after":732,"new_object_bytes":29460216}));
   check("canonical60.adoption_authorized",rec.adoption_authorized===true&&ad.adoption_authorized===true);
   check("selection.registry",same(sel.accepted_provider_registry,B.fixed_inputs.registry)&&sel.accepted_provider_count===1053);
   check("selection.ledger",same(sel.cumulative_consumption,B.fixed_inputs.ledger));
   check("selection.original59_record",same(sel.prior_native60_record,B.fixed_inputs.canonical60));
   check("baseline.registry_count",Array.isArray(reg)&&reg.length===1053);
   check("baseline.ledger_count",ledger.count===732&&ledger.consumed_source_ids.length===732&&ledger.automatic_reentry_allowed===false);
   const ix=normalized.index.parsed,pub=normalized.publication.parsed,summary=normalized.recovery_summary.parsed;
   check("index.schema",ix.schema==="p196.evidence-file-sha-index.v1"&&Array.isArray(ix.files));
   check("index.evidence_root",ix.root===B.evidence_root&&pub.evidence_root===B.evidence_root);
   check("index.zip_preserved_unassessed",ix.artifact_zip_downloaded===true&&ix.source_dispositions==="NOT_ASSESSED");
   check("publication.exact_preservation",pub.status==="EXACT_BYTES_PUBLISHED_NO_SOURCE_ADOPTION"&&pub.repository==="taco-jpg/p196-algorithm"&&pub.all_original_bytes_preserved_in_published_zip===true);
   check("publication.fixed_policy",same(pub.policy,B.publication_policy));
   check("publication.no_issue_or_comment_writes",pub.issue_or_comment_writes===0);
   check("summary.status",summary.status==="EXACT_ORIGINAL_BYTES_PRESERVED"&&summary.source_dispositions==="NOT_ASSESSED");
   check("summary.original_identity",summary.native_run===B.original.native_run_id&&summary.native_job===B.original.native_job_id&&summary.artifact_id===B.original.artifact_id&&summary.artifact_bytes===B.original.artifact_bytes&&summary.artifact_sha256===B.original.artifact_sha256);
   check("summary.file_index",same(pin(summary.file_index),expected.file_index));
   check("summary.publication",same(summary.immutable_blob_publication.manifest,expected.publication));
   check("summary.post_counts",summary.immutable_blob_publication.confirmed_blob_posts===summary.immutable_blob_publication.attempted_blob_posts&&summary.immutable_blob_publication.confirmed_blob_posts===pub.confirmed_blob_posts_before_this_manifest+1);
   check("summary.file_counts",summary.original_files===ix.original_file_count&&summary.original_uncompressed_bytes===ix.original_uncompressed_bytes&&summary.immutable_blob_publication.published_file_count===pub.published_file_count&&summary.immutable_blob_publication.zip_only_file_count===pub.zip_only_file_count);
   check("summary.no_compiler_or_ref",summary.compiler_or_provider_invocations===0&&summary.repository_ref_writes===0&&summary.immutable_blob_publication.git_ref_updates===0&&summary.immutable_blob_publication.issue_or_comment_writes===0);
   if(findings.length)return held("HOLD_RECOVERY_CUSTODY_BINDING_MISMATCH",{stage:"custody_headers"});
   const plan=original61TextPlan(ix),byPath=new Map(ix.files.map(f=>[f.path,f]));
   check("text_plan.complete_primary",plan.missing_required_paths.length===0,plan.missing_required_paths);
   check("text_plan.total_bound",plan.total_text_bytes<=B.bounded_text.max_total_bytes,plan.total_text_bytes);
   check("text_plan.individual_bound",plan.records.every(f=>f.bytes<=B.bounded_text.max_single_text_bytes));
   check("index.source_indices",ix.files.filter(f=>/^originals\/source_\d+\//.test(f.path)).every(f=>{const m=f.path.match(/^originals\/source_(\d+)\//);return Number(m[1])<76&&String(Number(m[1]))===m[1];}));
   const missingText=plan.paths.filter(path=>!ctx.files?.[path]);
   check("text_plan.supplied",missingText.length===0,missingText);
   if(findings.length)return held("HOLD_INCOMPLETE_OR_OVERSIZED_TEXT_EVIDENCE",{plan,missing_text:missingText});
   for(const path of plan.paths){
     const item=ctx.files[path],exact=pin(byPath.get(path));
     if(!check("file.raw_present:"+path,typeof item.raw==="string"))continue;
     check("file.index_identity:"+path,same(item.identity,exact));
     check("file.full_raw_pin:"+path,same(H.textPin(item.raw),exact));
     const parsed=path.endsWith(".json")?JSON.parse(item.raw):undefined;
     if(parsed!==undefined&&"parsed"in item)check("file.parsed_equal_raw:"+path,same(item.parsed,parsed));
     normalized.files[path]={raw:item.raw,identity:exact,...(parsed===undefined?{}:{parsed})};
   }
   if(findings.length)return held("HOLD_ORIGINAL_TEXT_IDENTITY_MISMATCH",{plan});
   const json=path=>normalized.files[path].parsed;
   check("manifest.executed_identity",same(normalized.files["originals/RESTORE_MANIFEST.json"].identity,expected.manifest));
   const activation=json("metadata/recovery_activation.json"),artifact=json("metadata/original_artifact.json"),run=json("metadata/native_run.json"),job=json("metadata/native_job.json"),normalizedJob=json("metadata/native_job_normalized.json"),presence=json("ORIGINAL_RECORD_PRESENCE.json"),exported=json("EVIDENCE_EXPORT.json"),batch=json("originals/BATCH_RECEIPT.json");
   check("activation.exact_original",same(activation.original,B.original));
   check("activation.exact_script",same(activation.script_pin,B.recovery_script));
   check("activation.exact_workflow",same(activation.workflow_pin,B.recovery_workflow));
   check("activation.exact_root_and_recovered_values",normalized.root_recovery_activation.identity.git_blob===B.recovery_activation_git_blob&&same(activation,normalized.root_recovery_activation.parsed));
   check("activation.no_source_authority",activation.root_authorized_evidence_only===true&&activation.root_authorized_immutable_blobs===true&&activation.source_compilation_authorized===false&&same(activation.publication,B.publication_policy)&&activation.selector.kind==="publish_immutable");
   check("artifact.exact_identity",artifact.id===B.original.artifact_id&&artifact.name===B.original.artifact_name&&artifact.size_in_bytes===B.original.artifact_bytes&&artifact.digest==="sha256:"+B.original.artifact_sha256&&artifact.expired===false);
   check("artifact.exact_owner",artifact.workflow_run.id===B.original.native_run_id&&artifact.workflow_run.head_sha===B.original.native_head&&artifact.workflow_run.head_branch==="main"&&artifact.workflow_run.repository_id===run.repository.id&&artifact.workflow_run.head_repository_id===run.head_repository.id);
   check("job.normalized_exact_projection",same(normalizedJob,Object.fromEntries(["id","name","status","conclusion","run_id","logs_url","steps"].filter(k=>k in job).map(k=>[k,job[k]]))));
   check("export.original_identity",exported.schema==="p196.native-original-evidence-export.v1"&&exported.native_run_id===B.original.native_run_id&&exported.native_job_id===B.original.native_job_id&&exported.native_head===B.original.native_head&&exported.native_attempt===1&&exported.artifact_id===B.original.artifact_id&&same(exported.artifact,pub.whole_original_zip));
   check("export.complete_custody",exported.artifact_zip_downloaded===true&&exported.original_file_count===ix.original_file_count&&exported.original_uncompressed_bytes===ix.original_uncompressed_bytes);
   check("export.no_execution",exported.compiler_or_provider_invocations===0&&exported.repository_ref_writes===0&&exported.native_workflow_mutations===0&&exported.automatic_retry===false&&exported.source_dispositions==="NOT_ASSESSED");
   check("presence.original_scope",presence.schema==="P196_NATIVE61_ORIGINAL_RECORD_PRESENCE_V1"&&presence.native_run===B.original.native_run_id&&presence.original_file_count===ix.original_file_count&&presence.source_dispositions==="NOT_ASSESSED"&&presence.missing_records_are_not_zero_execution_evidence===true&&presence.original_batch_synthesized===false&&presence.compiler_or_provider_invocations_by_recovery===0);
   const familySuffix={consumption_markers:"SOURCE_CONSUMED.json",receipts:"RECEIPT.json",explicit_uninvoked_records:"UNINVOKED.json",installed_supplier_records:"INSTALLED_SUPPLIER.json",source_stdout:"STDOUT.txt",source_stderr:"STDERR.txt"};
   for(const [name,suffix] of Object.entries(familySuffix)){
     const paths=ix.files.filter(f=>/^originals\/source_\d+\//.test(f.path)&&f.path.split("/").length===3&&f.path.endsWith("/"+suffix)).map(f=>f.path).sort();
     check("presence.family:"+name,same(presence.paths[name],paths)&&presence.counts[name]===paths.length);
   }
   check("presence.exact_batch",presence.batch_paths.includes("originals/BATCH_RECEIPT.json"));
   check("batch.complete_shape",Array.isArray(batch.results)&&Array.isArray(batch.blocked)&&Array.isArray(batch.installed_new_suppliers)&&Array.isArray(batch.uninvoked));
   const reviewPins=expected.non_audit_stdout_reviews||[],reviewInputs=ctx.non_audit_stdout_reviews||[];
   check("warning_review.exact_inventory",reviewInputs.length===reviewPins.length&&new Set(reviewPins.map(p=>p.git_blob)).size===reviewPins.length);
   for(let i=0;i<reviewInputs.length;i++){
     const reviewed=verifiedJson("non_audit_stdout_review_"+i,reviewInputs[i],reviewPins[i]),r=reviewed.parsed;
     check("warning_review.scope:"+i,r.schema==="P196_NATIVE61_EXACT_NON_AUDIT_STDOUT_REVIEW_V1"&&(r.status==="ROOT_REVIEWED_EXACT_UNUSED_VARIABLE_WARNINGS"||(r.status==="ROOT_REVIEWED_EXACT_UNNECESSARY_SIMPA_WARNING"&&r.index===35&&same(r.source,{"git_blob":"a1bda73e00da7cdbe2c7895151064afa4d55c93a","bytes":9929,"sha256":"026e60a368264297f6b839e32b076735cf9290388f9518a8fb38c6f38fc495cf"})&&same(r.stdout,{"git_blob":"67a7d0971ac0605c358b111dec66687b3c902641","bytes":1375,"sha256":"8d39d3cf3052963ae50e5b79fc0d17d33c315d9b05874125272b01b581e343d0"})&&same(r.lines,["P196/W20ScalarT240/Terminal2ElevenNineLowEightFifteenReturnAlgebra.lean:96:2: warning: try 'simp' instead of 'simpa'","note: this linter can be disabled with `set_option linter.unnecessarySimpa false`"])))&&Number.isInteger(r.index)&&r.index>=0&&r.index<76&&same(r.source,sel.subjects[r.index].source)&&Array.isArray(r.lines)&&r.axiom_parser_or_expected_audits_changed===false);
     normalized.non_audit_stdout_reviews.push(r);
   }
   if(findings.length)return held("HOLD_ORIGINAL_BINDING_MISMATCH",{plan});
   const helper={...H,utf8ByteLength:raw=>unescape(encodeURIComponent(raw)).length};
   const result=reconcileOriginal61Complete(normalized,helper);
   return {...result,preparation_checks:checks,exact_input_pins:{...B.fixed_inputs,...expected},text_plan:plan,original_binary_reread_performed:false,immutable_custody_qualification:"Binary objects and the whole ZIP are bound to the reviewed copy-only publisher, its exact completed manifest/summary, and original receipt/index identities. This reconciliation neither fetches nor rereads their binary payloads."};
 }catch(error){
   findings.push({name:"complete_shape_or_evidence_check",pass:false,detail:String(error)});
   return held("HOLD_MALFORMED_OR_INCOMPLETE_EVIDENCE",{no_outcome_inference:true});
 }
}
