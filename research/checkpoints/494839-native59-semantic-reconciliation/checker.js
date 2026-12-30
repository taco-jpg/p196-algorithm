function reconcileOriginal59(ctx,H){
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
 check("publication.schema",pub.schema==="P196_NATIVE59_IMMUTABLE_EVIDENCE_PUBLICATION_V1");
 check("publication.exact_file_index",same(id(pub.complete_file_index),ctx.index.identity));
 check("publication.dispositions_unassessed",pub.source_dispositions==="NOT_ASSESSED");
 check("publication.original_batch_not_synthesized",pub.original_batch_synthesized===false);
 check("publication.zero_compilers",pub.compiler_or_provider_invocations===0);
 check("publication.zero_refs",pub.git_ref_updates===0);
 check("publication.no_auto_retry",pub.automatic_retry===false);
 check("publication.artifact",pub.artifact_id===18274729296);
 check("publication.zip_identity",same(id(pub.whole_original_zip),{git_blob:"af82a8d301664459cdd7c48c2560ee19e2c6c3ea",bytes:26059654,sha256:"c6a98fdbccac1ffebc34acb5a0f21076d2336056a4a38bc61bde5dc58038bc6c"}));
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
   check("text.published:"+path,!!pubByPath.get(path)&&same(id(pubByPath.get(path)),v.identity));
 }
 check("selection.count74",ss.length===74);
 check("selection.ordered_index",ss.every((s,i)=>s.index===i));
 check("selection.unique_sources",new Set(ss.map(s=>s.source.git_blob)).size===74);
 check("selection.unique_modules",new Set(ss.map(s=>s.module)).size===74);
 check("selection.audits414",ss.reduce((n,s)=>n+s.audits.length,0)===414);
 check("selection.manifest_subjects_exact",same(ss,m.subjects));
 check("selection.original_copy",same(id(byPath.get("originals/NATIVE59_FROZEN_SUBJECTS.json")||{}),ctx.selection.identity));
 check("selection.authorization_pin",same(a.selection_pin,ctx.selection.identity));
 check("selection.authorization_targets",same(a.targets,ss.map(s=>s.source.git_blob)));
 check("manifest.original_hash",a.manifest_sha256===get("originals/RESTORE_MANIFEST.json").identity.sha256);
 check("manifest.original_blob",get("originals/RESTORE_MANIFEST.json").identity.git_blob==="62ef711f2713692c6966ad946eaa184f42b60819");
 check("manifest.registry_exact",same(m.providers,registry));
 check("manifest.provider_count",m.provider_count===1022&&registry.length===1022);
 check("registry.unique_modules",new Set(registry.map(r=>r.module)).size===1022);
 check("registry.authorization_count",a.accepted_provider_count===1022);
 check("registry.no_provider_replay",a.accepted_provider_invocations===0&&b.accepted_provider_invocations===0&&restore.accepted_compiler_invocations===0&&restore.accepted_kernel_replays===0);
 check("ledger.original_copy",same(id(byPath.get("originals/CUMULATIVE_CONSUMPTION.json")||{}),ctx.ledger.identity));
 check("ledger.authorization_pin",same(a.current_cumulative_consumption,ctx.ledger.identity));
 check("ledger.count683",ledger.count===683&&ledger.consumed_source_ids.length===683&&new Set(ledger.consumed_source_ids).size===683&&a.cumulative_consumed_count===683);
 check("ledger.no_selected_reentry",ss.every(s=>!ledger.consumed_source_ids.includes(s.source.git_blob)));
 check("restore.status",restore.status==="EXACT_ACCEPTED_COPIES");
 check("restore.count",restore.objects.length===1022);
 const restored=new Map(restore.objects.map(r=>[r.module,r]));
 check("restore.unique_modules",restored.size===1022);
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
 const head="66f2aefce4885e0bd674a0f2b76a9b18b0fbd947",runId=52832473395,jobId=163545394901;
 check("metadata.run",run.id===runId&&run.head_sha===head&&run.run_attempt===1&&run.run_number===59&&run.workflow_id===472486473&&run.status==="completed"&&run.conclusion==="failure");
 check("metadata.job",job.id===jobId&&job.run_id===runId&&job.head_sha===head&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="failure");
 check("metadata.authorization",a.head===head&&String(a.run_id)===String(runId));
 check("metadata.publication",pub.native_run===runId&&pub.native_job===jobId&&pub.native_head===head);
 check("metadata.original_compiler_step_once",job.steps.filter(x=>x.name==="Restore exact providers and verify selected new sources").length===1);
 check("metadata.original_evidence_preserved",job.steps.some(x=>x.name==="Preserve original receipts, full logs, exact sources, and candidate objects"&&x.conclusion==="success"));
 check("batch.count74",b.selected_source_count===74);
 check("batch.automatic_reentry_false",b.automatic_reentry_allowed===false);
 const resultMap=new Map(b.results.map(r=>[r.module,r])),blockedMap=new Map(b.blocked.map(r=>[r.module,r])),installedMap=new Map(b.installed_new_suppliers.map(r=>[r.module,r]));
 check("batch.unique_results",resultMap.size===b.results.length);
 check("batch.unique_blocked",blockedMap.size===b.blocked.length);
 check("batch.unique_installed",installedMap.size===b.installed_new_suppliers.length);
 check("batch.complete_partition",resultMap.size+blockedMap.size===74&&ss.every(s=>resultMap.has(s.module)!==blockedMap.has(s.module)));
 check("batch.ordered_results",same(b.results.map(r=>r.module),ss.filter(s=>resultMap.has(s.module)).map(s=>s.module)));
 check("batch.ordered_blocked",same(b.blocked.map(r=>r.module),ss.filter(s=>blockedMap.has(s.module)).map(s=>s.module)));
 check("batch.raw_uninvoked",same(b.uninvoked,b.blocked.map(r=>r.source.git_blob)));
 const available=new Set([...registry.map(r=>r.module),"Std","Lean"]),consumed=[],allowedAxioms=new Set(["propext","Classical.choice","Quot.sound"]);
 let totalAudits=0,pass=0,reject=0,uninvoked=0;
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
   const command=["/home/runner/work/_temp/native311-runtime-52832473395/lean-4.19.0-linux/bin/lean","-j","1","-o",output,s.relative_source];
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
     let allowedResidual=true;
     if(residual.length){const esc=s.relative_source.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"),warning=new RegExp("^"+esc+":\\d+:\\d+: warning: unused variable `[^`]+`$");allowedResidual=i===40&&residual.length===8&&residual.every((x,j)=>j%2===0?warning.test(x):x==="note: this linter can be disabled with `set_option linter.unusedVariables false`")}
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
     reject++;check("rejected.status_exit:"+i,receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.adoptable_object===false);
     check("rejected.no_object:"+i,!receipt.candidate_object&&!installedMap.has(s.module)&&!sourceFiles.some(x=>x.path.endsWith(".olean")));
     check("rejected.exact_files:"+i,sourceFiles.length===5&&Object.keys(evidence).every(x=>["RECEIPT.json","SOURCE.lean.txt","SOURCE_CONSUMED.json","STDERR.txt","STDOUT.txt"].includes(x)));
     rows.push({index:i,module:s.module,source:s.source,classification:"CONSUMED_COMPLETE_REJECTED",raw_status:"REJECTED",files:evidence,invocations:1,exit_code:receipt.exit_code,stderr_text:stderr.raw});
   }
 }
 check("summary.exact_invocations",consumed.length===25&&new Set(consumed).size===25);
 check("summary.16_9_49",pass===16&&reject===9&&uninvoked===49);
 check("summary.85_clean_audits",totalAudits===85);
 check("summary.installed16",installedMap.size===pass);
 check("summary.1038_proposal",registry.length+proposal.length===1038);
 const projectedConsumption=[...ledger.consumed_source_ids,...consumed];
 check("summary.native_basis708",projectedConsumption.length===708&&new Set(projectedConsumption).size===708);
 const next=ctx.next8.parsed.dependency_overlay.pending_native59.map(p=>{
   const row=rows.find(x=>x.module===p.module),source=p.source;
   check("next38.source:"+p.module,!!row&&same(row.source,source),{expected:source,actual:row?.source});
   return {...p,original59_index:row?.index,original59_classification:row?.classification,original59_files:row?.files,missing_modules:row?.missing_modules||[],current_qualification:row?.raw_status==="PASS"?"QUALIFIED_PASS_ROOT_ADOPTION_PENDING":row?.raw_status==="REJECTED"?"CONSUMED_REJECTED":"EXPLICIT_UNINVOKED"};
 });
 check("next38.count",next.length===38);
 const nextCounts=Object.fromEntries(["QUALIFIED_PASS_ROOT_ADOPTION_PENDING","CONSUMED_REJECTED","EXPLICIT_UNINVOKED"].map(k=>[k,next.filter(x=>x.current_qualification===k).length]));
 check("next38.8_5_25",nextCounts.QUALIFIED_PASS_ROOT_ADOPTION_PENDING===8&&nextCounts.CONSUMED_REJECTED===5&&nextCounts.EXPLICIT_UNINVOKED===25);
 return {schema:"P196_ORIGINAL59_INDEPENDENT_RECEIPT_RECONCILIATION_V1",status:findings.length?"OPEN_FINDINGS":"CLOSED_STATIC_EVIDENCE_QUALIFICATION_NO_ADOPTION",checks,findings,summary:{selected:74,expected_audits:414,invoked:consumed.length,pass,rejected:reject,uninvoked,clean_pass_audits:totalAudits,unknown:rows.length===74?0:74-rows.length,accepted_baseline:1022,proposed_accepted:1022+proposal.length,native_consumption_baseline:683,native_consumption_proposed:projectedConsumption.length},rows,proposed_provider_additions:proposal,consumed_source_additions:consumed,next38:next,next38_counts:nextCounts,binary_qualification:binaryQualification,execution_qualification:"Only this independent JavaScript text/JSON/hash checker was run. No original or reviewed Lean, controller, helper, classifier, provider, or source was executed. No log/archive/object fetch or ref action."};
}
