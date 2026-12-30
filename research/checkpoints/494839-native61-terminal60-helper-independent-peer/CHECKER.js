function verifyTerminal60Helper(I,P) {
 const checks=[],eq=(n,a,b)=>checks.push({name:n,pass:P.equal(a,b)}),ok=(n,b)=>checks.push({name:n,pass:!!b});
 const H=I.helper.raw,A=I.api.parsed,F=I.interface.parsed,D=I.inverse.parsed,B=I.bindings.parsed;
 const R=I.record.parsed,AD=I.adoption.parsed,OR=I.oldRegistry.parsed,NR=I.registry.parsed,OL=I.oldLedger.parsed,NL=I.ledger.parsed,M=I.manifest.parsed,BA=I.batch.parsed,FI=I.fileIndex.parsed;
 const strip=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 for(const [k,v] of Object.entries(I)) if(v&&typeof v.raw==="string"&&v.identity)eq("identity."+k,P.textPin(v.raw),v.identity);
 eq("api.helper",H,A.full_helper_source);eq("inverse.new",H,D.full_current_source);eq("inverse.old",A.full_parent_function,D.full_parent_source);
 eq("inverse.new_pin",P.textPin(H),D.current_function);eq("inverse.old_pin",P.textPin(D.full_parent_source),D.parent_function);
 eq("inverse.count",D.operations.length,233);
 let f=D.full_parent_source;
 D.operations.forEach((o,n)=>{eq("forward.span."+n,f.slice(o.offset_utf16,o.offset_utf16+o.before.length),o.before);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length)});
 eq("forward.complete",f,H);
 let r=H;
 D.operations.slice().reverse().forEach((o,n)=>{eq("reverse.span."+n,r.slice(o.offset_utf16,o.offset_utf16+o.after.length),o.after);r=r.slice(0,o.offset_utf16)+o.before+r.slice(o.offset_utf16+o.after.length)});
 eq("reverse.complete",r,D.full_parent_source);
 ok("parent.literal_old_function",I.parentController.raw.includes(D.full_parent_source));ok("parent.new_function_absent",!I.parentController.raw.includes("\ndef original60_terminal_evidence_guard("));
 for(const [k,p] of [["helper",I.helper],["inverse",I.inverse],["bindings",I.bindings]])eq("interface."+k,F[k],p.identity);
 eq("interface.parent",F.parent_controller,I.parentController.identity);
 const used=[...new Set(H.match(/\bNATIVE\d+_[A-Z][A-Z0-9_]*\b/g))].sort();
 eq("globals.declared",used,F.required_globals.slice().sort());eq("globals.count",used.length,43);
 eq("globals.bound_partition",Object.keys(B).concat(Object.keys(F.inherited_globals)).sort(),used);
 for(const[n,v]of Object.entries(F.inherited_globals)){ok("inherited.literal."+n,I.parentController.raw.split("\n").some(l=>l===n+"="+v.literal||l===n+" = "+v.literal));eq("inherited.value."+n,JSON.parse(v.literal),v.value)}
 const V={...Object.fromEntries(Object.entries(F.inherited_globals).map(([n,v])=>[n,v.value])),...B};
 eq("future.empty",V.NATIVE61_TARGETS,[]);eq("history.edits",F.historical_function_edits,0);eq("helper.not_executed",F.execution_performed,false);
 const C={selected:72,pass:15,rejected:7,timeout:0,uninvoked:50,consumed:22,unknown:0,clean_audits:100,accepted_before:1038,proposed_accepted_after:1053,consumed_before:710,proposed_consumed_after:732,new_object_bytes:29460216};
 eq("record.counts",R.counts,C);eq("adoption.counts",AD.counts,C);
 eq("record.schema",R.schema,"P196_NATIVE60_COMPLETE_ORIGINAL_PROPOSAL_V1");eq("record.status",R.status,"COMPLETE_ORIGINAL60_ROOT_ADOPTED");
 eq("adoption.schema",AD.schema,"P196_NATIVE60_ADOPTION_PROPOSAL_V1");eq("adoption.status",AD.status,"ROOT_ADOPTED_15_EXACT_ORIGINAL60_PASS_OBJECTS");
 const bindings={manifest:"NATIVE60_ORIGINAL_MANIFEST_PIN",selection:"NATIVE60_SELECTION_PIN",baseline_accepted_registry:"NATIVE60_REGISTRY_PIN",baseline_consumption:"NATIVE60_CUMULATIVE_PIN",canonical_previous_record:"NATIVE59_RECORD_PIN",verification:"NATIVE60_RECONCILIATION_PIN",complete_result:"NATIVE60_COMPLETE_RESULT_PIN",source_evidence:"NATIVE60_SOURCE_EVIDENCE_PIN",accepted_registry_after:"NATIVE61_REGISTRY_PIN",consumption_after:"NATIVE61_CUMULATIVE_PIN",physical_evidence_commit:"NATIVE60_EVIDENCE_COMMIT",evidence_root:"NATIVE60_EVIDENCE_ROOT",original_run:"NATIVE60_ORIGINAL_RUN",original_job:"NATIVE60_ORIGINAL_JOB",original_head:"NATIVE60_ORIGINAL_HEAD"};
 for(const[k,g]of Object.entries(bindings))eq("record.binding."+k,R[k],V[g]);
 eq("record.authorized",R.adoption_authorized,true);eq("record.root_gate",R.root_adoption_required,false);eq("record.source_count",R.source_invocations,22);eq("record.provider_count",R.provider_source_invocations,0);eq("record.attempt",R.attempt,1);eq("record.open",R.p196,"OPEN");
 eq("manifest.pin",I.manifest.identity,V.NATIVE60_ORIGINAL_MANIFEST_PIN);eq("manifest.providers",M.providers,OR);eq("manifest.provider_count",M.provider_count,1038);
 eq("manifest.source_ids",M.subjects.map(x=>x.source.git_blob),V.NATIVE60_TARGETS);eq("manifest.selection",M.subjects,I.selection.parsed.subjects);eq("manifest.count",M.subjects.length,72);
 eq("manifest.audits",M.subjects.reduce((s,x)=>s+x.audits.length,0),449);eq("manifest.limits",M.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200});
 eq("sdk.names",I.sdk.parsed.modules.map(x=>x.module),["Std","Lean"]);eq("sdk.runtime",I.sdk.parsed.runtime_archive,M.runtime.archive);eq("sdk.executable",I.sdk.parsed.executable,M.runtime.executable);eq("sdk.entry",I.sdk.parsed.compiler_invocations,0);eq("sdk.replay",I.sdk.parsed.kernel_replays,0);
 ok("sdk.literal",I.parentController.raw.includes('OFFICIAL_SDK_MODULES=("Std","Lean")'));
 ok("audits.strict_order",I.auditFunction.includes('[r["declaration"] for r in rows]==expected'));ok("audits.standard",I.auditFunction.includes('{"propext","Classical.choice","Quot.sound"}'));ok("audits.no_sorry",I.auditFunction.includes('"sorryAx" not in text'));
 const files=new Map(FI.files.map(x=>[x.path,x])),original=FI.files.filter(x=>x.path.startsWith("originals/"));
 eq("index.count",FI.file_count,1428);eq("index.unique",files.size,1428);eq("index.original_count",original.length,1420);eq("index.original_bytes",original.reduce((s,x)=>s+x.bytes,0),122480663);
 for(const x of FI.files)ok("path.safe."+x.path,!!x.path&&!x.path.startsWith("/")&&!x.path.includes("\\")&&![...x.path].some(c=>c.charCodeAt(0)<32)&&x.path.split("/").every(p=>p&&p!=="."&&p!==".."&&!p.includes(":")&&p.toLowerCase()!==".git"));
 const PUB=I.publication.parsed,placements=PUB.published_files.concat(PUB.zip_only_files);
 eq("publication.index",PUB.complete_file_index,I.fileIndex.identity);eq("publication.zip",PUB.whole_original_zip,R.artifact.whole_zip);eq("publication.status",PUB.status,"EXACT_BYTES_PUBLISHED_NO_SOURCE_ADOPTION");
 for(const k of["compiler_or_provider_invocations","git_ref_updates","issue_or_comment_writes"])eq("publication.zero."+k,PUB[k],0);
 eq("publication.no_synthesis",PUB.original_batch_synthesized,false);eq("publication.no_retry",PUB.automatic_retry,false);eq("publication.published",PUB.published_files.length,440);eq("publication.zip_only",PUB.zip_only_files.length,989);eq("publication.unique",new Set(placements.map(x=>x.path)).size,1429);
 for(const x of placements)eq("publication.pin."+x.path,strip(x),x.path==="FILE_INDEX.json"?I.fileIndex.identity:strip(files.get(x.path)||{}));
 eq("restore.exact",I.restore.parsed,{status:"EXACT_ACCEPTED_COPIES",accepted_compiler_invocations:0,accepted_kernel_replays:0,objects:OR.map(x=>({module:x.module,source:x.source,object:x.object,mode:"0444",provider:x.provider.kind}))});
 const authExpected={owner:"/root",targets:V.NATIVE60_TARGETS,head:V.NATIVE60_ORIGINAL_HEAD,plan_parent:V.NATIVE60_ORIGINAL_STAGE,run_id:String(V.NATIVE60_ORIGINAL_RUN),manifest_sha256:I.manifest.identity.sha256,selection_pin:V.NATIVE60_SELECTION_PIN,continuation_pin:V.NATIVE60_CONTINUATION_PIN,accepted_provider_count:1038,cumulative_consumed_count:710,accepted_provider_invocations:0,previous_original_run:V.NATIVE59_ORIGINAL_RUN,previous_original_job:V.NATIVE59_ORIGINAL_JOB,native59_record:V.NATIVE59_RECORD_PIN,native59_adoption:V.NATIVE60_ADOPTION_PIN,current_cumulative_consumption:V.NATIVE60_CUMULATIVE_PIN};
 for(const[k,v]of Object.entries(authExpected))eq("authorization."+k,I.authorization.parsed[k],v);
 eq("observation.controller",I.observation.parsed.controller,V.NATIVE60_ORIGINAL_CONTROLLER_PIN);eq("observation.manifest",I.observation.parsed.manifest_sha256,I.manifest.identity.sha256);
 const RUN=I.run.parsed,JOB=I.job.parsed,ART=I.artifact.parsed;
 for(const[k,v]of Object.entries({id:V.NATIVE60_ORIGINAL_RUN,run_number:60,run_attempt:1,head_sha:V.NATIVE60_ORIGINAL_HEAD,head_branch:"main",event:"push",workflow_id:472486473,status:"completed",conclusion:"failure",path:".github/workflows/research-494839-native311-once.yml"}))eq("run."+k,RUN[k],v);
 for(const[k,v]of Object.entries({id:V.NATIVE60_ORIGINAL_JOB,run_id:V.NATIVE60_ORIGINAL_RUN,name:"originals",status:"completed",conclusion:"failure",head_sha:V.NATIVE60_ORIGINAL_HEAD,run_attempt:1}))eq("job."+k,JOB[k],v);
 eq("job.normalized",I.normalizedJob.parsed,Object.fromEntries(["id","name","status","conclusion","run_id","steps"].map(k=>[k,JOB[k]])));
 eq("terminal.raw_pins",R.terminal,{run:I.run.identity,job:I.job.identity,run_conclusion:"failure",job_conclusion:"failure"});
 for(const[k,v]of Object.entries({id:V.NATIVE60_ORIGINAL_ARTIFACT_ID,size_in_bytes:V.NATIVE60_ORIGINAL_ARTIFACT_BYTES,digest:"sha256:"+V.NATIVE60_ORIGINAL_ARTIFACT_SHA256,name:"p196-494839-native311-"+V.NATIVE60_ORIGINAL_RUN+"-1"}))eq("artifact."+k,ART[k],v);
 eq("artifact.run",ART.workflow_run.id,V.NATIVE60_ORIGINAL_RUN);eq("artifact.head",ART.workflow_run.head_sha,V.NATIVE60_ORIGINAL_HEAD);
 eq("activation.full_dictionary",I.originalActivation.parsed,I.recoveredActivation.parsed);ok("activation.two_serializations",I.originalActivation.raw!==I.recoveredActivation.raw);
 eq("activation.original_pin",I.originalActivation.identity,V.NATIVE60_ROOT_RECOVERY_ACTIVATION_PIN);eq("activation.recovered_pin",I.recoveredActivation.identity,V.NATIVE60_ORIGINAL_INPUTS["metadata/recovery_activation.json"]);eq("activation.relation",I.activationRelation.parsed.complete_parsed_dictionaries_identical,true);
 const available=new Set(OR.map(x=>x.module).concat(["Std","Lean"])),results=new Map(BA.results.map(x=>[x.source.git_blob,x])),blocks=new Map(BA.blocked.map(x=>[x.source.git_blob,x])),installed=new Map(BA.installed_new_suppliers.map(x=>[x.source.git_blob,x]));
 const consumed=[],passed=[],rejected=[],blocked=[];
 for(const row of R.dispositions){
  const t=M.subjects[row.index],p="originals/source_"+row.index+"/",tag="subject."+row.index+".";
  eq(tag+"module",row.module,t.module);eq(tag+"source",row.source,t.source);
  eq(tag+"files",row.files,Object.fromEntries(FI.files.filter(x=>x.path.startsWith(p)).map(x=>[x.path.slice(p.length),strip(x)])));
  const missing=t.imports.filter(x=>!available.has(x));
  if(row.classification==="EXPLICIT_UNINVOKED"){
   eq(tag+"blocked",blocks.get(row.source.git_blob),{status:"UNINVOKED_MISSING_ACCEPTED_SUPPLIER",module:t.module,source:t.source,missing_modules:missing,original_invocations:0});
   eq(tag+"missing",row.missing_modules,missing);ok(tag+"nonempty_missing",missing.length>0);eq(tag+"only_file",Object.keys(row.files),["UNINVOKED.json"]);eq(tag+"invocations",row.invocations,0);eq(tag+"reentry",row.source_reentry_allowed,false);blocked.push(row);continue;
  }
  const q=results.get(row.source.git_blob);ok(tag+"result_exists",!!q);if(!q)continue;consumed.push(row.source.git_blob);
  eq(tag+"dependencies",missing,[]);eq(tag+"classification",row.classification,"CONSUMED_COMPLETE_"+q.status);eq(tag+"receipt",row.receipt,row.files["RECEIPT.json"]);eq(tag+"source_file",row.files["SOURCE.lean.txt"],t.source);
  for(const s of["stdout","stderr"])eq(tag+s,q[s],{bytes:row.files[s.toUpperCase()+".txt"].bytes,sha256:row.files[s.toUpperCase()+".txt"].sha256});
  eq(tag+"limits",q.limits,M.limits);eq(tag+"once",q.original_invocations,1);eq(tag+"providers",q.accepted_provider_invocations,0);eq(tag+"status",row.raw_status,q.status);eq(tag+"exit",row.exit_code,q.exit_code);eq(tag+"elapsed",row.elapsed_seconds,q.elapsed_seconds);eq(tag+"no_reentry",row.source_reentry_allowed,false);
  if(q.status==="PASS"){
   eq(tag+"zero_exit",q.exit_code,0);eq(tag+"adoptable",q.adoptable_object,true);eq(tag+"object",row.object,q.candidate_object);eq(tag+"audits",row.ordered_audits,q.printed_axioms);eq(tag+"audit_names",q.printed_axioms.map(x=>x.declaration),t.audits);ok(tag+"standard_axioms",q.printed_axioms.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));eq(tag+"empty_stderr",q.stderr,{bytes:0,sha256:"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"});eq(tag+"installed",installed.get(row.source.git_blob),{module:t.module,source:t.source,object:q.candidate_object,audits:q.printed_axioms,mode:"0444",accepted_provider_invocations:0});available.add(t.module);passed.push({row,t,q});
  }else{
   eq(tag+"not_adoptable",q.adoptable_object,false);ok(tag+"no_install",!installed.has(row.source.git_blob)&&!("INSTALLED_SUPPLIER.json"in row.files));eq(tag+"candidate_preserved",row.candidate_object_preserved_unadopted,q.candidate_object??null);eq(tag+"audit_error",row.audit_error,q.audit_error??null);rejected.push(row);
  }
 }
 eq("outcome.counts",[R.dispositions.length,consumed.length,passed.length,rejected.length,blocked.length],[72,22,15,7,50]);eq("outcome.clean_audits",passed.reduce((s,x)=>s+x.q.printed_axioms.length,0),100);
 eq("batch.block_order",BA.blocked.map(x=>x.source.git_blob),blocked.map(x=>x.source.git_blob));eq("batch.results_order",BA.results.map(x=>x.source.git_blob),consumed);eq("batch.uninvoked",BA.uninvoked,blocked.map(x=>x.source.git_blob));eq("batch.no_retry",BA.automatic_reentry_allowed,false);eq("batch.zero_providers",BA.accepted_provider_invocations,0);
 eq("pass.indices",passed.map(x=>x.row.index),[0,1,4,5,6,7,8,12,13,15,16,17,36,43,62]);
 const pattern=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs;
 for(const W of I.warnings.map(x=>x.parsed)){
  const t=M.subjects[W.index],row=R.dispositions[W.index],tag="warning."+W.index+".";
  eq(tag+"whole_stream",P.textPin(W.full_stdout),W.stdout);eq(tag+"indexed_stream",W.stdout,row.files["STDOUT.txt"]);eq(tag+"source",W.source,t.source);eq(tag+"receipt_pin",W.receipt,row.files["RECEIPT.json"]);eq(tag+"marker",W.original_marker,row.files["SOURCE_CONSUMED.json"]);eq(tag+"whole_receipt",W.exact_receipt,results.get(t.source.git_blob));eq(tag+"unchanged_parser",W.axiom_parser_or_expected_audits_changed,false);eq(tag+"status",W.status,"ROOT_REVIEWED_EXACT_UNUSED_VARIABLE_WARNINGS");
  eq(tag+"audit_order",[...W.full_stdout.matchAll(pattern)].map(x=>x[1]),t.audits);
  const residual=W.full_stdout.replace(pattern,"").split("\n").map(x=>x.trim()).filter(Boolean);eq(tag+"exact_lines",residual,W.lines);
  const escaped=t.relative_source.replace(/[.*+?^$()|[\]\\]/g,"\\$&"),re=new RegExp("^"+escaped+":\\d+:\\d+: warning: unused variable `[A-Za-z_][A-Za-z_0-9]*`$");
  ok(tag+"only_unused_pairs",residual.length>0&&residual.length%2===0&&residual.every((s,j)=>j%2?s==="note: this linter can be disabled with `set_option linter.unusedVariables false`":re.test(s)));
 }
 eq("warning.indices",I.warnings.map(x=>x.parsed.index),[15,16]);
 const EA=passed.map(({row,t,q})=>({index:row.index,module:t.module,source:t.source,imports:t.imports,object:q.candidate_object,receipt:row.files["RECEIPT.json"],consumption_marker:row.files["SOURCE_CONSUMED.json"],stdout:row.files["STDOUT.txt"],stderr:row.files["STDERR.txt"],installed_supplier:row.files["INSTALLED_SUPPLIER.json"],audits:q.printed_axioms,exit_code:q.exit_code,elapsed_seconds:q.elapsed_seconds,original_invocations:1,accepted_provider_invocations:0,provider_record:{module:t.module,source:t.source,imports:t.imports,object:q.candidate_object,destination:t.module.replaceAll(".","/")+".olean",provider:{kind:"direct_authenticated_git_blob",object_blob:q.candidate_object,receipt:row.files["RECEIPT.json"],receipt_mode:"native",adoptable_object_required:true,original_run:V.NATIVE60_ORIGINAL_RUN,original_job:V.NATIVE60_ORIGINAL_JOB}}}));
 EA.forEach((x,n)=>eq("adoption.rich_row."+x.index,AD.adoptions[n],x));eq("adoption.count",AD.adoptions.length,15);eq("registry.ordered_rows",NR,OR.concat(EA.map(x=>x.provider_record)));eq("registry.count",NR.length,1053);eq("registry.unique",new Set(NR.map(x=>x.module)).size,1053);
 eq("adoption.new_objects",R.new_objects,passed.map(({row,t,q})=>({index:row.index,module:t.module,source:t.source,object:q.candidate_object,receipt:row.receipt})));
 eq("adoption.object_bytes",AD.provider_raw_bytes,{prior:OR.reduce((s,x)=>s+x.object.bytes,0),added:EA.reduce((s,x)=>s+x.object.bytes,0),after:NR.reduce((s,x)=>s+x.object.bytes,0)});eq("adoption.exact_bytes",AD.provider_raw_bytes,{prior:668678032,added:29460216,after:698138248});
 eq("adoption.consumed",AD.consumed_source_additions,consumed);eq("adoption.blocked",AD.explicit_uninvoked_sources,blocked.map(x=>({index:x.index,module:x.module,source:x.source,missing_modules:x.missing_modules,record:x.files["UNINVOKED.json"]})));
 eq("root.review",AD.root_review,R.root_review);eq("root.checks_pin",R.root_review.checks,I.rootChecks.identity);eq("root.checks_count",I.rootChecks.parsed.checks.length,370);ok("root.all_checks",I.rootChecks.parsed.checks.every(x=>x.pass===true));eq("root.no_invocations",I.rootChecks.parsed.source_or_provider_invocations,0);
 eq("reconciliation.counts",I.reconciliation.parsed.counts,{selected:72,expected_audits:449,invoked:22,pass:15,rejected:7,timeout:0,uninvoked:50,clean_pass_audits:100,unknown:0,accepted_baseline:1038,proposed_accepted:1053,global_consumption_baseline:710,proposed_consumption:732});eq("reconciliation.historical_status",I.reconciliation.parsed.status,"CLOSED_EXACT_ORIGINAL_EVIDENCE_ROOT_ADOPTION_PENDING");
 eq("ledger.full_ordered",NL,{schema:"P196_ROOT494839_CONSUMED_SOURCES_V1",status:"ROOT_ADOPTED_CUMULATIVE_CONSUMPTION_AFTER_ORIGINAL60",count:732,consumed_source_ids:OL.consumed_source_ids.concat(consumed),basis:V.NATIVE60_CUMULATIVE_PIN,original60:{original_run:V.NATIVE60_ORIGINAL_RUN,original_job:V.NATIVE60_ORIGINAL_JOB,head:V.NATIVE60_ORIGINAL_HEAD,added:22,explicit_uninvoked:50,unknown:0},automatic_reentry_allowed:false});
 eq("ledger.unique",new Set(NL.consumed_source_ids).size,732);ok("ledger.no_reentry",consumed.every(x=>!OL.consumed_source_ids.includes(x)));ok("ledger.blocked_not_added",blocked.every(x=>!consumed.includes(x.source.git_blob)));ok("ledger.stock3",OL.consumed_source_ids.includes("35ab02b75ea18b46ba0f939174518c887eaa3151"));ok("ledger.stock4",OL.consumed_source_ids.includes("ca6c3b8753b26d0509ce14e23103ba21fa4f18c2"));
 [
  'require(not stopped and observed=={blocked_path} and missing,','require(not stopped and not missing and source_path in observed and blocked_path not in observed,',
  'marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and marker["target"]==target','marker["limits"]==previous["limits"] and marker["reentry_allowed"] is False','marker["unknown_outcome_requires_preservation"] is True','len(marker["command"])==6','marker["command"][1:4]==["-j","1","-o"]','marker["command"][-1]==target["relative_source"]',
  'result["original_invocations"]==1 and result["accepted_provider_invocations"]==0','require({stdout_path,stderr_path}<=observed,','result["exit_code"]==0 and result["adoptable_object"] is True','audits(stdout_text,target["audits"])==result["printed_axioms"]','require(stderr==b"" and','set(warning_reviews)=={15,16}','require(not residual,','result["adoptable_object"] is False and installed_path not in observed','not unknown and not stopped and actual_counts["unreached_count"]==0',
  'batch=={"results":complete,"selected_source_count":72,','0<len(entries)<=10000','0<=entry.file_size<=128*1024*1024','total<=1024*1024*1024','members==original_paths and total==index["original_uncompressed_bytes"]','registry==registry1038+[row["provider_record"] for row in expected_adoptions]','not set(NATIVE61_TARGETS)&consumed','not set(NATIVE61_TARGETS)&{row["source"]["git_blob"] for row in registry}'
 ].forEach((s,n)=>ok("critical_clause."+n,H.includes(s)));
 return {schema:"P196_NATIVE61_TERMINAL60_INDEPENDENT_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"CLOSED_STATIC_SOURCE_SCHEMA":"FINDINGS_REQUIRE_REVIEW",checks_count:checks.length,findings:checks.filter(x=>!x.pass),checks,scope:"Independent JavaScript text, exact inverse, immutable JSON and projected field comparisons. The reviewed helper/controller was not evaluated; no archive, binary object, source compiler or provider execution.",helper_execution:false,source_provider_invocations:0,archive_reads:0,binary_object_reads:0};
}
