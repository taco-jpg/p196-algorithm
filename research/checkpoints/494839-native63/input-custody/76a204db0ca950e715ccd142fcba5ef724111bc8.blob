/* Independent immutable-text/JSON comparisons only. Input maps names to {raw,pin,object}; H supplies textPin and deep equal. No original helper, controller, Lean, provider, archive or binary is invoked. */
function terminal61IndependentPeer(input,H){
function helperContext(input,H){
 const E=n=>input[n],O=n=>E(n).object;
 const out=[],ck=(name,pass)=>out.push({name,pass:!!pass}),eq=(name,a,b)=>ck(name,H.equal(a,b));
 const G=O("n62_terminal61_interface").required_globals,S=E("n62_terminal61_source").raw,V=O("n62_terminal61_inverse"),A=O("n62_terminal61_api");
 const R=O("canonical61"),D=O("adoption61"),M=O("n62_original_manifest"),F=O("n62_file_index"),P=O("n62_publication"),B=O("n62_original_batch");
 const R0=O("registry"),R1=O("current1073"),L0=O("ledger"),L1=O("current756");
 const pin=r=>({git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256});
 return {E,O,H,out,ck,eq,G,S,V,A,R,D,M,F,P,B,R0,R1,L0,L1,pin};
}
const parts=[
function structural(c){
 const {E,O,H,out,ck,eq,G,S,V,A}=c;
 eq("api.whole_current_source",A.whole_current_source,S);
 eq("api.whole_parent_source",A.whole_parent_source,V.whole_parent);
 eq("inverse.whole_current",V.whole_current,S);
 eq("inverse.parent_pin",H.textPin(V.whole_parent),V.parent);
 eq("inverse.current_pin",H.textPin(S),V.current);
 eq("inverse.edit_count",V.operations.length,294);
 let raw=V.whole_parent;
 for(let i=0;i<V.operations.length;i++){const o=V.operations[i];eq("inverse.forward."+i,raw.slice(o.offset_utf16,o.offset_utf16+o.before.length),o.before);raw=raw.slice(0,o.offset_utf16)+o.after+raw.slice(o.offset_utf16+o.before.length);}
 eq("inverse.forward_whole",raw,S);
 for(let i=V.operations.length-1;i>=0;i--){const o=V.operations[i];eq("inverse.reverse."+i,raw.slice(o.offset_utf16,o.offset_utf16+o.after.length),o.after);raw=raw.slice(0,o.offset_utf16)+o.before+raw.slice(o.offset_utf16+o.after.length);}
 eq("inverse.reverse_whole",raw,V.whole_parent);
 eq("inverse.parent_controller_unmodified",V.historical_controller_modified,false);
 const parent=E("n62_parent_controller"),defs=[...parent.raw.matchAll(/^def\s+([A-Za-z_]\w*)\(/gm)];
 eq("historical_functions.count",defs.length,168);
 eq("historical_functions.unique",new Set(defs.map(x=>x[1])).size,168);
 ck("historical_helper.exact_in_parent",parent.raw.includes(V.whole_parent));
 ck("new_helper.absent_from_parent",!defs.some(x=>x[1]==="original61_terminal_evidence_guard"));
 for(const d of A.inherited_function_contracts){eq("contract.controller."+d.name,d.source_controller,parent.pin);eq("contract.span."+d.name,parent.raw.slice(d.offset_utf16,d.offset_utf16+d.whole_body.length),d.whole_body);eq("contract.identity."+d.name,H.textPin(d.whole_body),d.embedded_span);}
 const intf=O("n62_terminal61_interface");
 eq("globals.union",G,{...intf.inherited_globals,...intf.new_globals});
 eq("globals.inherited_count",Object.keys(intf.inherited_globals).length,9);
 eq("globals.new_count",Object.keys(intf.new_globals).length,37);
 for(const [name,value] of Object.entries(intf.inherited_globals)){const m=parent.raw.match(new RegExp("^"+name+"\\s*=\\s*(.*)$","m"));ck("global.present."+name,!!m);if(m)eq("global.literal."+name,JSON.parse(m[1]),value);}
 eq("globals.source_coverage",[...new Set(S.match(/\bNATIVE\d+_[A-Z0-9_]+\b/g))].sort(),Object.keys(G).sort());
 eq("future_targets.empty",G.NATIVE62_TARGETS,[]);
 eq("limits",intf.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 ck("source.no_process_invocation",!/subprocess|Popen|os\.system|exec\(|eval\(/.test(S));
 const guards=['marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY"','marker["reentry_allowed"] is False','marker["unknown_outcome_requires_preservation"] is True','not unknown and not stopped','observed=={blocked_path} and missing','audits(stdout_text,target["audits"])==result["printed_axioms"]','require(not residual','not set(NATIVE62_TARGETS)&consumed','not set(NATIVE62_TARGETS)&{row["source"]["git_blob"] for row in registry}','require(members==original_paths and total==index["original_uncompressed_bytes"]'];
 guards.forEach((g,i)=>ck("retained_gate."+i,S.includes(g)));
 eq("source.output_files",[...S.matchAll(/\(OUT\/"([^"]+)"\)\.write_bytes/g)].map(m=>m[1]),["PREVIOUS_NATIVE61_RECORD.json","PREVIOUS_NATIVE61_FILE_INDEX.json","PREVIOUS_NATIVE61_CONTROLLER.py","PREVIOUS_NATIVE61_MANIFEST.json","PREVIOUS_NATIVE61_ORIGINAL_BATCH.json","PREVIOUS_NATIVE61_ADOPTION.json","CUMULATIVE_CONSUMPTION.json"]);
 return out;
},
function canonicalAndMetadata(c){
 const {E,O,out,ck,eq,G,M,R,D,R0}=c;
 const counts={selected:76,pass:20,rejected:4,timeout:0,uninvoked:52,consumed:24,unknown:0,clean_audits:152,accepted_before:1053,proposed_accepted_after:1073,consumed_before:732,proposed_consumed_after:756,new_object_bytes:40823008};
 eq("record.counts",R.counts,counts);eq("adoption.counts",D.counts,counts);
 const fields={schema:"P196_NATIVE61_COMPLETE_ORIGINAL_PROPOSAL_V1",status:"COMPLETE_ORIGINAL61_ROOT_ADOPTED",original_run:G.NATIVE61_ORIGINAL_RUN,original_job:G.NATIVE61_ORIGINAL_JOB,original_head:G.NATIVE61_ORIGINAL_HEAD,attempt:1,adoption_authorized:true,root_adoption_required:false,manifest:G.NATIVE61_ORIGINAL_MANIFEST_PIN,selection:G.NATIVE61_SELECTION_PIN,baseline_accepted_registry:G.NATIVE61_REGISTRY_PIN,baseline_consumption:G.NATIVE61_CUMULATIVE_PIN,canonical_previous_record:G.NATIVE60_RECORD_PIN,provider_source_invocations:0,source_invocations:24,physical_evidence_commit:G.NATIVE61_EVIDENCE_COMMIT,evidence_root:G.NATIVE61_EVIDENCE_ROOT,verification:G.NATIVE61_RECONCILIATION_PIN,complete_result:G.NATIVE61_COMPLETE_RESULT_PIN,source_evidence:G.NATIVE61_SOURCE_EVIDENCE_PIN,accepted_registry_after:G.NATIVE62_REGISTRY_PIN,consumption_after:G.NATIVE62_CUMULATIVE_PIN,p196:"OPEN"};
 for(const [k,v] of Object.entries(fields))eq("record."+k,R[k],v);
 const adfields={schema:"P196_NATIVE61_ADOPTION_PROPOSAL_V1",status:"ROOT_ADOPTED_20_EXACT_ORIGINAL61_PASS_OBJECTS",record:E("canonical61").pin,original_run:G.NATIVE61_ORIGINAL_RUN,original_job:G.NATIVE61_ORIGINAL_JOB,original_head:G.NATIVE61_ORIGINAL_HEAD,attempt:1,accepted_registry_before:G.NATIVE61_REGISTRY_PIN,accepted_registry_after:G.NATIVE62_REGISTRY_PIN,consumption_before:G.NATIVE61_CUMULATIVE_PIN,consumption_after:G.NATIVE62_CUMULATIVE_PIN,adoption_authorized:true,root_adoption_required:false,verification:G.NATIVE61_RECONCILIATION_PIN,complete_result:G.NATIVE61_COMPLETE_RESULT_PIN,physical_evidence_commit:G.NATIVE61_EVIDENCE_COMMIT,physical_evidence_root:G.NATIVE61_EVIDENCE_ROOT,accepted_prior_records_unchanged:true,consumption_prior_order_unchanged:true,uninvoked_source_ids_not_consumed:true,all_entered_source_ids_consumed:true,all_rejected_source_ids_consumed:true,p196:"OPEN"};
 for(const [k,v] of Object.entries(adfields))eq("adoption."+k,D[k],v);
 eq("manifest.providers",M.providers,R0);eq("manifest.provider_count",M.provider_count,1053);eq("manifest.raw_bytes",M.provider_raw_bytes,698138248);
 eq("manifest.source_ids",M.subjects.map(s=>s.source.git_blob),G.NATIVE61_TARGETS);
 eq("manifest.selection_subjects",M.subjects,O("n62_selection").subjects);
 eq("manifest.selected_count",M.subjects.length,76);eq("manifest.audit_count",M.subjects.reduce((n,s)=>n+s.audits.length,0),545);
 eq("manifest.limits",M.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 const auth=O("n62_authorization"),af={owner:"/root",targets:G.NATIVE61_TARGETS,head:G.NATIVE61_ORIGINAL_HEAD,plan_parent:G.NATIVE61_ORIGINAL_STAGE,run_id:String(G.NATIVE61_ORIGINAL_RUN),manifest_sha256:G.NATIVE61_ORIGINAL_MANIFEST_PIN.sha256,selection_pin:G.NATIVE61_SELECTION_PIN,continuation_pin:G.NATIVE61_CONTINUATION_PIN,accepted_provider_count:1053,cumulative_consumed_count:732,accepted_provider_invocations:0,previous_original_run:G.NATIVE60_ORIGINAL_RUN,previous_original_job:G.NATIVE60_ORIGINAL_JOB,native60_record:G.NATIVE60_RECORD_PIN,native60_adoption:G.NATIVE61_ADOPTION_PIN,current_cumulative_consumption:G.NATIVE61_CUMULATIVE_PIN};
 for(const [k,v] of Object.entries(af))eq("authorization."+k,auth[k],v);
 eq("observation.controller",O("n62_observation").controller,G.NATIVE61_ORIGINAL_CONTROLLER_PIN);eq("observation.manifest",O("n62_observation").manifest_sha256,G.NATIVE61_ORIGINAL_MANIFEST_PIN.sha256);
 eq("restore.whole",O("n62_restore"),{status:"EXACT_ACCEPTED_COPIES",accepted_compiler_invocations:0,accepted_kernel_replays:0,objects:R0.map(r=>({module:r.module,source:r.source,object:r.object,mode:"0444",provider:r.provider.kind}))});
 eq("activation.parsed",O("n62_metadata_recovery_activation"),O("n62_root_recovery_activation"));
 const run=O("n62_metadata_native_run"),job=O("n62_metadata_native_job");
 const rf={id:G.NATIVE61_ORIGINAL_RUN,run_number:61,run_attempt:1,head_sha:G.NATIVE61_ORIGINAL_HEAD,head_branch:"main",event:"push",workflow_id:472486473,status:"completed",conclusion:"failure",path:".github/workflows/research-494839-native311-once.yml"};
 for(const [k,v] of Object.entries(rf))eq("run."+k,run[k],v);
 const jf={id:G.NATIVE61_ORIGINAL_JOB,run_id:G.NATIVE61_ORIGINAL_RUN,name:"originals",status:"completed",conclusion:"failure",head_sha:G.NATIVE61_ORIGINAL_HEAD,run_attempt:1};
 for(const [k,v] of Object.entries(jf))eq("job."+k,job[k],v);
 eq("job.normalized",O("n62_metadata_native_job_normalized"),Object.fromEntries(["id","name","status","conclusion","run_id","steps"].map(k=>[k,job[k]])));
 eq("record.terminal",R.terminal,{run:E("n62_metadata_native_run").pin,job:E("n62_metadata_native_job").pin,run_conclusion:"failure",job_conclusion:"failure"});
 const ar=O("n62_metadata_original_artifact"),z=R.artifact.whole_zip;
 eq("artifact.id",ar.id,G.NATIVE61_ORIGINAL_ARTIFACT_ID);eq("artifact.record_id",R.artifact.id,ar.id);
 eq("artifact.name",ar.name,"p196-494839-native311-"+G.NATIVE61_ORIGINAL_RUN+"-1");
 eq("artifact.size",ar.size_in_bytes,G.NATIVE61_ORIGINAL_ARTIFACT_BYTES);eq("artifact.record_size",R.artifact.bytes,ar.size_in_bytes);eq("artifact.zip_size",z.bytes,ar.size_in_bytes);
 eq("artifact.digest",ar.digest,"sha256:"+G.NATIVE61_ORIGINAL_ARTIFACT_SHA256);eq("artifact.zip_hash",z.sha256,G.NATIVE61_ORIGINAL_ARTIFACT_SHA256);eq("artifact.record_hash",R.artifact.sha256,z.sha256);
 eq("artifact.run",ar.workflow_run.id,G.NATIVE61_ORIGINAL_RUN);eq("artifact.head",ar.workflow_run.head_sha,G.NATIVE61_ORIGINAL_HEAD);
 const v=O("n62_verification"),vr={schema:"P196_ORIGINAL61_OWNER_EVIDENCE_VERIFICATION_V1",status:"CLOSED_STATIC_EVIDENCE_QUALIFICATION_NO_ADOPTION",counts,checks:{preparation:722,core:10066,findings:0},original_run:G.NATIVE61_ORIGINAL_RUN,original_job:G.NATIVE61_ORIGINAL_JOB,original_head:G.NATIVE61_ORIGINAL_HEAD,reconciliation:G.NATIVE61_COMPLETE_RESULT_PIN,helper:G.NATIVE61_RECEIPT_HELPER_PIN,helper_peer:G.NATIVE61_WARNING_HELPER_PEER_PIN,warning_reviews:G.NATIVE61_WARNING_REVIEW_PINS,executed_manifest:G.NATIVE61_ORIGINAL_MANIFEST_PIN,publication:G.NATIVE61_IMMUTABLE_PUBLICATION_PIN,file_index:G.NATIVE61_FILE_INDEX_PIN,prior_registry:G.NATIVE61_REGISTRY_PIN,prior_consumption:G.NATIVE61_CUMULATIVE_PIN,root_adoption_required:true,adoption_authorized:false,proposal_is_not_adoption:true,compiler_or_provider_invocations:0,original_log_reads:0,network_calls_by_reconciliation:0,original_binary_payload_reread:false};
 for(const [k,value] of Object.entries(vr))eq("verification."+k,v[k],value);
 const review=O("n62_root_review"),checks=O("n62_root_checks");
 eq("rootreview.record",R.root_review,G.NATIVE61_ROOT_REVIEW_PIN);eq("rootreview.adoption",D.root_review,G.NATIVE61_ROOT_REVIEW_PIN);
 const rr={schema:"P196_ORIGINAL61_ROOT_ADOPTION_REVIEW_V1",status:"CLOSED_ROOT_ADOPTION_AUTHORIZED",checker:G.NATIVE61_ROOT_CHECKER_PIN,checks:G.NATIVE61_ROOT_CHECKS_PIN,reconciliation:G.NATIVE61_COMPLETE_RESULT_PIN,verification:G.NATIVE61_RECONCILIATION_PIN,independent_static_checks:744,findings:0,original_sources_invoked_by_adoption:0,root_adoption_authorized:true};
 for(const [k,value] of Object.entries(rr))eq("rootreview."+k,review[k],value);
 eq("rootchecks.schema",checks.schema,"P196_ORIGINAL61_ROOT_ADOPTION_CHECKS_V1");eq("rootchecks.status",checks.status,"CLOSED_READY_FOR_ROOT_ADOPTION");
 eq("rootchecks.count",checks.count,744);eq("rootchecks.actual_count",checks.checks.length,744);eq("rootchecks.findings",checks.findings,[]);eq("rootchecks.invocations",checks.source_or_provider_invocations,0);
 eq("rootchecks.counts",checks.counts,{accepted_before:1053,accepted_after:1073,consumed_before:732,consumed_after:756,pass:20,rejected:4,uninvoked:52,clean_audits:152,new_object_bytes:40823008});eq("rootreview.counts",review.counts,checks.counts);
 checks.checks.forEach((row,i)=>eq("rootchecks.item."+i,row.pass,true));
 return out;
},
function custody(c){
 const {E,O,out,ck,eq,G,F,P,R,pin}=c;
 const files=Object.fromEntries(F.files.map(r=>[r.path,r]));
 eq("index.file_count",F.file_count,1476);eq("index.actual_count",F.files.length,1476);eq("index.unique_count",Object.keys(files).length,1476);
 eq("index.schema",F.schema,"p196.evidence-file-sha-index.v1");eq("index.root",F.root,G.NATIVE61_EVIDENCE_ROOT);eq("index.downloaded",F.artifact_zip_downloaded,true);
 const safe=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!/[\x00-\x1f]/.test(p)&&p.split("/").every(x=>x&&![".",".."].includes(x)&&!x.includes(":")&&x.toLowerCase()!==".git");
 F.files.forEach(r=>ck("index.safe."+r.path,safe(r.path)));
 const originals=F.files.filter(r=>r.path.startsWith("originals/"));
 eq("index.original_count",originals.length,1468);eq("index.original_declared",F.original_file_count,1468);
 eq("index.original_bytes",originals.reduce((n,r)=>n+r.bytes,0),144492720);eq("index.original_declared_bytes",F.original_uncompressed_bytes,144492720);
 const original={RESTORE_MANIFEST:"n62_original_manifest",BATCH_RECEIPT:"n62_original_batch",RESTORE_RECEIPT:"n62_restore",AUTHORIZATION:"n62_authorization",CUMULATIVE_CONSUMPTION:"ledger",OFFLINE_HISTORY_OBSERVATION:"n62_observation"};
 for(const [file,name] of Object.entries(original))eq("index.control."+file,pin(files["originals/"+file+".json"]),E(name).pin);
 eq("index.sdk",pin(files["originals/OFFICIAL_SDK_IMPORTS.json"]),G.NATIVE61_ORIGINAL_INPUTS.sdk);
 for(const file of ["native_run","native_job","native_job_normalized","original_artifact","recovery_activation"]){const name="n62_metadata_"+file;eq("index.metadata."+file,pin(files["metadata/"+file+".json"]),E(name).pin);eq("global.metadata."+file,G.NATIVE61_ORIGINAL_INPUTS["metadata/"+file+".json"],E(name).pin);}
 eq("index.whole_zip",pin(files["original_artifact.zip"]),R.artifact.whole_zip);
 const pub=Object.fromEntries(P.published_files.map(r=>[r.path,r])),zip=Object.fromEntries(P.zip_only_files.map(r=>[r.path,r]));
 eq("publication.published_count",P.published_file_count,473);eq("publication.published_actual",P.published_files.length,473);eq("publication.published_unique",Object.keys(pub).length,473);
 eq("publication.zip_count",P.zip_only_file_count,1004);eq("publication.zip_actual",P.zip_only_files.length,1004);eq("publication.zip_unique",Object.keys(zip).length,1004);
 ck("publication.disjoint",Object.keys(pub).every(k=>!(k in zip)));
 eq("publication.union",Object.keys({...pub,...zip}).sort(),[...Object.keys(files),"FILE_INDEX.json"].sort());
 for(const row of [...P.published_files,...P.zip_only_files]){eq("publication.pin."+row.path,pin(row),row.path==="FILE_INDEX.json"?E("n62_file_index").pin:pin(files[row.path]));if(row.path in pub)eq("publication.git_result."+row.path,row.published_git_blob,row.git_blob);}
 const fields={schema:"P196_NATIVE61_IMMUTABLE_EVIDENCE_PUBLICATION_V1",status:"EXACT_BYTES_PUBLISHED_NO_SOURCE_ADOPTION",native_run:G.NATIVE61_ORIGINAL_RUN,native_job:G.NATIVE61_ORIGINAL_JOB,native_head:G.NATIVE61_ORIGINAL_HEAD,artifact_id:G.NATIVE61_ORIGINAL_ARTIFACT_ID,complete_file_index:G.NATIVE61_FILE_INDEX_PIN,whole_original_zip:R.artifact.whole_zip,all_original_bytes_preserved_in_published_zip:true,compiler_or_provider_invocations:0,git_ref_updates:0,issue_or_comment_writes:0,automatic_retry:false,original_batch_synthesized:false};
 for(const [k,v] of Object.entries(fields))eq("publication."+k,P[k],v);
 return out;
},
function dispositions(c){
 const {E,O,out,ck,eq,G,M,R,D,F,B,R0,R1,L0,L1,pin}=c;
 eq("record.dispositions",R.dispositions,O("n62_complete_result").rows);
 const available=new Set([...R0.map(r=>r.module),"Std","Lean"]);
 const receipts=new Map(B.results.map(r=>[r.source.git_blob,r])),blocks=new Map(B.blocked.map(r=>[r.source.git_blob,r])),installed=new Map(B.installed_new_suppliers.map(r=>[r.source.git_blob,r]));
 const consumed=[],passed=[],uninvoked=[];let auditTotal=0;
 for(let i=0;i<M.subjects.length;i++){
  const target=M.subjects[i],row=R.dispositions[i],prefix="originals/source_"+i+"/";
  const files=Object.fromEntries(F.files.filter(x=>x.path.startsWith(prefix)).map(x=>[x.path.slice(prefix.length),pin(x)]));
  const missing=target.imports.filter(m=>!available.has(m));
  eq("row.index."+i,row.index,i);eq("row.module."+i,row.module,target.module);eq("row.source."+i,row.source,target.source);eq("row.files."+i,row.files,files);
  if(row.classification==="EXPLICIT_UNINVOKED"){
   uninvoked.push(row);eq("blocked.invocations."+i,row.invocations,0);eq("blocked.files."+i,Object.keys(files),["UNINVOKED.json"]);eq("blocked.missing."+i,row.missing_modules,missing);ck("blocked.nonempty."+i,missing.length>0);
   eq("blocked.original_record."+i,blocks.get(target.source.git_blob),{status:"UNINVOKED_MISSING_ACCEPTED_SUPPLIER",module:target.module,source:target.source,missing_modules:missing,original_invocations:0});
   continue;
  }
  consumed.push(target.source.git_blob);eq("entered.dependencies."+i,missing,[]);eq("entered.invocations."+i,row.invocations,1);ck("entered.marker."+i,"SOURCE_CONSUMED.json" in files);eq("entered.source_pin."+i,files["SOURCE.lean.txt"],target.source);
  const receipt=receipts.get(target.source.git_blob);ck("entered.receipt."+i,!!receipt);if(!receipt)continue;
  eq("receipt.schema."+i,receipt.schema,"P196_SINGLE_NEW_CLOUD_ORIGINAL_V1");eq("receipt.module."+i,receipt.module,target.module);eq("receipt.source."+i,receipt.source,target.source);eq("receipt.status."+i,receipt.status,row.raw_status);
  eq("receipt.limits."+i,receipt.limits,M.limits);eq("receipt.invocations."+i,receipt.original_invocations,1);eq("receipt.provider_invocations."+i,receipt.accepted_provider_invocations,0);
  eq("receipt.stdout."+i,receipt.stdout,{bytes:files["STDOUT.txt"].bytes,sha256:files["STDOUT.txt"].sha256});eq("receipt.stderr."+i,receipt.stderr,{bytes:files["STDERR.txt"].bytes,sha256:files["STDERR.txt"].sha256});
  ck("receipt.exit_int."+i,Number.isInteger(receipt.exit_code));ck("receipt.elapsed."+i,typeof receipt.elapsed_seconds==="number"&&receipt.elapsed_seconds>=0);
  if(receipt.status==="PASS"){
   passed.push(row);auditTotal+=receipt.printed_axioms.length;
   eq("pass.exit."+i,receipt.exit_code,0);eq("pass.adoptable."+i,receipt.adoptable_object,true);
   eq("pass.audit_names."+i,receipt.printed_axioms.map(a=>a.declaration),target.audits);
   receipt.printed_axioms.forEach((a,j)=>ck("pass.allowed_axioms."+i+"."+j,a.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
   eq("pass.audit_rows."+i,row.ordered_audits,receipt.printed_axioms);eq("pass.empty_stderr."+i,receipt.stderr.bytes,0);
   eq("pass.object."+i,row.object,receipt.candidate_object);eq("pass.index_object."+i,files[target.module.split(".").pop()+".olean"],receipt.candidate_object);
   eq("pass.installed."+i,installed.get(target.source.git_blob),{module:target.module,source:target.source,object:receipt.candidate_object,audits:receipt.printed_axioms,mode:"0444",accepted_provider_invocations:0});
   available.add(target.module);
  }else{
   eq("rejected.status."+i,receipt.status,"REJECTED");eq("rejected.adoptable."+i,receipt.adoptable_object,false);ck("rejected.not_installed."+i,!installed.has(target.source.git_blob));eq("rejected.exit."+i,row.exit_code,receipt.exit_code);
   eq("rejected.object_unadopted."+i,row.candidate_object_preserved_unadopted,receipt.candidate_object??null);
  }
 }
 eq("partition.counts",{pass:passed.length,rejected:consumed.length-passed.length,uninvoked:uninvoked.length,consumed:consumed.length,clean_audits:auditTotal},{pass:20,rejected:4,uninvoked:52,consumed:24,clean_audits:152});
 eq("partition.pass_indices",passed.map(r=>r.index),G.NATIVE61_ADOPTED_SOURCE_INDICES);eq("partition.rejected_indices",R.dispositions.filter(r=>r.raw_status==="REJECTED").map(r=>r.index),[2,7,37,51]);
 eq("batch.uninvoked",B.uninvoked,uninvoked.map(r=>r.source.git_blob));eq("batch.selected",B.selected_source_count,76);eq("batch.provider_invocations",B.accepted_provider_invocations,0);eq("batch.reentry",B.automatic_reentry_allowed,false);
 eq("record.new_objects",R.new_objects,passed.map(r=>({index:r.index,module:r.module,source:r.source,object:r.object,receipt:r.files["RECEIPT.json"]})));
 eq("adoption.indices",D.adoptions.map(a=>a.index),passed.map(r=>r.index));
 for(let j=0;j<D.adoptions.length;j++){
  const a=D.adoptions[j],row=passed[j],target=M.subjects[row.index],receipt=receipts.get(row.source.git_blob);
  const provider={module:target.module,source:target.source,imports:target.imports,object:row.object,destination:target.module.replaceAll(".","/")+".olean",provider:{kind:"direct_authenticated_git_blob",object_blob:row.object,receipt:row.files["RECEIPT.json"],receipt_mode:"native",adoptable_object_required:true,original_run:G.NATIVE61_ORIGINAL_RUN,original_job:G.NATIVE61_ORIGINAL_JOB}};
  const rich={index:row.index,module:row.module,source:row.source,imports:target.imports,object:row.object,receipt:row.files["RECEIPT.json"],consumption_marker:row.files["SOURCE_CONSUMED.json"],stdout:row.files["STDOUT.txt"],stderr:row.files["STDERR.txt"],installed_supplier:row.files["INSTALLED_SUPPLIER.json"],audits:row.ordered_audits,exit_code:receipt.exit_code,elapsed_seconds:receipt.elapsed_seconds,original_invocations:1,accepted_provider_invocations:0,provider_record:provider};
  eq("adoption.rich_row."+row.index,a,rich);
 }
 eq("registry.ordered_union",R1,[...R0,...D.adoptions.map(a=>a.provider_record)]);eq("registry.before_count",R0.length,1053);eq("registry.after_count",R1.length,1073);eq("registry.unique",new Set(R1.map(r=>r.module)).size,1073);
 R0.forEach((row,i)=>eq("registry.prior_row."+i,R1[i],row));
 eq("object.bytes_added",D.adoptions.reduce((n,a)=>n+a.object.bytes,0),40823008);eq("object.bytes_before",R0.reduce((n,a)=>n+a.object.bytes,0),698138248);eq("object.bytes_after",R1.reduce((n,a)=>n+a.object.bytes,0),738961256);eq("adoption.provider_bytes",D.provider_raw_bytes,738961256);
 eq("adoption.consumed",D.consumed_source_additions,consumed);
 eq("adoption.uninvoked",D.explicit_uninvoked_sources,uninvoked.map(r=>({index:r.index,module:r.module,source:r.source,missing_modules:r.missing_modules,evidence:r.files["UNINVOKED.json"]})));
 const ledger={schema:"P196_ROOT494839_CONSUMED_SOURCES_V1",status:"ROOT_ADOPTED_CUMULATIVE_CONSUMPTION_AFTER_ORIGINAL61",count:756,consumed_source_ids:[...L0.consumed_source_ids,...consumed],basis:G.NATIVE61_CUMULATIVE_PIN,original61:{original_run:G.NATIVE61_ORIGINAL_RUN,original_job:G.NATIVE61_ORIGINAL_JOB,head:G.NATIVE61_ORIGINAL_HEAD,added:24,explicit_uninvoked:52,unknown:0},automatic_reentry_allowed:false};
 eq("ledger.exact_whole",L1,ledger);eq("ledger.before_unique",new Set(L0.consumed_source_ids).size,732);eq("ledger.after_unique",new Set(L1.consumed_source_ids).size,756);ck("ledger.new_disjoint",consumed.every(s=>!L0.consumed_source_ids.includes(s)));ck("ledger.uninvoked_not_consumed",uninvoked.every(r=>!L1.consumed_source_ids.includes(r.source.git_blob)));
 return out;
},
function warningsAndInterfaces(c){
 const {E,O,H,out,ck,eq,G,S,M,R,A}=c;
 for(const i of [6,35]){
  const w=O("n62_warning"+i),stream=E("n62_warning"+i+"_stdout"),row=R.dispositions[i],target=M.subjects[i];
  eq("warning.index."+i,w.index,i);eq("warning.source."+i,w.source,target.source);
  eq("warning.stdout_hash."+i,H.textPin(stream.raw),w.stdout);eq("warning.index_stdout."+i,row.files["STDOUT.txt"],stream.pin);
  eq("warning.receipt."+i,w.original_receipt,row.files["RECEIPT.json"]);eq("warning.parser_unchanged."+i,w.axiom_parser_or_expected_audits_changed,false);
  const pattern=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs;
  const audits=[...stream.raw.matchAll(pattern)].map(m=>({declaration:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(s=>s.trim()).filter(Boolean)}));
  eq("warning.ordered_audit_rows."+i,audits,row.ordered_audits);
  eq("warning.audit_names."+i,audits.map(x=>x.declaration),target.audits);
  const residual=stream.raw.replace(pattern,"").split("\n").map(s=>s.trim()).filter(Boolean);
  eq("warning.residual."+i,residual,w.lines);eq("warning.residual_count."+i,residual.length,2);
  ck("warning.no_sorry."+i,!stream.raw.includes("sorryAx"));
  if(i===6){
   eq("warning.status."+i,w.status,"ROOT_REVIEWED_EXACT_UNUSED_VARIABLE_WARNINGS");
   eq("warning.literal_first_line."+i,residual[0],"P196/W20ScalarT240/Terminal56SixSixteenTwelveSixteenFourClosedAlgebra.lean:127:35: warning: unused variable `hl`");
   eq("warning.literal_note."+i,residual[1],"note: this linter can be disabled with `set_option linter.unusedVariables false`");
  }else{
   eq("warning.status."+i,w.status,"ROOT_REVIEWED_EXACT_UNNECESSARY_SIMPA_WARNING");
   eq("warning.literal_source."+i,target.source,{git_blob:"a1bda73e00da7cdbe2c7895151064afa4d55c93a",bytes:9929,sha256:"026e60a368264297f6b839e32b076735cf9290388f9518a8fb38c6f38fc495cf"});
   eq("warning.literal_first_line."+i,residual[0],"P196/W20ScalarT240/Terminal2ElevenNineLowEightFifteenReturnAlgebra.lean:96:2: warning: try 'simp' instead of 'simpa'");
   eq("warning.literal_note."+i,residual[1],"note: this linter can be disabled with `set_option linter.unnecessarySimpa false`");
   ck("warning.stream_hash_literal."+i,S.includes(stream.pin.sha256));
  }
 }
 const refs={NATIVE61_RECORD_PIN:"canonical61",NATIVE62_ADOPTION_PIN:"adoption61",NATIVE61_REGISTRY_PIN:"registry",NATIVE62_REGISTRY_PIN:"current1073",NATIVE61_CUMULATIVE_PIN:"ledger",NATIVE62_CUMULATIVE_PIN:"current756",NATIVE61_ORIGINAL_CONTROLLER_PIN:"n62_parent_controller",NATIVE61_ORIGINAL_MANIFEST_PIN:"n62_original_manifest",NATIVE61_FILE_INDEX_PIN:"n62_file_index",NATIVE61_ORIGINAL_BATCH_PIN:"n62_original_batch",NATIVE61_IMMUTABLE_PUBLICATION_PIN:"n62_publication",NATIVE61_COMPLETE_RESULT_PIN:"n62_complete_result",NATIVE61_RECONCILIATION_PIN:"n62_verification",NATIVE61_ROOT_REVIEW_PIN:"n62_root_review",NATIVE61_ROOT_CHECKS_PIN:"n62_root_checks",NATIVE61_ORIGINAL_AUTHORIZATION_PIN:"n62_authorization",NATIVE61_ORIGINAL_OBSERVATION_PIN:"n62_observation",NATIVE61_ROOT_RECOVERY_ACTIVATION_PIN:"n62_root_recovery_activation",NATIVE61_SELECTION_PIN:"n62_selection"};
 for(const [k,n] of Object.entries(refs))eq("global.authenticated_pin."+k,G[k],E(n).pin);
 const index=O("n62_terminal61_index"),intf=O("n62_terminal61_interface");
 eq("index.source",index.source,E("n62_terminal61_source").pin);eq("index.api",index.complete_api,E("n62_terminal61_api").pin);eq("index.interface",index.interface,E("n62_terminal61_interface").pin);eq("index.inverse",index.whole_inverse,E("n62_terminal61_inverse").pin);
 eq("api.source",A.source,E("n62_terminal61_source").pin);eq("api.interface",A.interface,E("n62_terminal61_interface").pin);eq("api.interface_data",A.interface_data,intf);eq("api.canonical_record",A.canonical_record,E("canonical61").pin);eq("api.canonical_adoption",A.canonical_adoption,E("adoption61").pin);
 eq("interface.source",intf.source,E("n62_terminal61_source").pin);
 eq("interface.parent_controller",intf.parent_controller,E("n62_parent_controller").pin);
 eq("index.helper_evaluations",index.helper_evaluations,0);eq("index.source_invocations",index.source_or_provider_invocations,0);
 return out;
}
];
const checks=[]; for(const part of parts) checks.push(...part(helperContext(input,H)));
return {checks,count:checks.length,findings:checks.filter(x=>!x.pass),helper_evaluations:0,source_or_provider_invocations:0};
}
