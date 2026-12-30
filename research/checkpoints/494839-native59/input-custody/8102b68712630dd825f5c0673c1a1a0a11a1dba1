
const checks=[];
const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
function check(name,pass,evidence){checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});}
function eq(name,a,b){check(name,same(a,b));}
function pinOf(x){return {git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256};}
const a=ctx.api.parsed, iface=ctx.interface.parsed, inv=ctx.inverse.parsed;
const g={...Object.fromEntries(Object.entries(iface.inherited_global_assignments).map(([k,v])=>[k,JSON.parse(v)])),...iface.new_global_values};
const source=ctx.helper.raw,parent=ctx.parent.raw;
for(const [key,v] of Object.entries(ctx.raw_inputs)){
 check("raw bytes "+key,H.utf8ByteLength(v.raw)===v.identity.bytes);
 check("raw SHA256 "+key,H.sha256Text(v.raw)===v.identity.sha256);
 check("raw readback "+key,v.readback===true);
}
eq("API helper identity",a.source,ctx.helper.identity);
eq("API interface identity",a.interface,ctx.interface.identity);
eq("API inverse identity",a.inverse,ctx.inverse.identity);
eq("API parent identity",a.parent_controller,ctx.parent.identity);
eq("API full helper source",a.full_source,source);
eq("API complete inverse document",a.inverse_document,inv);
eq("API complete interface document",a.interface_document,iface);
check("parent complete function retained",parent.includes(a.full_parent_function));
eq("inverse parent function identity",inv.parent_body,{git_blob:"3f927df25e1df9d136fd1411ef5dad42b3a27e86",bytes:H.utf8ByteLength(a.full_parent_function),sha256:H.sha256Text(a.full_parent_function)});
eq("inverse current function identity",inv.current_body,ctx.helper.identity);
let forward=a.full_parent_function;
inv.operations.forEach((op,i)=>{
 check("inverse forward original slice "+i,forward.slice(op.start_utf16,op.start_utf16+op.before.length)===op.before);
 forward=forward.slice(0,op.start_utf16)+op.after+forward.slice(op.start_utf16+op.before.length);
});
eq("whole forward result",forward,source);
let reverse=source;
[...inv.operations].reverse().forEach((op,i)=>{
 check("inverse reverse successor slice "+i,reverse.slice(op.start_utf16,op.start_utf16+op.after.length)===op.after);
 reverse=reverse.slice(0,op.start_utf16)+op.before+reverse.slice(op.start_utf16+op.after.length);
});
eq("whole inverse exact parent",reverse,a.full_parent_function);
check("exact39 inverse operations",inv.operations.length===39);
eq("source one top-level function",[...source.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)/gm)].map(x=>x[1]),["original58_terminal_evidence_guard"]);
check("no process or dynamic execution introduced",!/\b(?:subprocess|Popen|os\.system|eval|exec)\s*[\.(]/.test(source));
const refs=[...new Set(source.match(/\bNATIVE\d+_[A-Z0-9_]+\b/g)||[])].sort();
eq("all39 required global names",refs,[...iface.required_globals].sort());
check("new30 and inherited9 globals",Object.keys(iface.new_global_values).length===30&&Object.keys(iface.inherited_global_assignments).length===9);
eq("interface global union",Object.keys(g).sort(),refs);
for(const [name,literal] of Object.entries(iface.inherited_global_assignments)){
 const line=parent.match(new RegExp("^"+name+"\\s*=(.*)$","m"));
 check("inherited literal assignment "+name,!!line&&line[1]===literal);
}
check("future cohort unselected",g.NATIVE59_TARGETS.length===0&&a.cohort_selected===false&&a.activation_present===false);
check("official SDK constant exact",parent.includes('OFFICIAL_SDK_MODULES=("Std","Lean")'));
const record=ctx.record.parsed,adoption=ctx.adoption.parsed,batch=ctx.batch.parsed;
const manifest=ctx.manifest.parsed,registryBefore=ctx.registryBefore.parsed,registryAfter=ctx.registryAfter.parsed;
const index=ctx.fileIndex.parsed,publication=a.original_inputs.publication;
const verification=ctx.reconciliation.parsed,prior=ctx.prior655.parsed,native=ctx.native681.parsed,global=ctx.global683.parsed;
const expectedCounts={selected:73,pass:16,rejected:10,timeout:0,uninvoked:47,consumed:26,unknown:0,clean_audits:90,accepted_before:1006,accepted_after:1022,consumed_before:655,consumed_after:681,new_object_bytes:28633704};
eq("canonical58 counts",record.counts,expectedCounts);
eq("adoption counts",adoption.counts,expectedCounts);
eq("reconciliation counts",verification.counts,expectedCounts);
eq("record full API copy",a.canonical_records.record,record);
eq("adoption full API copy",a.canonical_records.adoption,adoption);
eq("root review full API copy",a.canonical_records.root_review,ctx.rootReview.parsed);
eq("native681 full API copy",a.canonical_records.native681,native);
eq("global683 full API copy",a.canonical_records.global683,global);
eq("prior655 full API copy",a.canonical_records.prior655,prior);
eq("batch full API copy",a.original_inputs.batch,batch);
eq("file index full API copy",a.original_inputs.file_index,index);
eq("current record identity",g.NATIVE58_RECORD_PIN,ctx.record.identity);
eq("current adoption identity",g.NATIVE59_ADOPTION_PIN,ctx.adoption.identity);
eq("native681 identity",g.NATIVE58_TERMINAL_CUMULATIVE_PIN,ctx.native681.identity);
eq("global683 identity",g.NATIVE59_CUMULATIVE_PIN,ctx.global683.identity);
eq("registry1022 identity",g.NATIVE59_REGISTRY_PIN,ctx.registryAfter.identity);
eq("registry1006 identity",g.NATIVE58_REGISTRY_PIN,ctx.registryBefore.identity);
eq("prior655 identity",g.NATIVE58_CUMULATIVE_PIN,ctx.prior655.identity);
eq("record exact original inputs",record.inputs,g.NATIVE58_ORIGINAL_INPUTS);
eq("record exact controller",record.controller,ctx.parent.identity);
eq("record exact manifest",record.manifest,ctx.manifest.identity);
eq("original58 invocation count",record.source_invocations,26);
eq("original provider invocation count",record.provider_source_invocations,0);
eq("exact original run/job/head",[record.original_run,record.original_job,record.original_head],[52810526673,163470809633,"19c1bd28a148c2634ac955411ffa39fc975f2010"]);
check("Root canonical adoption authority",record.adoption_authorized===true&&record.root_adoption_required===false&&record.status==="ORIGINAL_RECONCILED_AND_ROOT_ACCEPTED");
eq("manifest provider baseline",manifest.providers,registryBefore);
eq("manifest provider count",manifest.provider_count,1006);
eq("manifest exact73 targets",manifest.subjects.map(x=>x.source.git_blob),g.NATIVE58_TARGETS);
eq("frozen73 selection",manifest.subjects,ctx.selection.parsed.subjects);
eq("original unchanged resource budgets",manifest.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
const fileMap=new Map(index.files.map(x=>[x.path,x]));
check("unique1385 indexed paths",fileMap.size===1385&&index.files.length===1385&&index.file_count===1385);
check("ZIP-derived index status",index.schema==="p196.evidence-file-sha-index.v1"&&index.artifact_zip_downloaded===true);
eq("evidence root",[index.root,record.evidence_root],[g.NATIVE58_EVIDENCE_ROOT,g.NATIVE58_EVIDENCE_ROOT]);
for(const f of index.files){
 check("safe index path "+f.path,typeof f.path==="string"&&f.path.length>0&&!f.path.startsWith("/")&&!f.path.includes("\\")&&!/[\u0000-\u001f]/.test(f.path)&&f.path.split("/").every(x=>x&&x!=="."&&x!==".."&&!x.includes(":")&&x.toLowerCase()!==".git"));
 check("valid index pin "+f.path,/^[0-9a-f]{40}$/.test(f.git_blob)&&/^[0-9a-f]{64}$/.test(f.sha256)&&Number.isInteger(f.bytes)&&f.bytes>=0);
}
const originals=index.files.filter(x=>x.path.startsWith("originals/"));
eq("all1377 original files",originals.length,1377);
eq("exact expanded original byte total",originals.reduce((s,x)=>s+x.bytes,0),104048631);
eq("exact original file counts",[index.original_file_count,index.original_uncompressed_bytes],[1377,104048631]);
const controlPins={
 "originals/RESTORE_MANIFEST.json":record.manifest,
 "originals/BATCH_RECEIPT.json":record.batch,
 "originals/RESTORE_RECEIPT.json":record.restore,
 "originals/AUTHORIZATION.json":record.metadata.authorization,
 "originals/OFFLINE_HISTORY_OBSERVATION.json":record.metadata.observation,
 "originals/CUMULATIVE_CONSUMPTION.json":record.inputs.consumption655,
 "originals/OFFICIAL_SDK_IMPORTS.json":record.sdk,
 "metadata/native_run.json":record.metadata.run,
 "metadata/native_job.json":record.metadata.job,
 "metadata/original_artifact.json":record.metadata.artifact,
 "original_artifact.zip":record.artifact.zip
};
for(const [path,pin] of Object.entries(controlPins))eq("indexed control "+path,pinOf(fileMap.get(path)),pin);
const pubMap=new Map(publication.published_files.map(x=>[x.path,x])),zipMap=new Map(publication.zip_only_files.map(x=>[x.path,x]));
check("publication cardinalities",pubMap.size===429&&zipMap.size===957&&publication.published_file_count===429&&publication.zip_only_file_count===957);
check("publication unique roles",[...pubMap.keys()].every(x=>!zipMap.has(x)));
eq("publication exact file set",[...pubMap.keys(),...zipMap.keys()].sort(),[...fileMap.keys(),"FILE_INDEX.json"].sort());
for(const [path,row] of [...pubMap,...zipMap]){
 eq("publication indexed identity "+path,pinOf(row),path==="FILE_INDEX.json"?record.inputs.file_index:pinOf(fileMap.get(path)));
 if(pubMap.has(path))eq("publication immutable blob "+path,row.published_git_blob,row.git_blob);
}
eq("publication API identity",record.inputs.publication,g.NATIVE58_IMMUTABLE_PUBLICATION_PIN);
check("publication evidence-only",publication.compiler_or_provider_invocations===0&&publication.git_ref_updates===0&&publication.issue_or_comment_writes===0&&publication.automatic_retry===false&&publication.original_batch_synthesized===false);
eq("publication exact original authority",[publication.native_run,publication.native_job,publication.native_head,publication.artifact_id],[record.original_run,record.original_job,record.original_head,record.artifact.id]);
eq("publication complete index",publication.complete_file_index,record.inputs.file_index);
eq("publication exact ZIP identity",publication.whole_original_zip,record.artifact.zip);
const run=a.original_inputs.run,job=a.original_inputs.job,artifact=a.original_inputs.artifact;
eq("terminal run",[run.id,run.run_number,run.run_attempt,run.workflow_id,run.head_sha,run.event,run.status,run.conclusion],[record.original_run,58,1,472486473,record.original_head,"push","completed","failure"]);
eq("terminal job",[job.id,job.run_id,job.head_sha,job.run_attempt,job.name,job.status,job.conclusion],[record.original_job,record.original_run,record.original_head,1,"originals","completed","failure"]);
eq("artifact exact identity",[artifact.id,artifact.size_in_bytes,artifact.digest,artifact.workflow_run.id,artifact.workflow_run.head_sha],[18266920541,26487971,"sha256:c032cb6951dc41db93c5fd9bdb9a1e202c84d91c4654d4067ec44f82f621421f",record.original_run,record.original_head]);
eq("artifact constant",[g.NATIVE58_ORIGINAL_ARTIFACT_ID,g.NATIVE58_ORIGINAL_ARTIFACT_BYTES,g.NATIVE58_ORIGINAL_ARTIFACT_SHA256],[artifact.id,artifact.size_in_bytes,record.artifact.zip.sha256]);
const auth=ctx.authorization.parsed;
for(const [key,expected] of Object.entries({owner:"/root",targets:g.NATIVE58_TARGETS,head:record.original_head,plan_parent:g.NATIVE58_ORIGINAL_STAGE,run_id:String(record.original_run),manifest_sha256:record.manifest.sha256,selection_pin:g.NATIVE58_SELECTION_PIN,continuation_pin:g.NATIVE58_CONTINUATION_PIN,accepted_provider_count:1006,cumulative_consumed_count:655,accepted_provider_invocations:0,previous_original_run:g.NATIVE57_ORIGINAL_RUN,previous_original_job:g.NATIVE57_ORIGINAL_JOB,native57_record:g.NATIVE57_RECORD_PIN,native57_adoption:g.NATIVE58_ADOPTION_PIN,current_cumulative_consumption:g.NATIVE58_CUMULATIVE_PIN})){
 eq("archived authorization "+key,auth[key],expected);
}
eq("archived observation controller",ctx.observation.parsed.controller,record.controller);
eq("archived observation manifest hash",ctx.observation.parsed.manifest_sha256,record.manifest.sha256);
const expectedRestore={status:"EXACT_ACCEPTED_COPIES",accepted_compiler_invocations:0,accepted_kernel_replays:0,objects:registryBefore.map(row=>({module:row.module,source:row.source,object:row.object,mode:"0444",provider:row.provider.kind}))};
eq("full1006 copy-only restore",ctx.restore.parsed,expectedRestore);
const sdk=ctx.sdk.parsed;
eq("pinned SDK exact module names",sdk.modules.map(x=>x.module),["Std","Lean"]);
eq("pinned SDK runtime archive",sdk.runtime_archive,manifest.runtime.archive);
eq("pinned SDK executable",sdk.executable,manifest.runtime.executable);
check("SDK zero replays",sdk.compiler_invocations===0&&sdk.kernel_replays===0&&sdk.status==="PINNED_OFFICIAL_RUNTIME_MODULES");
for(const x of sdk.modules)check("SDK path and object "+x.module,x.runtime_relative_path==="lib/lean/"+x.module+".olean"&&x.object.bytes>0);
const results=new Map(batch.results.map(x=>[x.module,x]));
const blocked=new Map(batch.blocked.map(x=>[x.module,x]));
const available=new Set([...registryBefore.map(x=>x.module),"Std","Lean"]);
const consumed=[],passed=[],newObjects=[],expectedAdoptions=[];
for(let i=0;i<manifest.subjects.length;i++){
 const t=manifest.subjects[i],d=record.dispositions[i],prefix="originals/source_"+i+"/";
 const observed=index.files.filter(f=>f.path.startsWith(prefix));
 eq("disposition exact target "+i,{index:d.index,module:d.module,source:d.source},{index:i,module:t.module,source:t.source});
 const missing=t.imports.filter(n=>!available.has(n));
 if(d.classification==="EXPLICIT_UNINVOKED"){
  eq("blocked exact dependency list "+i,d.missing_modules,missing);
  check("blocked has missing dependency "+i,missing.length>0);
  eq("blocked canonical empty file map "+i,d.files,{});
  eq("blocked sole original role "+i,observed.map(x=>x.path),[prefix+"UNINVOKED.json"]);
  eq("blocked raw projection "+i,blocked.get(t.module),{status:"UNINVOKED_MISSING_ACCEPTED_SUPPLIER",module:t.module,source:t.source,missing_modules:missing,original_invocations:0});
  eq("blocked exact raw status "+i,d.raw_status,"UNINVOKED_MISSING_ACCEPTED_SUPPLIER");
 }else{
  eq("complete exact classification "+i,d.classification,"CONSUMED_COMPLETE");
  eq("complete dependencies available "+i,missing,[]);
  const result=results.get(t.module);check("complete original result exists "+i,!!result);
  eq("complete source identity "+i,result.source,t.source);
  eq("complete exact disposition status "+i,d.raw_status,result.status);
  eq("complete original receipt indexed "+i,d.receipt,pinOf(fileMap.get(prefix+"RECEIPT.json")));
  const observedMap=Object.fromEntries(observed.sort((x,y)=>x.path.localeCompare(y.path)).map(x=>[x.path.slice(prefix.length),pinOf(x)]));
  eq("complete exact file roles "+i,d.files,observedMap);
  eq("complete source raw indexed "+i,d.files["SOURCE.lean.txt"],t.source);
  check("consume marker present "+i,!!d.files["SOURCE_CONSUMED.json"]);
  eq("complete receipt limits "+i,result.limits,manifest.limits);
  check("single source and zero provider entries "+i,result.original_invocations===1&&result.accepted_provider_invocations===0);
  check("valid receipt exit and duration "+i,Number.isInteger(result.exit_code)&&typeof result.elapsed_seconds==="number"&&result.elapsed_seconds>=0);
  eq("receipt stdout byte/hash identity "+i,result.stdout,Object.fromEntries(Object.keys(result.stdout).map(k=>[k,d.files["STDOUT.txt"][k]])));
  eq("receipt stderr byte/hash identity "+i,result.stderr,Object.fromEntries(Object.keys(result.stderr).map(k=>[k,d.files["STDERR.txt"][k]])));
  consumed.push(t.source.git_blob);
  if(result.status==="PASS"){
   check("PASS zero exit and adoptable "+i,result.exit_code===0&&result.adoptable_object===true);
   check("PASS installed receipt "+i,!!d.files["INSTALLED_SUPPLIER.json"]);
   eq("PASS object exact index "+i,result.candidate_object,d.files[t.module.split(".").at(-1)+".olean"]);
   eq("PASS ordered audit names "+i,result.printed_axioms.map(x=>x.declaration),t.audits);
   check("PASS allowed audit axioms "+i,result.printed_axioms.every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))));
   const provider={module:t.module,source:t.source,imports:t.imports,object:result.candidate_object,destination:t.module.replaceAll(".","/")+".olean",provider:{kind:"direct_authenticated_git_blob",object_blob:result.candidate_object,receipt:d.receipt,receipt_mode:"native",adoptable_object_required:true,original_run:record.original_run,original_job:record.original_job}};
   expectedAdoptions.push({index:i,module:t.module,source:t.source,object:result.candidate_object,provider,original_receipt:d.receipt,source_consumed:d.files["SOURCE_CONSUMED.json"],installed_supplier:d.files["INSTALLED_SUPPLIER.json"],stdout:d.files["STDOUT.txt"],stderr:d.files["STDERR.txt"],audits:result.printed_axioms});
   newObjects.push({index:i,module:t.module,source:t.source,object:result.candidate_object,receipt:d.receipt,printed_axioms:result.printed_axioms});
   passed.push({i,t,result,provider});available.add(t.module);
  }else{
   check("rejected identity consumed only "+i,result.status==="REJECTED"&&result.exit_code===1&&result.adoptable_object===false&&!d.files["INSTALLED_SUPPLIER.json"]);
  }
 }
}
eq("all73 dispositions",record.dispositions.length,73);
eq("all26 consumed original identities",consumed.length,26);
eq("all16 original PASS rows",passed.length,16);
eq("all47 explicit blocked rows",blocked.size,47);
eq("original PASS indices",passed.map(x=>x.i),[1,4,6,7,8,9,10,13,16,20,27,30,37,44,69,71]);
eq("record exact new object rows",record.new_objects,newObjects);
eq("adoption exact rich rows",adoption.adoptions,expectedAdoptions);
eq("reconciliation exact rich rows",verification.adoptions,expectedAdoptions);
eq("reconciliation exact dispositions",verification.dispositions,record.dispositions);
eq("reconciliation exact consumed order",verification.consumed,consumed);
check("canonical reconciliation closed",verification.verified===true&&verification.findings.length===0&&verification.checked_predicates.every(x=>x.pass===true));
eq("original batch blocked ordering",batch.uninvoked,batch.blocked.map(x=>x.source.git_blob));
eq("original batch counts",batch.selected_source_count,73);
check("original batch no replay",batch.accepted_provider_invocations===0&&batch.automatic_reentry_allowed===false);
const expectedInstalled=passed.map(({t,result})=>({module:t.module,source:t.source,object:result.candidate_object,audits:result.printed_axioms,mode:"0444",accepted_provider_invocations:0}));
eq("batch exact installed supplier rows",batch.installed_new_suppliers,expectedInstalled);
eq("complete original90 audit count",passed.reduce((n,x)=>n+x.result.printed_axioms.length,0),90);
eq("exact16 object bytes",passed.reduce((n,x)=>n+x.result.candidate_object.bytes,0),28633704);
const expectedRegistry=registryBefore.concat(expectedAdoptions.map(x=>x.provider));
eq("full1022 exact provider registry",registryAfter,expectedRegistry);
check("unique1022 provider names",new Set(registryAfter.map(x=>x.module)).size===1022&&registryAfter.length===1022);
eq("new provider raw byte count",registryAfter.reduce((n,x)=>n+x.object.bytes,0),646905040);
eq("adoption before raw byte count",adoption.provider_raw_bytes_before,registryBefore.reduce((n,x)=>n+x.object.bytes,0));
eq("adoption after raw byte count",adoption.provider_raw_bytes_after,646905040);
const basis=ctx.basis.parsed;
const expectedRecord={...basis,schema:"P196_NATIVE58_ORIGINAL_EVIDENCE_V1",status:"ORIGINAL_RECONCILED_AND_ROOT_ACCEPTED",root_adoption_required:false,adoption_authorized:true,root_review:g.NATIVE58_ROOT_VERIFICATION_PIN,physical_evidence_root:"research/checkpoints/494839-native58-original-evidence",physical_evidence_commit:g.NATIVE58_EVIDENCE_COMMIT};
eq("whole ledger-basis record adoption delta",record,expectedRecord);
for(const [key,expected] of Object.entries({schema:"P196_NATIVE58_VERIFIED_ADOPTION_V1",status:"ROOT_ACCEPTED_FOR_RESTORE_ONLY",record:g.NATIVE58_RECORD_PIN,original_run:record.original_run,original_job:record.original_job,original_head:record.original_head,attempt:1,inputs:record.inputs,counts:expectedCounts,artifact:record.artifact,accepted_registry_before:g.NATIVE58_REGISTRY_PIN,accepted_registry_after:g.NATIVE59_REGISTRY_PIN,proposed_registry_after:g.NATIVE59_REGISTRY_PIN,consumption_before:g.NATIVE58_CUMULATIVE_PIN,consumption_after:g.NATIVE58_TERMINAL_CUMULATIVE_PIN,proposed_consumption_after:g.NATIVE58_TERMINAL_CUMULATIVE_PIN,root_review:g.NATIVE58_ROOT_VERIFICATION_PIN,verification:g.NATIVE58_RECONCILIATION_PIN,adoption_authorized:true,root_adoption_required:false,accepted_prior_records_unchanged:true,consumption_prior_order_unchanged:true,uninvoked_source_ids_not_consumed:true,all_rejected_source_ids_consumed:true})){
 eq("exact adoption field "+key,adoption[key],expected);
}
const expectedNative={...prior,basis_controller:record.controller,basis_file_index:record.inputs.file_index,basis_record:g.NATIVE58_LEDGER_BASIS_RECORD_PIN,basis_previous_ledger:record.inputs.consumption655,runs:prior.runs.concat([{native:58,consumed_source_ids:consumed,original_batch:record.batch}]),consumed_source_ids:prior.consumed_source_ids.concat(consumed)};
eq("whole655-to681 ordered native ledger",native,expectedNative);
check("native681 unique identities",native.consumed_source_ids.length===681&&new Set(native.consumed_source_ids).size===681);
eq("prior655 ordered baseline",prior.consumed_source_ids.length,655);
const stdIds=g.NATIVE59_STD_CONSUMED_IDS;
for(let j=1;j<=2;j++){
 const sr=ctx["std"+j].parsed,marker=ctx["std"+j+"Marker"].parsed,receipt=ctx["std"+j+"Receipt"].parsed;
 eq("Std"+j+" full record API copy",a.canonical_records["std"+j],sr);
 eq("Std"+j+" full marker API copy",a.canonical_records["std"+j+"_marker"],marker);
 eq("Std"+j+" full receipt API copy",a.canonical_records["std"+j+"_receipt"],receipt);
 eq("Std"+j+" source exact",sr.source.git_blob,stdIds[j-1]);
 eq("Std"+j+" only scope",sr.scope,"STOCK_LEAN_SOURCE_AND_AXIOM_VERIFICATION_ONLY");
 check("Std"+j+" separate no provider adoption",sr.source_reentry_allowed===false&&sr.canonical1006_changed===false&&sr.run_attempt===1);
 eq("Std"+j+" marker source",marker.target.source,sr.source);
 eq("Std"+j+" receipt source",receipt.source,sr.source);
 eq("Std"+j+" imports",marker.target.imports,["Std"]);
 eq("Std"+j+" exact run/head",[marker.run_id,marker.head,marker.run_attempt],[sr.run_id,sr.head,1]);
 eq("Std"+j+" consume status",marker.status,"CONSUMED_BEFORE_PROCESS_ENTRY");
 check("Std"+j+" one consumption no retry",marker.automatic_retry_allowed===false&&marker.unknown_outcome_requires_preservation===true);
 eq("Std"+j+" exact result scope",[marker.result_class,receipt.result_class],[sr.scope,sr.scope]);
 eq("Std"+j+" marker/receipt budgets",[marker.limits,receipt.limits],[manifest.limits,manifest.limits]);
 eq("Std"+j+" exact command equality",marker.command,receipt.command);
 check("Std"+j+" single explicit Lean command",receipt.command.length===6&&same(receipt.command.slice(1,4),["-j","1","-o"])&&receipt.command[5]===marker.target.relative_source);
 eq("Std"+j+" receipt outcome",[receipt.status,receipt.exit_code],[j===1?"REJECTED":"PASS",sr.actual_exit]);
 check("Std"+j+" no provider/restoration replay",receipt.original_invocations===1&&receipt.accepted_provider_invocations===0&&receipt.project_provider_restorations===0&&receipt.separate_replay_or_imported_type_acceptance===false);
 check("Std"+j+" absent from native ledger",!native.consumed_source_ids.includes(sr.source.git_blob));
 check("Std"+j+" absent from project providers",!registryAfter.some(x=>x.source.git_blob===sr.source.git_blob));
}
const snapshot=ctx.stdSnapshot.parsed;
eq("Std657 exact baseline and two additions",snapshot.consumed_source_ids,prior.consumed_source_ids.concat(stdIds));
eq("Std657 count",snapshot.count,657);
eq("Std657 exact source-record bindings",[snapshot.separate_std1,snapshot.std2],[g.NATIVE59_STD1_RECORD_PIN,g.NATIVE59_STD2_RECORD_PIN]);
const expectedGlobal={...native,basis_previous_ledger:g.NATIVE58_TERMINAL_CUMULATIVE_PIN,separate_std1:g.NATIVE59_STD1_RECORD_PIN,std2:g.NATIVE59_STD2_RECORD_PIN,scope:"Exact Native58 ledger681 plus separate consumed Std1/Std2 source identities; accepted project registry remains1022.",count:683,consumed_source_ids:native.consumed_source_ids.concat(stdIds),merge:{native58_adoption:g.NATIVE59_ADOPTION_PIN,native58_count:681,separate_std_snapshot:g.NATIVE59_STD_SNAPSHOT_PIN.git_blob,extras:stdIds,prior_order_preserved:true}};
eq("whole681-to683 exact global ledger",global,expectedGlobal);
check("global683 unique identities",global.consumed_source_ids.length===683&&new Set(global.consumed_source_ids).size===683);
eq("future consumed/provider counts",[g.NATIVE59_CONSUMED_COUNT,g.NATIVE59_PROVIDER_COUNT],[683,1022]);
const obligations=[
 'not unknown and not stopped and actual_counts["unreached_count"]==0',
 'available={x["module"] for x in registry1006}|set(OFFICIAL_SDK_MODULES)',
 'missing=[name for name in target["imports"] if name not in available]',
 'files={},missing_modules=missing',
 'audits(stdout.decode("utf-8"),target["audits"])==result["printed_axioms"]',
 'result["exit_code"]==0 and result["adoptable_object"] is True',
 'not set(NATIVE59_TARGETS)&consumed',
 'not set(NATIVE59_TARGETS)&{row["source"]["git_blob"] for row in registry}',
 '("runtime","partial_artifact","stdlib_provider","limits","legacy_checkout_archive")',
 'record["dispositions"]==rows',
 'members==original_paths and total==index["original_uncompressed_bytes"]',
 'get_blob(NATIVE58_ROOT_VERIFICATION_PIN)'
];
for(const clause of obligations)check("preserved source obligation "+clause,source.includes(clause));

eq("publication complete independently retrieved API copy",a.original_inputs.publication,ctx.publication.parsed);
eq("run complete independently retrieved API copy",a.original_inputs.run,ctx.runMetadata.parsed);
eq("job complete independently retrieved API copy",a.original_inputs.job,ctx.jobMetadata.parsed);
eq("artifact complete independently retrieved API copy",a.original_inputs.artifact,ctx.artifactMetadata.parsed);
eq("normalized job exact raw-field projection",ctx.normalizedJob.parsed,Object.fromEntries(["id","name","status","conclusion","run_id","steps"].map(k=>[k,ctx.jobMetadata.parsed[k]])));
eq("runtime receipt archive",ctx.runtimeReceipt.parsed.archive,manifest.runtime.archive);
eq("runtime receipt executable",ctx.runtimeReceipt.parsed.executable,manifest.runtime.executable);
eq("runtime receipt hydration",ctx.runtimeReceipt.parsed.hydration_receipt,manifest.runtime.hydration_pin);
check("runtime probe not repeated",ctx.runtimeReceipt.parsed.version_probe_invocations===0&&ctx.runtimeReceipt.parsed.version_from_original===manifest.runtime.version);

return {schema:"P196_NATIVE59_TERMINAL58_INDEPENDENT_STATIC_CHECKS_V1",check_count:checks.length,checks,findings:checks.filter(x=>!x.pass),qualifications:{reviewed_helper_executed:false,lean_or_provider_executed:false,original_archive_downloaded:false,original_logs_fetched:false,own_json_text_comparison_only:true}};
