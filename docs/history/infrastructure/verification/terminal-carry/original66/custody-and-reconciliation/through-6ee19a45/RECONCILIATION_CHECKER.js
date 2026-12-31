function reconcileOriginal66(c,H){
const checks=[],failures=[];function ck(label,p){checks.push({label,pass:!!p});if(!p)failures.push(label);}function need(l,p){ck(l,p);if(!p)throw Error(l);}
const eq=H.equal,pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
const F=p=>{need("present "+p,!!c.files[p]);return c.files[p];},J=p=>JSON.parse(F(p).raw);
const M=J("MANIFEST.json"),S=J("RECOVERY_SUMMARY.json"),m=J("critical/RESTORE_MANIFEST.json"),B=J("critical/BATCH_RECEIPT.json"),A=J("critical/AUTHORIZATION.json"),R=J("critical/RESTORE_RECEIPT.json"),runtime=J("critical/RUNTIME.json"),sdk=J("critical/OFFICIAL_SDK_IMPORTS.json");
const run=J("metadata/ORIGINAL_RUN.json"),job=J("metadata/ORIGINAL_JOBS.json").jobs[0],artifact=J("metadata/ORIGINAL_ARTIFACT.json"),act=J("metadata/RECOVERY_ACTIVATE.json");
const fixed={"MANIFEST.json":"f24055cd61f2c43da7c5e48188497a093c8f5971","RECOVERY_SUMMARY.json":"b723b72adc1b8c7c7ed115b2e9c5da3f8e0e0612","critical/RESTORE_MANIFEST.json":"9c360366ffbee2256c91ef8e4bd4f632fd912a91","critical/BATCH_RECEIPT.json":"666c242e06d2f228748cab548038fd5829c04f2b"};
for(const [p,id]of Object.entries(fixed))need("fixed "+p,F(p).pin.git_blob===id);
need("baseline registry",c.registry.pin.git_blob==="414000fb6dcdfb42574df660ee0f4e567b5fe41f");
need("baseline consumption",c.consumption.pin.git_blob==="89ba6617730ed3fcea805d15608150671ac62604");
need("selection",c.selection.pin.git_blob==="af1bcbb86ff133625f91886bf752ab80de15273b");
need("Root warning",c.warning.pin.git_blob==="b7153f45762d6e2f18cbe20f6ffe02a3836559ab");
const archive={git_blob:"cf85bf255a5ea1bc8e65040b5eba0ccf07719805",bytes:7852892,sha256:"19ee4d88a0f4c5bc6f0ca27490ebbf3f69b5911fe429d045044b27b54390c5ff"};
for(const x of[M,S]){
ck("original IDs",x.original_run===52913307629&&x.original_job===163815700704&&x.original_head==="f5f192e5493a4e0039751fa65706f2d4915f6272");
ck("artifact",x.artifact_id===18308803861&&eq(x.archive,archive));
ck("recovery IDs",x.recovery_run===52915705525&&x.recovery_head==="8718aa72cbbbd5fed43c7361d8504588baede47a");
ck("no recovery mutation",x.git_writes===0&&x.original_job_log_requests===0&&x.canonical_adoption===false);
}
ck("recovery calls",M.compiler_calls===0&&M.provider_calls===0&&S.recovery_compiler_calls===0&&S.recovery_provider_calls===0&&M.original_endpoint_requests===1&&S.original_endpoint_requests===1&&eq(S.download,{artifact_api_requests:1,signed_download_requests:1,automatic_retry:false}));
ck("actual archive carrier",eq(M.archive_carrier,{kind:"recovery_upload_artifact",local_path:"archive/NATIVE66_ORIGINAL.zip",git_blob_published:false})&&S.archive_git_blob_published===false);
ck("terminal original",run.id===M.original_run&&run.head_sha===M.original_head&&run.run_number===66&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="failure");
ck("original job wrapper",job.id===M.original_job&&job.run_id===run.id&&job.status==="completed"&&job.conclusion==="failure");
ck("artifact metadata",artifact.id===M.artifact_id&&artifact.size_in_bytes===archive.bytes&&artifact.digest==="sha256:"+archive.sha256&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha);
ck("activation bindings",act.original_run===run.id&&act.original_job===job.id&&act.original_head===run.head_sha&&act.original_run_attempt===1&&act.artifact_id===artifact.id&&act.artifact_bytes===archive.bytes&&act.artifact_sha256===archive.sha256);
const records=new Map(M.members.map(x=>[x.name,x])),critical=M.members.filter(x=>x.critical).map(x=>({name:x.name,...pin(x)}));
ck("unique canonical member paths",records.size===M.members.length&&M.members.every(x=>x.name&&!x.name.startsWith("/")&&!x.name.includes("\\")&&!x.name.split("/").some(p=>!p||p==="."||p==="..")));
ck("all member totals",M.members.length===1175&&S.original_member_count===1175&&S.file_member_count===1175&&M.members.every(x=>!x.is_directory)&&M.members.reduce((n,x)=>n+x.bytes,0)===25274237&&S.original_raw_bytes===25274237);
ck("critical projection",eq(critical,M.critical_files)&&critical.length===129&&S.critical_file_count===129&&critical.reduce((n,x)=>n+x.bytes,0)===3265114&&S.critical_raw_bytes===3265114);
const paths=["MANIFEST.json","RECOVERY_SUMMARY.json",...critical.map(x=>"critical/"+x.name),...Object.keys(M.metadata).map(x=>"metadata/"+x)];
ck("138 emitted paths",paths.length===138&&eq(paths.slice().sort(),Object.keys(c.files).sort()));
for(const p of paths){const x=F(p);ck("full bytes "+p,eq(H.textPin(x.raw),x.pin));if(p.startsWith("critical/"))ck("member join "+p,eq(x.pin,pin(records.get(p.slice(9)))));if(p.startsWith("metadata/"))ck("metadata join "+p,eq(x.pin,M.metadata[p.slice(9)]));}
ck("original metadata",Object.entries(M.original_metadata).every(([n,p])=>eq(p,M.metadata[n])));
ck("completion",eq(c.emission.complete.manifest,F("MANIFEST.json").pin)&&eq(c.emission.complete.summary,F("RECOVERY_SUMMARY.json").pin)&&eq(c.emission.complete.archive,archive)&&c.emission.files.length===138&&c.emission.chunks===755);
ck("summary and batch pins",eq(S.manifest,F("MANIFEST.json").pin)&&eq(M.batch,F("critical/BATCH_RECEIPT.json").pin));
ck("no controller failure",!records.has("CONTROLLER_FAILURE.json")&&S.original_controller_failure===null&&S.batch_present===true);

const targets=m.subjects,priorIds=c.consumption.data.consumed_source_ids,limits={timeout_seconds:1200,address_space_bytes:6442450944,jobs:1};
need("exact62",eq(targets,c.selection.data.subjects)&&targets.length===62);
ck("425 audits/1065215 source bytes",targets.reduce((n,t)=>n+t.audits.length,0)===425&&targets.reduce((n,t)=>n+t.source.bytes,0)===1065215);
ck("unique modules/identities",new Set(targets.map(t=>t.module)).size===62&&new Set(targets.map(t=>t.source.git_blob)).size===62);
need("whole1084 registry",eq(m.providers,c.registry.data)&&m.providers.length===1084&&m.provider_count===1084);
need("prior773 ledger",c.consumption.data.count===773&&priorIds.length===773&&new Set(priorIds).size===773);
ck("all targets fresh",targets.every(t=>!priorIds.includes(t.source.git_blob)&&!m.providers.some(p=>p.module===t.module||p.source.git_blob===t.source.git_blob)));
ck("unchanged limits",eq(m.limits,limits));
ck("authorization registry/ledger/selection",eq(A.accepted_registry,c.registry.pin)&&eq(A.cumulative_consumption,c.consumption.pin)&&eq(A.selection,c.selection.pin));
ck("authorization exact entry",A.run_id===String(run.id)&&A.head===run.head_sha&&A.continuation_run_number===66&&A.plan_parent==="5ec4743b7c810f5668621a0aa35191465ca451e3");
ck("authorization exact targets",A.manifest_sha256===F("critical/RESTORE_MANIFEST.json").pin.sha256&&eq(A.targets,targets.map(t=>t.source.git_blob)));
ck("authorization no replay",A.accepted_provider_invocations===0&&A.automatic_reentry_allowed===false);
ck("whole ordered restoration",eq(R.objects,m.providers.map(p=>({module:p.module,source:p.source,object:p.object,mode:"0444",provider:p.provider.kind}))));
ck("restore zero compiler/kernel",R.status==="EXACT_ACCEPTED_COPIES"&&R.accepted_compiler_invocations===0&&R.accepted_kernel_replays===0);
ck("same runtime",eq(runtime.archive,m.runtime.archive)&&eq(runtime.executable,m.runtime.executable)&&eq(runtime.hydration_receipt,m.runtime.hydration_pin)&&runtime.version_from_original===m.runtime.version&&runtime.version_probe_invocations===0);
ck("same SDK",sdk.compiler_invocations===0&&sdk.kernel_replays===0&&eq(sdk.runtime_archive,runtime.archive)&&eq(sdk.executable,runtime.executable));
const available=new Set([...m.providers.map(p=>p.module),...sdk.modules.map(p=>p.module)]),results=[],blocked=[],installed=[],dispositions=[],adoptions=[],consumed=[];
const pattern=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs;
const parse=s=>Array.from(s.matchAll(pattern),v=>({declaration:v[1],axioms:v[2]===undefined?[]:v[2].split(",").map(x=>x.trim()).filter(Boolean)}));
for(let i=0;i<targets.length;i++){
const t=targets[i],base="critical/source_"+i+"/",missing=t.imports.filter(n=>!available.has(n)),basename=t.module.split(".").at(-1);
ck("index "+i,t.index===i);
const entered=!!c.files[base+"SOURCE_CONSUMED.json"],uninvoked=!!c.files[base+"UNINVOKED.json"];
ck("exclusive entry "+i,entered!==uninvoked);
if(uninvoked){
const u=J(base+"UNINVOKED.json");
ck("exact blocked "+i,missing.length>0&&eq(u,{status:"UNINVOKED_MISSING_ACCEPTED_SUPPLIER",module:t.module,source:t.source,original_invocations:0,missing_modules:missing}));
ck("no blocked entry/object "+i,!c.files[base+"SOURCE_CONSUMED.json"]&&!c.files[base+"RECEIPT.json"]&&!records.has("source_"+i+"/"+basename+".olean"));
blocked.push(u);dispositions.push({index:i,module:t.module,source:t.source,status:"EXPLICIT_UNINVOKED",original_invocations:0,uninvoked:F(base+"UNINVOKED.json").pin,missing_modules:missing});continue;}
ck("imports available "+i,missing.length===0);
const marker=J(base+"SOURCE_CONSUMED.json"),r=J(base+"RECEIPT.json"),raw=F(base+"SOURCE.lean.txt"),out=F(base+"STDOUT.txt"),err=F(base+"STDERR.txt");
const command=["/home/runner/work/_temp/native311-runtime-52913307629/lean-4.19.0-linux/bin/lean","-j","1","-o","/home/runner/work/_temp/p196-native311-originals/source_"+i+"/"+basename+".olean",t.relative_source];
ck("whole consumed target "+i,eq(marker.target,t));
ck("consume before process "+i,marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false&&marker.unknown_outcome_requires_preservation===true&&eq(marker.command,command)&&eq(marker.limits,limits));
ck("source bytes/imports "+i,eq(raw.pin,t.source)&&eq(Array.from(raw.raw.matchAll(/^import\s+(.+)$/gm),v=>v[1].trim()).flatMap(x=>x.split(/\s+/)),t.imports));
ck("literal audits/options "+i,eq(raw.raw.match(/^#print axioms .+$/gm)||[],t.literal_ordered_audits)&&eq(raw.raw.match(/^set_option .+$/gm)||[],t.options));
ck("receipt exact source "+i,r.module===t.module&&eq(r.source,t.source)&&r.schema==="P196_SINGLE_NEW_CLOUD_ORIGINAL_V1");
ck("receipt invocation/limits "+i,r.original_invocations===1&&r.accepted_provider_invocations===0&&eq(r.limits,limits)&&Number.isFinite(r.elapsed_seconds)&&r.elapsed_seconds>=0);
ck("receipt exact streams "+i,eq(r.stdout,{bytes:out.pin.bytes,sha256:out.pin.sha256})&&eq(r.stderr,{bytes:err.pin.bytes,sha256:err.pin.sha256}));
const parsed=parse(out.raw),common={index:i,module:t.module,source:t.source,status:r.status,original_invocations:1,receipt:F(base+"RECEIPT.json").pin,consumed:F(base+"SOURCE_CONSUMED.json").pin,stdout:out.pin,stderr:err.pin,imports:t.imports};

if(r.status==="PASS"){
ck("PASS exit/object/stderr "+i,r.exit_code===0&&r.adoptable_object===true&&err.raw===""&&!out.raw.includes("sorryAx")&&!r.audit_error);
ck("ordered exact audits "+i,eq(parsed,r.printed_axioms)&&eq(parsed.map(p=>p.declaration),t.audits));
ck("only allowed axioms "+i,parsed.every(p=>p.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
const extra=out.raw.replace(pattern,"").trim();
if(i===20){const w=c.warning.data;ck("qualified exact warning20",w.status==="QUALIFIED_WARNING_ONLY_NO_RECOMPILE"&&eq(w.source,t.source)&&eq(w.receipt,F(base+"RECEIPT.json").pin)&&eq(w.stdout,out.pin)&&eq(w.candidate_object,r.candidate_object)&&eq(w.ordered_audits,parsed)&&extra===w.warning_exact.trim());}
else ck("only reports "+i,extra==="");
const member="source_"+i+"/"+basename+".olean",obj=records.get(member);
ck("same original object "+i,!!obj&&!obj.is_directory&&eq(pin(obj),r.candidate_object));
const install=J(base+"INSTALLED_SUPPLIER.json");
ck("exact installation "+i,eq(install,{module:t.module,source:t.source,object:r.candidate_object,mode:"0444",audits:parsed,accepted_provider_invocations:0}));
ck("no supplier replacement "+i,!available.has(t.module));available.add(t.module);installed.push(install);
adoptions.push({...common,object:r.candidate_object,member,printed_axioms:parsed,warning_review:i===20?c.warning.pin:null,installed_record:F(base+"INSTALLED_SUPPLIER.json").pin,proposed_provider:{module:t.module,source:t.source,imports:t.imports,object:r.candidate_object,destination:t.module.replaceAll(".","/")+".olean",provider:{kind:"original_artifact_zip_member",archive,artifact_id:artifact.id,artifact_metadata:F("metadata/ORIGINAL_ARTIFACT.json").pin,archive_git_blob_published:false,member,member_manifest:F("MANIFEST.json").pin,receipt:F(base+"RECEIPT.json").pin,receipt_mode:"native",adoptable_object_required:true,original_run:run.id,original_job:job.id,original_head:run.head_sha}}});
}else{
ck("measured rejected "+i,r.status==="REJECTED"&&r.exit_code===1&&r.adoptable_object===false&&[1,24,38,55].includes(i));
ck("no rejected installation "+i,!c.files[base+"INSTALLED_SUPPLIER.json"]);}
results.push(r);consumed.push(t.source.git_blob);dispositions.push(common);
}
ck("BATCH all results",eq(results,B.results));ck("BATCH all blocked",eq(blocked,B.blocked));
ck("BATCH uninvoked order",eq(blocked.map(r=>r.source.git_blob),B.uninvoked));ck("BATCH installed order",eq(installed,B.installed_new_suppliers));
ck("BATCH counters",B.selected_source_count===62&&B.accepted_provider_invocations===0&&B.automatic_reentry_allowed===false);
const counts={selected:62,invoked:results.length,pass:adoptions.length,rejected:results.filter(r=>r.status==="REJECTED").length,explicit_uninvoked:blocked.length,audits:adoptions.reduce((n,r)=>n+r.printed_axioms.length,0)};
ck("complete counts",eq(counts,{selected:62,invoked:13,pass:9,rejected:4,explicit_uninvoked:49,audits:106}));
ck("summary disposition joins",eq(S.raw_reported_statuses,{PASS:9,REJECTED:4})&&S.raw_reported_uninvoked_count===49);
const marked=M.members.filter(x=>/\/SOURCE_CONSUMED\.json$/.test(x.name)).map(x=>x.name);
ck("all consumption markers",marked.length===13&&eq(marked,S.original_consumption_files)&&eq(marked.slice().sort(),dispositions.filter(r=>r.original_invocations===1).map(r=>"source_"+r.index+"/SOURCE_CONSUMED.json").sort()));
ck("exact nine object members",M.members.filter(x=>/^source_\d+\/[^/]+\.olean$/.test(x.name)).length===9);
const ids=priorIds.concat(consumed),proposedRegistry=c.registry.data.concat(adoptions.map(r=>r.proposed_provider));
ck("786 ordered consumption",ids.length===786&&new Set(ids).size===786&&eq(ids.slice(0,773),priorIds));
ck("1093 proposed registry",proposedRegistry.length===1093&&new Set(proposedRegistry.map(r=>r.module)).size===1093&&eq(proposedRegistry.slice(0,1084),c.registry.data));
return{schema:"P196_ORIGINAL66_EXACT_RECONCILIATION_V1",status:failures.length?"FAILED_EVIDENCE_JOIN":"VERIFIED_PROPOSAL_PENDING_ROOT_ADOPTION",counts,checks,failures,
bindings:{manifest:F("MANIFEST.json").pin,summary:F("RECOVERY_SUMMARY.json").pin,executed_manifest:F("critical/RESTORE_MANIFEST.json").pin,batch:F("critical/BATCH_RECEIPT.json").pin,prior_registry:c.registry.pin,prior_consumption:c.consumption.pin,selection:c.selection.pin,warning_review:c.warning.pin,archive,artifact_metadata:F("metadata/ORIGINAL_ARTIFACT.json").pin},
dispositions,adoptions,proposed_registry:proposedRegistry,proposed_consumed_source_ids:ids,
scope:"Exact original text/receipt/object-member reconciliation only. No source/compiler/provider invocation, original job-log request, replay or binary download. Nine object Git identities are computed identities in the authenticated artifact, not individually published Git blobs. Future restoration requires a reviewed read-only original-artifact ZIP adapter."};}
