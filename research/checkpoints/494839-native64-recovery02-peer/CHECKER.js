function reviewRecovery02(I,P){
"use strict";
const checks=[];
function c(id,ok,detail){checks.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});}
function eq(id,a,b){c(id,P.equal(a,b),{actual:a,expected:b});}
const s=I.script.raw,w=I.workflow.raw,t=I.template.value,v=I.inverse.value;
for(const k of ["script","workflow","template","inverse","run","jobs","artifact"]){const x=I[k];eq("identity."+k,P.textPin(x.raw),x.identity);c("readback."+k,x.readback===true);}
for(const kind of ["script","workflow"]){
 const d=v[kind],old=I[kind==="script"?"parent_controller":"parent_workflow"];
 eq("inverse."+kind+".old_pin",P.textPin(d.old_text),d.old);
 eq("inverse."+kind+".new_pin",P.textPin(d.new_text),d.current);
 c("inverse."+kind+".old_whole",d.old_text===old.raw);
 c("inverse."+kind+".new_whole",d.new_text===I[kind].raw);
 eq("inverse."+kind+".regions",d.operations.length,kind==="script"?9:11);
 let text=d.old_text;
 for(const [n,o] of d.operations.entries()){
 c("inverse."+kind+".forward."+n,text.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);
 text=text.slice(0,o.offset_utf16)+o.after+text.slice(o.offset_utf16+o.before.length);
 }
 c("inverse."+kind+".forward_complete",text===d.new_text);
 for(const [n,o] of [...d.operations].reverse().entries()){
 c("inverse."+kind+".reverse."+n,text.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);
 text=text.slice(0,o.offset_utf16)+o.before+text.slice(o.offset_utf16+o.after.length);
 }
 c("inverse."+kind+".reverse_complete",text===d.old_text);
}
eq("template.whole",v.activation_template.new_value,t);
eq("template.disabled",t.status,"DISABLED_PREPARATION_TEMPLATE");
eq("template.parent",t.expected_parent,null);
eq("template.peer",t.independent_peer,null);
eq("template.script",t.script,I.script.identity);
eq("template.workflow",t.workflow,I.workflow.identity);
eq("template.policy",t.io_policy,{git_writes:0,original_endpoint_requests:0,original_job_log_requests:0,compiler_calls:0,provider_calls:0,automatic_retry:false});
const expected={original_run:52899638109,original_job:163771010839,original_head:"de643e2ee28598ec1c566d301696a7cda7c55a25",original_run_attempt:1,artifact_id:18302819255,artifact_bytes:31382091,artifact_sha256:"ff02c0dd3e7d7d425d806b7f095787b80eeee4881c84f76aabfbc7ba381f275e"};
for(const [k,x]of Object.entries(expected))eq("template.identity."+k,t[k],x);
eq("template.archive",{git_blob:"53fa2d0edde72dfe2a560acc9276f9cff02aa09f",bytes:expected.artifact_bytes,sha256:expected.artifact_sha256},t.archive);
eq("template.batch",t.batch,I.batch.identity);
eq("template.partial",t.partial_recovery,I.partial.identity);
for(const [k,label]of Object.entries({run:"ORIGINAL_RUN.json",jobs:"ORIGINAL_JOBS.json",artifact:"ORIGINAL_ARTIFACT.json"}))eq("template.metadata."+k,t.original_metadata[label],I[k].identity);
const saved=new Map(I.partial.value.preserved_entries.map(x=>[x.path,{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}]));
eq("partial.archive",saved.get("archive/NATIVE64_ORIGINAL.zip"),t.archive);
eq("partial.batch",saved.get("members/BATCH_RECEIPT.json"),t.batch);
for(const [name,p]of Object.entries(t.original_metadata))eq("partial.metadata."+name,saved.get("metadata/"+name),p);
const r=I.run.value,a=I.artifact.value,j=I.jobs.value.jobs.filter(x=>x.id===expected.original_job);
for(const[k,x]of Object.entries({id:expected.original_run,head_sha:expected.original_head,run_attempt:1,status:"completed",conclusion:"failure"}))eq("run."+k,r[k],x);
eq("job.unique",j.length,1);
for(const[k,x]of Object.entries({id:expected.original_job,run_id:expected.original_run,head_sha:expected.original_head,run_attempt:1,status:"completed",conclusion:"failure"}))eq("job."+k,j[0]?.[k],x);
for(const[k,x]of Object.entries({id:expected.artifact_id,size_in_bytes:expected.artifact_bytes,expired:false,digest:"sha256:"+expected.artifact_sha256}))eq("artifact."+k,a[k],x);
eq("artifact.run",a.workflow_run.id,expected.original_run);eq("artifact.head",a.workflow_run.head_sha,expected.original_head);
for(const [name,pin]of Object.entries({ARCHIVE_PIN:t.archive,METADATA_PINS:t.original_metadata,PARTIAL_PIN:t.partial_recovery,BATCH_PIN:t.batch})){
 const line=s.split("\n").find(x=>x.startsWith(name+"="));c("script.literal."+name,!!line);if(line)eq("script.pin."+name,JSON.parse(line.slice(name.length+1)),pin);
}

const required=[
["get_only",'method="GET"'],
["relative_path",'need(path.startswith("/") and not path.startswith("//"),"Repository-relative API path required")'],
["no_redirect",'urllib.request.build_opener(NoRedirect).open(req,timeout=180)'],
["request_bound",'need(len(data)<=maximum,"Repository response bound exceeded")'],
["blob_envelope",'value["sha"]==expected["git_blob"] and value["size"]==expected["bytes"] and value["encoding"]=="base64"'],
["blob_base64",'base64.b64decode("".join(value["content"].split()),validate=True)'],
["blob_whole_pin",'need(pin(raw)==expected,"Stored blob bytes differ")'],
["attempt",'os.environ.get("GITHUB_RUN_ATTEMPT")=="1"'],
["repository",'os.environ.get("GITHUB_REPOSITORY")==REPO'],
["exact_script",'len(sys.argv)==2 and source["git_blob"]==sys.argv[1]'],
["authorized_status",'control["status"]=="ROOT_AUTHORIZED_NATIVE64_READ_ONLY_RECOVERY02"'],
["exact_control_script",'control["script"]==source'],
["control_schema",'control["schema"]=="P196_NATIVE64_READ_ONLY_RECOVERY02_ACTIVATION_V1" and control["original_run_attempt"]==1'],
["peer_required",'need(control.get("independent_peer") is not None,"Independent peer binding required")'],
["single_parent",'[p["sha"] for p in head["parents"]]==[parent]'],
["activation_only",'len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and diff["files"][0]["sha"]==control_blob'],
["exact_workflow",'pin(workflow_raw)==control["workflow"]'],
["archive_verified",'len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST'],
["archive_bounds",'0<len(members)<=20000 and len(items)<=20000 and sum(x.file_size for x in items)<=536870912'],
["path_bound",'name and len(name)<=1024'],
["no_absolute",'not path.is_absolute()'],
["no_parent_path",'".." not in path.parts and "." not in path.parts'],
["canonical",'canonical==name and name not in names'],
["no_encrypted_symlink",'not(item.flag_bits&1) and not stat.S_ISLNK(item.external_attr>>16)'],
["empty_directories",'not item.is_dir() or item.file_size==0'],
["critical_text_bound",'sum(item.file_size for item in members if is_critical(item.filename))<=33554432'],
["fresh_output",'OUT.mkdir(parents=True,exist_ok=False)'],
["exclusive_file",'target.open("xb")'],
["stream_chunk",'piece=stream.read(65536)'],
["member_declared_bound",'count<=item.file_size'],
["member_size_exact",'count==item.file_size'],
["all_items",'for item in sorted(items,key=member_order):'],
["member_verify",'p,raw=member_pin(reader,item,keep)'],
["emitted_identity",'need(emitted==p,"Emitted member pin differs")'],
["batch_identity",'batch is None and p==BATCH_PIN and raw is not None'],
["batch_required",'need(batch is not None,"Preserved original batch missing from archive")'],
["raw_counts",'r.get("status","MISSING_STATUS")'],
["pending_qualification",'Reported source statuses remain pending independent reconciliation.'],
["unknown_403",'HTTP403 was observed during the prior Git upload; its cause is not established.'],
["canonical_false",'"canonical_adoption":False'],
["manifest_all",'"members":records,"critical_files":critical'],
["priority_missing",'"priority_stdout_missing":[x for x in PRIORITY_STDOUT if x not in names]'],
["failure_marker",'P196_RECOVERY02_STOPPED '],
["failure_raise",'        raise\n'],
["completion_marker",'log_record("COMPLETE"']
];
for(const [id,needle]of required)c("script.guard."+id,s.includes(needle));
const forbidden=["def put(", "def download(", "def download_job_log(", '"/actions/', 'method="POST"', 'method="PUT"', 'method="PATCH"', 'method="DELETE"', 'subprocess', 'os.system(', 'os.popen(', 'exec(', 'eval(', '"/git/trees"', '"/git/refs"', 'actions/checkout'];
for(const n of forbidden)c("script.absent."+n,!s.includes(n));
const paths=[...s.matchAll(/\b(?:api|request|file_at|read_blob)\(([^\n]*)/g)].map(x=>x[0]);
eq("script.request_calls",paths,[
"request(path,maximum=2097152):","api(path,maximum=2097152): return json.loads(request(path,maximum))","file_at(path,rev):",
'api("/contents/"+urllib.parse.quote(path,safe="/")+"?ref="+rev)',
"read_blob(expected):",'api("/git/blobs/"+expected["git_blob"],2*expected["bytes"]+4096)',
"file_at(CONTROL,trigger)",'api("/git/commits/"+trigger)','api("/compare/"+parent+"..."+trigger)',
"file_at(WORKFLOW,trigger)","read_blob(p) for name,p in METADATA_PINS.items()}","read_blob(PARTIAL_PIN)","read_blob(ARCHIVE_PIN)"
]);
const sourceNames=["SOURCE_CONSUMED.json","RECEIPT.json","STDOUT.txt","STDERR.txt","UNINVOKED.json","SOURCE.lean.txt","SOURCE.txt","SOURCE","INSTALLED_SUPPLIER.json"];
for(const n of sourceNames)c("critical.source."+n,s.includes('"'+n+'"'));
for(const n of ["BATCH_RECEIPT.json","CONTROLLER_FAILURE.json","AUTHORIZATION.json","RESTORE_MANIFEST.json","RESTORE_RECEIPT.json","RUNTIME.json","OFFICIAL_SDK_IMPORTS.json"])c("critical.top."+n,s.includes('"'+n+'"'));
const priority=JSON.parse(s.split("\n").find(x=>x.startsWith("PRIORITY_STDOUT=")).split("=").slice(1).join("="));
eq("priority.paths",priority,[69,2,23,42,45,47,64].map(n=>"source_"+n+"/STDOUT.txt"));
const subjects=I.selection.value.subjects;
for(const path of priority){
 const index=Number(path.match(/source_(\d+)/)[1]);const sub=subjects[index];
 const result=I.batch.value.results.find(x=>x.source.git_blob===sub.source.git_blob);
 c("priority.rejected."+index,!!result&&result.status==="REJECTED");
}
for(const n of ["CHUNK_BYTES=6144","MAX_LOG_BYTES=67108864",'size<=16384 and LOG_BYTES+size<=MAX_LOG_BYTES','"sequence":seq,"chunks":count','"offset":seq*CHUNK_BYTES','"bytes":len(piece)','hashlib.sha256(piece).hexdigest()','base64.b64encode(piece).decode("ascii")','"file_sha256":p["sha256"]','log_record("FILE_BEGIN"','log_record("FILE_END"'])c("emission."+n,s.includes(n));
c("emit_before_batch_summary",s.indexOf('emitted=emit("critical/"+item.filename,raw)')<s.indexOf('manifest={"schema":'));
c("manifest_before_complete",s.indexOf('manifest_pin=emit("MANIFEST.json"')<s.indexOf('log_record("COMPLETE"'));
c("summary_before_complete",s.indexOf('summary_pin=emit("RECOVERY_SUMMARY.json"')<s.indexOf('log_record("COMPLETE"'));
for(const n of ['permissions:\n  contents: read\n','if: github.run_attempt == 1','timeout-minutes: 25','cancel-in-progress: false','if: always()','uses: actions/upload-artifact@v4','path: \${{ runner.temp }}/p196-native64-recovery02','if-no-files-found: error','retention-days: 30','research/checkpoints/494839-native64-recovery02/ACTIVATE.json'])c("workflow."+n,w.includes(n));
for(const n of ['contents: write','actions: write','actions/checkout','workflow_dispatch','pull_request','git push','gh ','curl ','lake ','lean '])c("workflow.absent."+n,!w.includes(n));
c("workflow.source_pin",w.includes('blob = "'+I.script.identity.git_blob+'"'));
c("workflow.source_size",w.includes("assert len(data) == "+I.script.identity.bytes));
c("workflow.source_sha",w.includes('assert hashlib.sha256(data).hexdigest() == "'+I.script.identity.sha256+'"'));
c("workflow.source_git",w.includes("assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\\0' + data).hexdigest() == blob"));
c("workflow.exact_invocation",w.includes("run: python3 recover_original.py "+I.script.identity.git_blob));
eq("workflow.script_invocation_count",(w.match(/run: python3 recover_original\.py /g)||[]).length,1);

const A=I.api.value,O=I.output.value,M=I.map.value,X=I.index.value,H=I.handoff.value;
for(const key of ["api","output","map","index","handoff","author_review","author_checker","author_checks"]){const x=I[key];eq("packet.pin."+key,P.textPin(x.raw),x.identity);c("packet.readback."+key,x.readback===true);}
c("api.whole_script",A.full_source===s);c("api.whole_workflow",A.full_workflow===w);
eq("api.template",A.activation_template,t);
for(const k of ["script","workflow","template","inverse"])eq("api.current."+k,A.current[k],I[k].identity);
eq("api.parent.script",A.parent.script,I.parent_controller.identity);eq("api.parent.workflow",A.parent.workflow,I.parent_workflow.identity);
eq("api.output",A.output_contract,I.output.identity);eq("api.author_review",A.author_review,I.author_review.identity);eq("api.author_checker",A.checker,I.author_checker.identity);eq("api.author_checks",A.checks,I.author_checks.identity);
const names=[...s.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)[(:]/gm)].map(x=>x[1]);
eq("api.definitions_order",A.definitions.map(x=>x.name),names);eq("api.definitions_count",names.length,15);
for(const d of A.definitions){c("definition.range."+d.name,s.slice(d.offset_utf16,d.offset_utf16+d.full_definition.length)===d.full_definition);eq("definition.pin."+d.name,P.textPin(d.full_definition),d.pin);}
eq("activation.fill",A.root_activation.fill,["status","expected_parent","independent_peer"]);
eq("activation.status",A.root_activation.authorization_status,"ROOT_AUTHORIZED_NATIVE64_READ_ONLY_RECOVERY02");
eq("activation.path",A.root_activation.path,"research/checkpoints/494839-native64-recovery02/ACTIVATE.json");
eq("activation.index_fill",X.root_activation.fill,A.root_activation.fill);
eq("activation.index_status",X.root_activation.status,A.root_activation.authorization_status);
eq("output.priority",O.priority_stdout,priority);eq("output.raw_chunk",O.chunk_contract.raw_bytes,6144);
eq("output.chunk_fields",O.chunk_contract.each_piece_fields,["path","file_sha256","sequence","chunks","offset","bytes","sha256","base64"]);
eq("output.whole_fields",O.chunk_contract.whole_file_fields,["path","git_blob","bytes","sha256","chunks"]);
eq("output.limits",O.limits,{max_line_bytes:16384,max_log_bytes:67108864,max_critical_raw_bytes:33554432,max_archive_entries:20000,max_archive_raw_bytes:536870912});
eq("output.source_names",O.critical_paths.basenames,sourceNames);
eq("output.manifest_directories",O.all_member_manifest.includes_directories,true);
eq("output.always_upload",O.artifact.always_upload,true);
c("output.partial_not_success",O.chunk_contract.validation.includes("Do not infer success from incomplete log tails."));
c("output.unknown_adoption",O.status_scope.includes("no canonical adoption"));
eq("map.count",M.path_count,11);eq("map.entries",M.entries.length,11);eq("map.files",M.files.length,11);
eq("map.no_activation",M.activation_included,false);eq("map.no_ref",M.git_ref_updates,0);
const artifacts=["script","workflow","template","inverse","api","output","index","handoff","author_review","author_checker","author_checks"].map(k=>I[k].identity);
for(const f of M.files){
 const id={git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256};
 c("map.identity."+f.path,artifacts.some(p=>P.equal(p,id)));
 const e=M.entries.find(e=>e.path===f.path);eq("map.entry."+f.path,e,{path:f.path,mode:"100644",type:"blob",sha:f.git_blob});
 c("map.no_activation."+f.path,!f.path.endsWith("/ACTIVATE.json"));
}
for(const f of X.files)c("index.file."+f.path,M.files.some(x=>P.equal(x,f)));
for(const k of ["script","workflow","template","api","inverse","output_contract"]){const target=k==="output_contract"?"output":k;eq("handoff."+k,H[k],I[target].identity);}
eq("handoff.index",H.index,I.index.identity);

const failures=checks.filter(x=>!x.ok);
return {schema:"P196_NATIVE64_RECOVERY02_INDEPENDENT_STATIC_CHECKS_V1",scope:"Exact text, immutable metadata, inverses and output contract only; no script, archive, source, compiler, provider, workflow or ref execution.",checks,summary:{checks:checks.length,findings:failures.length},findings:failures};
}

