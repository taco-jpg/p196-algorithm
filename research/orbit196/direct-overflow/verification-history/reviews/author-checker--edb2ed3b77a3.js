return function checkRecovery(I,H){
const rows=[],add=(id,ok,detail)=>rows.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});
const stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),F=I.files;
for(const[n,f]of Object.entries(F)){const got=H.pin(f.body);for(const k of["git_blob","sha256","bytes"])add("identity."+n+"."+k,got[k]===f.pin[k]);}
const C=F.controller.body,W=F.workflow.body,P=JSON.parse(F.plan.body),A=JSON.parse(F.activation_template.body),D=JSON.parse(F.exact_delta.body),E=I.expected_original;
function fn(s,name,kind="def"){const m=new RegExp("^"+kind+" "+name+"\\b","m").exec(s);if(!m)throw Error("Missing "+name);const r=s.slice(m.index),n=/\n(?=def |class |if __name__)/.exec(r.slice(1));return(n?r.slice(0,n.index+1):r).trimEnd()+"\n";}
for(const[name,body]of Object.entries(I.function_reuse))if(name!=="validate_members")add("reuse."+name,fn(C,name,name==="NoRedirect"?"class":"def")===body);
const expectedValidator=I.function_reuse.validate_members.replace(D.zip_count_delta.old,D.zip_count_delta.new);
add("zip.exact_one_clause_delta",fn(C,"validate_members")===expectedValidator);
add("zip.unknown_count_explicit",P.original.expected_file_count===null&&C.includes("EXPECTED_FILES=None"));
for(const text of ["item.orig_filename==name","canonical not in names","not stat.S_ISLNK(mode)","not(item.flag_bits&1)","Archive file/parent collision","sum(x.file_size for x in items)<=33554432","0<=item.file_size<=16777216"])add("zip.retained."+text,C.includes(text));
function apply(s,edits,reverse){let out="",at=0;for(const e of edits){const p=reverse?e.new_offset:e.old_offset,a=reverse?e.new:e.old,b=reverse?e.old:e.new;if(p<at||s.slice(p,p+a.length)!==a)throw Error("Patch mismatch");out+=s.slice(at,p)+b;at=p+a.length;}return out+s.slice(at);}
for(const[k,oldName,newName]of[["controller","original_controller","controller"],["workflow","original_workflow","workflow"]]){
 add("delta."+k+".pins",eq(D.changes[k].original,F[oldName].pin)&&eq(D.changes[k].selected,F[newName].pin));
 add("delta."+k+".forward",apply(F[oldName].body,D.changes[k].edits,false)===F[newName].body);
 add("delta."+k+".inverse",apply(F[newName].body,D.changes[k].edits,true)===F[oldName].body);
}
const getJSON=(s,key)=>JSON.parse(new RegExp("^"+key+"=(.+)$","m").exec(s)[1]);
add("pin.controller_plan",eq(getJSON(C,"PLAN_PIN"),F.plan.pin));
add("pin.workflow_bootstrap",eq(JSON.parse(/EXPECTED=(\{[^\n]+\})/.exec(W)[1]),F.controller.pin));
add("pin.workflow_cli",W.includes("run: python3 -B capture_verified.py "+F.controller.pin.git_blob));
add("pin.disabled_template",eq(A.script,F.controller.pin)&&eq(A.plan,F.plan.pin)&&eq(A.workflow,F.workflow.pin));
add("activation.disabled",A.independent_peer===null&&A.expected_parent===null&&A.status==="DISABLED_AWAITING_ROOT_REVIEW_AND_EXACT_PARENT");
for(const k of["run","job","head","run_attempt","artifact","archive_bytes","archive_sha256"])add("original."+k,P.original[k]===E[k]);
add("original.report_pin",eq(P.original.expected_report,E.report));
add("original.no_log_refetch",P.original.terminal_log_refetch===false&&P.original.terminal_log_already_acquired_by_root===true);
const globals={RUN:E.run,JOB:E.job,HEAD:E.head,ARTIFACT:E.artifact,SIZE:E.archive_bytes,DIGEST:E.archive_sha256};
for(const[k,v]of Object.entries(globals))add("global."+k,getJSON(C,k)===v);
add("selection.exact14",P.selections.length===14&&eq(getJSON(C,"SELECTORS"),P.selections.map(r=>[r.role,r.unique_component_suffix])));
add("selection.distinct_roles_paths",new Set(P.selections.map(r=>r.role)).size===14&&new Set(P.selections.map(r=>r.unique_component_suffix)).size===14);
add("selection.stage_table",eq(getJSON(C,"STAGE_LOGS"),P.stages)&&P.stages.length===4);
add("selection.stage_order",eq(P.stages.map(r=>r.kind),["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
const module=P.original.target_module;
for(const s of P.stages)add("selection.stage."+s.kind,s.label.startsWith("01_"+module+"_")&&P.selections.some(r=>r.role==="stage_"+s.kind&&r.unique_component_suffix.endsWith("/"+s.log_path)));
add("selection.object_copies",P.selections.find(r=>r.role==="accepted_object").unique_component_suffix.includes("/evidence/objects/")&&P.selections.find(r=>r.role==="work_object").unique_component_suffix.includes("/work/objects/"));
add("selection.no_directory_glob",P.selections.every(r=>!/[?*]/.test(r.unique_component_suffix)));
add("scope.no_native_or_shell_import",!/\b(import subprocess|from subprocess|os\.system|os\.popen|subprocess\.|exec\(|eval\(|chmod\(|chown\()/.test(C));
add("scope.GET_only",!/\bmethod\s*=\s*["'](?:POST|PUT|PATCH|DELETE)["']/.test(C));
add("scope.no_job_log_endpoint",!(/\b(?:api|request)\([^\n]*\/logs/.test(C))&&!C.includes('"/rerun"'));
add("scope.single_download_call",(C.match(/^\s*archive_raw=download\(\)$/gm)||[]).length===1);
add("scope.download_budget",C.includes('DOWNLOAD_CAPTURE["artifact_api_requests"]==1'));
add("scope.token_stripped_on_signed_request",fn(C,"download").includes('urllib.request.Request(url)')&&!fn(C,"download").includes('urllib.request.Request(url,headers'));
add("scope.plan_IO",eq(P.io_policy,{git_writes:0,original_artifact_download_requests:1,original_job_log_requests:0,compiler_calls:0,provider_calls:0,runtime_calls:0,test_calls:0,target_calls:0,automatic_retry:false}));
add("workflow.readonly",W.includes("permissions:\n  contents: read\n  actions: read\n")&&!/^\s*(?:contents|actions):\s*write\s*$/m.test(W));
add("workflow.first_attempt",W.includes("if: github.run_attempt == 1")&&W.includes('GITHUB_RUN_NUMBER"]=="1"')&&W.includes('GITHUB_RUN_ATTEMPT"]=="1"'));
add("workflow.always_preserves",W.includes("if: always()")&&W.includes("actions/upload-artifact@v4")&&W.includes("if-no-files-found: error"));
add("workflow.unique_trigger",W.includes(P.control.only_added_activation)&&W.includes("branches: [main]"));
for(const text of [
 'control==expected','event["before"]==parent and event["after"]==trigger',
 '[p["sha"] for p in head["parents"]]==[parent]',
 'len(diff["files"])==1','diff["files"][0]["status"]=="added"',
 'peer["status"]=="PASS_HOSTED646137_VERIFIED_RECOVERY_REVIEW"',
 'peer["script"]==source','peer["workflow"]==workflow_pin','peer["plan"]==PLAN_PIN',
 '(PACKET+"/CAPTURE.py",source)','(PACKET+"/PLAN.json",PLAN_PIN)'
])add("guard."+text,C.includes(text));
add("archive.saved_before_inspection",C.indexOf('archive_pin=save_local("archive/HOSTED646137_VERIFIED_ORIGINAL.zip",archive_raw)')<C.indexOf('with zipfile.ZipFile(io.BytesIO(archive_raw)) as reader:'));
add("archive.validation_before_selection",C.indexOf("validate_members(items)",C.indexOf("def main():"))<C.indexOf("choose_and_bind(reader,items,plan)",C.indexOf("def main():")));
add("compression.standard_zlib",C.includes("packed=zlib.compress(raw,9)")&&!C.includes("gzip.compress"));
add("compression.raw_and_packed_pins",C.includes('original_pin=pin(raw)')&&C.includes('"compressed":compressed_pin'));
add("compression.exact_alias_bytes",C.includes('row["raw"]==selected[canonical["role"]]["raw"]'));
add("compression.all_before_emit",C.indexOf("total_compressed<=MAX_COMPRESSED_BYTES")<C.indexOf("for line in frames:\n        LOG_BYTES"));
add("compression.controlled_cap",C.includes("projected<=MAX_LOG_BYTES")&&P.limits.controlled_terminal_bytes===524288);
add("compression.total_and_file_cap",P.limits.total_emitted_compressed_bytes===262144&&P.limits.compressed_bytes_per_file===262144&&C.includes('all(p["compressed"]["bytes"]<=262144 for p in payloads)'));
add("compression.no_raw_report_b64",C.includes("block=packed[")&&C.includes("base64.b64encode(block)")&&!C.includes("base64.b64encode(raw)"));
add("compression.receiver_limits",F.root_inflate_adapter.body.includes("record.compressed.bytes<=262144")&&F.root_inflate_adapter.body.includes("limit<=16777216")&&P.limits.member_raw_bytes===16777216);
add("compression.chunk_compatibility",P.limits.base64_chunk_raw_bytes===6144&&Math.ceil(6144/3)*4<=65536&&Math.ceil(262144/6144)<=128);
add("compression.complete_summary",C.includes('framed("COMPLETE",complete)')&&C.includes('compressed_payload("manifest","MANIFEST.json",manifest_raw)')&&C.includes('compressed_payload("summary","RECOVERY_SUMMARY.json",summary_raw)'));
for(const text of [
 'completion["result"]','completion["source_consumption"]','report["source_consumption"]["pin"]',
 'report["authority_rebind"]["pin"]','marker["authority_rebind"]',
 'row["log"]','objects[0]','modules[0]["compiled_object"]','preflight["report"]',
 'observation["report"]','observation["completion"]','observation["source_consumption"]',
 'observation["process"]==process'
])add("original_link."+text,C.includes(text));
add("regression.original359_not_run",C.includes('regression["check_count"]==359')&&C.includes('len(regression["checks"])==359')&&C.includes('all(c["ok"] is True for c in regression["checks"])')&&!C.includes("receipt_source_regression.py"));
add("stage.original_exact_paths",F.original_stage_runner.body.includes('self.evidence / "logs" / (label + ".log")')&&F.original_stage_runner.body.includes("stderr=subprocess.STDOUT")&&F.original_selected_adapter.body.includes('base + "_default_same_object_replay"'));
add("object.original_finalizer",F.original_finalizer.body.includes('self.evidence / "objects" / module_path(module, ".olean")')&&F.original_selected_adapter.body.includes('r["logical_git_blob"]'));
function suffix(names,s){if(s.startsWith("/")||s.includes("\\")||s.includes(":")||s.split("/").some(p=>!p||p==="."||p===".."))throw Error("invalid");const m=names.filter(n=>n===s||n.endsWith("/"+s));if(m.length!==1)throw Error("absent or ambiguous");return m[0];}
function fixture(id,action,accept){let ok=false;try{action();ok=accept;}catch(e){ok=!accept;}add("contract_fixture."+id,ok);}
const suff=P.selections[0].unique_component_suffix;
fixture("exact_suffix",()=>suffix([suff],suff),true);
fixture("full_common_parent",()=>suffix(["workspace/scratch/5c8c105226cc/"+suff],suff),true);
fixture("missing",()=>suffix(["other/report.json"],suff),false);
fixture("duplicate_suffix",()=>suffix(["a/"+suff,"b/"+suff],suff),false);
fixture("component_boundary",()=>suffix(["x"+suff],suff),false);
fixture("traversal",()=>suffix(["a/../b"],"a/../b"),false);
fixture("absolute",()=>suffix(["/root/file"],"/root/file"),false);
fixture("backslash",()=>suffix(["a\\b"],"a\\b"),false);
fixture("colon",()=>suffix(["a:b"],"a:b"),false);
const mut={...P.original,archive_sha256:"0".repeat(64)};
add("contract_fixture.changed_archive_identity",!eq(mut,P.original));
const failed=rows.filter(r=>!r.ok);
return {schema:"p196-hosted646-verified-recovery-author-result-v1",checks:rows.length,failed:failed.length,results:rows,
 qualification:"Actually executed pure V8 identity/delta/source-binding checks and ten isolated selection/identity contract fixtures. No Python syntax execution, original archive/log acquisition, native/provider/test/target replay, workflow activation or ref operation."};
};