function reviewData233(files,bindings,nativeRunner,H) {
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail}),eq=(a,b)=>H.canon(a)===H.canon(b);
 const worker=files["DATA_EXPORTER.py"],workflow=files["WORKFLOW.yml.txt"],helper=files["PUBLIC_EVIDENCE_EXPORT.py"];
 const oldWorker=files["reference/DATA229_EXPORTER.py"],oldWorkflow=files["reference/DATA229_WORKFLOW.yml.txt"];
 const delta=JSON.parse(files["EXACT_DATA_DELTA.json"]);
 const template=JSON.parse(files["ACTIVATION.TEMPLATE.json"]),oldTemplate=JSON.parse(files["reference/DATA229_ACTIVATION.TEMPLATE.json"]);
 for(const row of bindings)add("whole-body:"+row.path,eq(H.fingerprint(files[row.path]),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode}),row);
 add("fourteen-current-bodies",Object.keys(files).length===14,"all14 published raw texts");
 for(const [name,body,pin] of [["worker",worker,"6a47570ee73435cb7d5ab89db38a3b924672d826"],["workflow",workflow,"8239929a705493fbeb4f286cf336d994066e7843"],["helper",helper,"fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa"],["baseline-worker",oldWorker,"3344be6a294b0b6160545d055cb736faae14cb1e"],["baseline-workflow",oldWorkflow,"e5f98afa841446542138f1f4b7d61136a8ea2b6a"],["baseline-review",files["reference/DATA229_GENUINE_REVIEW.json"],"2e6854f477e6a12b461740f7203c046db6b766fc"]])
   add("exact-authority:"+name,H.fingerprint(body).git_blob_sha1===pin,pin);
 function apply(body,groups,inverse,kind) {
   for(const g of inverse?[...groups].reverse():groups) {
     const a=inverse?g.after:g.before,b=inverse?g.before:g.after,count=body.split(a).length-1;
     add(kind+":"+(inverse?"inverse":"forward")+":"+g.label,count===g.count,{expected:g.count,actual:count});
     if(count!==g.count)throw Error("Ambiguous current delta "+g.label);
     body=body.split(a).join(b);
   }
   return body;
 }
 add("worker-five-groups",delta.worker_operations.length===5,"no unlisted executable edit");
 add("workflow-four-groups",delta.workflow_operations.length===4,"no unlisted workflow edit");
 add("whole-worker-forward",apply(oldWorker,delta.worker_operations,false,"worker")===worker,"whole exact executed229 to current233");
 add("whole-worker-inverse",apply(worker,delta.worker_operations,true,"worker")===oldWorker,"whole exact current233 to executed229");
 add("whole-workflow-forward",apply(oldWorkflow,delta.workflow_operations,false,"workflow")===workflow,"whole exact workflow");
 add("whole-workflow-inverse",apply(workflow,delta.workflow_operations,true,"workflow")===oldWorkflow,"whole exact workflow");
 const changed=Array.from(new Set([...Object.keys(template),...Object.keys(oldTemplate)])).filter(k=>!eq(template[k],oldTemplate[k]));
 const expectedFields=["schema","scopes","approved_controller_sha256","approved_workflow_sha256","exact_original_specs"];
 add("five-template-changes",eq(changed,expectedFields)&&eq(delta.template_changed_fields,expectedFields),changed);
 for(const k of Object.keys(oldTemplate).filter(k=>!expectedFields.includes(k)))add("unchanged-template-field:"+k,eq(template[k],oldTemplate[k]),k);
 const spec=JSON.parse(worker.slice(worker.indexOf("SPECS = ")+8,worker.indexOf("\nHELPER_SHA256")).trim()),one=spec["233"];
 add("sole233-spec",eq(Object.keys(spec),["233"]),"one fixed failed original scope");
 add("fixed-file-equals-code",eq(spec,JSON.parse(files["FIXED_ORIGINAL_ARTIFACTS.json"])),"whole public fixed specification");
 add("template-spec-equals-code",eq(spec,template.exact_original_specs),"exact original artifact contract");
 add("delta-spec-equals-code",eq(one,delta.original_spec),"all fixed ids and complete excerpt");
 const expected={run_id:52545538974,job_id:162574153765,head:"cd31ba0129f19ae26045630b5d9ba45247ee63a5",artifact_id:18154497639,artifact_bytes:1470172,artifact_sha256:"36cf361ae7a05d8fa409b93c34547687759e5ee4d432e4cbc932983349a281cd",workflow_path:".github/workflows/p196-small-three-triple-nine-first-exit-core.yml",runner_sha256:"ab3fdc250327823aa491c26e212566e671c06b2fc57586619ac4226f385fb5f3",targets:["OneEightLow111SmallThreeTripleNineExit"],conclusion:"failure"};
 for(const [k,v] of Object.entries(expected))add("fixed-original233:"+k,eq(one[k],v),v);
 add("original-native-runner-held-identity",H.fingerprint(nativeRunner).sha256===one.runner_sha256&&H.fingerprint(nativeRunner).git_blob_sha1==="c42cd10c0ea42c2fc57161eb6e69e0b57a1a88b1","held frozen233 controller only; original artifact not fetched");
 add("expected-failed-log-path",one.extra_public_log.path==="logs/01_OneEightLow111SmallThreeTripleNineExit_compile.log",one.extra_public_log.path);
 add("expected-raw-log-bytes",one.extra_public_log.expected_bytes===6075,"raw ZIP member size");
 const rawHook=files["reference/ORIGINAL233_FAILURE_HOOK.json"];
 const token=rawHook.match(/"log_excerpt"\s*:\s*("(?:\\.|[^"\\])*")/s);
 if(!token)throw Error("Expected exact public excerpt string");
 const excerpt=JSON.parse(token[1]),known=one.extra_public_log.public_text_without_final_line_endings;
 add("complete-known-excerpt",excerpt.replace(/[\r\n]+$/,"")===known,"only final CR/LF stripped");
 add("excerpt-utf8-byte-count",H.fingerprint(known).bytes===6074,"6074 UTF8 bytes");
 add("excerpt-character-count",known.length===5723,"5723 JavaScript UTF16 code units; no astral characters in the exact excerpt");
 for(const [k,n] of [["returncode",1],["source_log_bytes_read",6075],["source_log_bytes_total",6075]])
   add("preserved-hook:"+k,new RegExp('"'+k+'"\\s*:\\s*'+n+'(?=\\s*[,}])').test(rawHook),n);
 add("hook-not-truncated",/"excerpt_truncated"\s*:\s*false/.test(rawHook),"full public excerpt");
 add("failed-return-one-guard",worker.includes('matching[0]["returncode"] == 1, "ORIGINAL_FAILED_LOG_STAGE"'),"same executed229 return1 check");
 add("actual-extra-from-zip",worker.includes('extra = members[row["path"]]'),"no synthetic raw log");
 add("raw-extra-pin-join",worker.includes('identity[key] == matching[0]["log"][key]')&&worker.includes('for key in ("bytes", "sha256")')&&worker.includes('identity["bytes"] == row["expected_bytes"]'),"actual receipt pin plus fixed6075 bytes");
 add("only-final-line-ending-trim",worker.includes('extra.decode("utf-8").rstrip("\\r\\n") ==')&&worker.includes('row["public_text_without_final_line_endings"]'),"raw member remains unchanged");
 add("raw-extra-export",worker.includes('"base64": base64.b64encode(extra).decode("ascii")'),"actual complete6075 raw bytes encoded");
 const normalized=s=>s.replaceAll("DATA233","DATA229").replaceAll("p196-data233-","p196-data229-");
 function span(s,a,b){const start=s.indexOf(a),end=s.indexOf(b,start+a.length);if(start<0||end<0)throw Error("Missing protected span "+a);return s.slice(start,end);}
 const spans=[
 ["api","def get_api(path):","def archive_bytes(spec):"],
 ["archive","def archive_bytes(spec):","def main():"],
 ["zip","    members, total = {}, 0","    original = members[\"LEAN_VERIFICATION.json\"]"],
 ["receipt-and-targets","    original = members[\"LEAN_VERIFICATION.json\"]","    helper_scope = "],
 ["helper-and-extra","    helper_scope = ","    print(\"P196_DATA"],
 ["failed-extra","    if \"extra_public_log\" in spec:","    print(\"P196_DATA"],
 ["failure-handler",'if __name__ == "__main__":',null]
 ];
 for(const [name,a,b] of spans){const n=b?span(worker,a,b):worker.slice(worker.indexOf(a)),o=b?span(oldWorker,a,b):oldWorker.slice(oldWorker.indexOf(a));add("unchanged-protected:"+name,normalized(n)===o,{current:H.fingerprint(n),baseline:H.fingerprint(o)});}
 add("readonly-api",!worker.includes('method="POST"')&&!worker.includes('method="PUT"')&&!worker.includes('method="PATCH"'),"GET-only fixed metadata/archive paths");
 add("redirect-token-isolation",worker.includes('redirected = urllib.request.Request(location, headers={"User-Agent": "P196-existing-artifact-DATA233"})'),"no GitHub Authorization header at signed storage");
 add("exact-zip-digest",worker.includes('len(data) == spec["artifact_bytes"]')&&worker.includes('hashlib.sha256(data).hexdigest() == spec["artifact_sha256"]'),"complete original ZIP bound before extraction");
 add("zip-member-bound",worker.includes('len(z.infolist()) <= 256')&&worker.includes("MAX = 32 * 1024 * 1024"),"256 members and32MiB raw size");
 add("zip-path-and-type",worker.includes('".." not in path.parts')&&worker.includes("stat.S_IFMT(mode) in (0, stat.S_IFREG)")&&worker.includes('str(path) not in members'),"no traversal, symlink, or duplicate regular member");
 add("raw-receipt-kept",worker.includes('original = members["LEAN_VERIFICATION.json"]')&&worker.includes('"original_receipt": digest(original)'),"raw original receipt digest preserved; no new ns reconstruction");
 add("no-accepted-failed-component",worker.includes('report["accepted_modules"] == [] and report["component_verified_prefix"] == []'),"failure evidence cannot become component admission");
 add("no-native-runner-execution",worker.includes("tree = ast.parse(native_source.decode(\"utf-8\"))")&&worker.includes("targets = ast.literal_eval(nodes[0])"),"authenticate and parse TARGETS only");
 add("no-provider-export",worker.includes('require(not (set(spec["targets"]) & set(provider_modules)), "NO_PROVIDER_EXPORT")'),"helper sees selected target only");
 add("helper-whole-pin",H.fingerprint(helper).sha256==="8ad6dd0ebf3f35571492f8942f0e88b3ff19e8020734906d6b05fec3f53487ac","exact genuine reviewed V1 helper");
 add("helper-wire-bounds",helper.includes("16 * 1024 * 1024, 600000, 32768")&&helper.includes("deadline = tt.monotonic() + 10.0"),"unchanged cooperative10s/16MiB wire gate");
 add("helper-surgical-redaction",helper.includes('public_text = public_text[:start] + replacement + public_text[end:]')&&helper.includes('"original_url_sha256"'),"only signed URL string spans change; original/public identities retained");
 add("helper-signal-propagation",(helper.match(/type\((?:error|fallback_error)\).__name__ == "StoppedBySignal"/g)||[]).length===2,"both ordinary and nested fallback retain cancellation");
 for(const [key,value] of [["enabled",false],["activation_id",null],["approved_preparation_commit",null],["current_data_review_pin",null],["task",null],["approved_task_id",null],["native_runs",0],["provider_runs",0],["git_writes",0]])
   add("disabled-current-authority:"+key,template[key]===value,key);
 add("current797-exact-guard",worker.includes('task["agentNumber"] == 797 and task["owner"] == "bowen"'),"historical516 not impersonated");
 add("nonempty-task-guard",worker.includes('bool(task["taskId"].strip())')&&worker.includes('bool(ACTIVATION["approved_task_id"].strip())'),"nonempty matching task id");
 add("active-unexpired-current-claim",worker.includes('task["status"] == "active" and task["resultEventId"] is None')&&worker.includes('time.time() * 1000 < task["expiresAt"]'),"fresh Root claim required at execution");
 add("explicit-no-admission",worker.includes('"component_admission": False'),"DATA recovery only");
 add("workflow-owned-branch",workflow.includes("      - p196-custody/f86-v163-recovery"),"existing authorized branch");
 add("workflow-one-trigger",workflow.includes("      - research/checkpoints/existing-artifact-data233/ACTIVATION.json"),"fresh exact activation path");
 add("workflow-read-permissions",workflow.includes("permissions:\n  contents: read\n  actions: read"),"permissions unchanged");
 add("workflow-single-scope",workflow.includes('scope: ["233"]'),"no target broadening");
 add("workflow-current-worker-pin",(workflow.match(new RegExp(H.fingerprint(worker).sha256,"g"))||[]).length===2,"whole worker hash at fetch and activation join");
 add("workflow-current-helper-pin",(workflow.match(new RegExp(H.fingerprint(helper).sha256,"g"))||[]).length===2,"whole helper hash at fetch and activation join");
 add("template-workflow-pin",template.approved_workflow_sha256===H.fingerprint(workflow).sha256,"exact current workflow");
 add("workflow-5-and-4-minute",workflow.includes("timeout-minutes: 5")&&workflow.includes("timeout-minutes: 4"),"unchanged outer limits");
 add("no-new-native-subprocess-facility",!/^import .*subprocess/m.test(worker)&&!worker.includes("subprocess.")&&!worker.includes("os.execv"),"no Lean/provider/controller command");
 add("original-whole-cost-pending",delta.whole_wrapper_seconds===null&&delta.leaf_not_whole==="8.845073793","leaf not treated as complete wrapper charge");
 add("historical-accounting-unknown",delta.exact_total_seconds===null&&delta.old70705==="INTERRUPTED_UNKNOWN","exact total stays unknown");
 add("api-reset-deferral",delta.launch_deferral.includes("rate limit0/reset1798557392")&&delta.launch_deferral.includes("Do not launch DATA233 before"),"metadata preserves real DATA231 failure and Root deferral");
 return {schema:"p196-data233-independent-current-comparisons-v1",status:checks.every(x=>x.pass)?"PASS_CURRENT_DATA_CONTROLS":"FAILED",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,old_suites:0,exporter_execution:0,helper_execution:0,artifact_download:0,native:0,provider:0,python:0,ref_mutation:0};
}
