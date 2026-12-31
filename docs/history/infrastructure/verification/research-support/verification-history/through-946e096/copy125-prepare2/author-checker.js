function verifyCopy125Prepare2(C,H){
const checks=[];function sort(x){if(Array.isArray(x))return x.map(sort);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]));return x;}
const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),check=(label,ok)=>checks.push({label,pass:!!ok});
const core=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
function block(s,n){const p=s.indexOf("def "+n+"(");if(p<0)throw Error("missing "+n);const r=/\n(?=def |class |if __name__)/g;r.lastIndex=p+1;return s.slice(p,r.exec(s)?.index??s.length).trimEnd();}
function inverse(x,label){let f=x.before;for(const[i,o]of x.operations.entries()){check(label+" forward "+i,f.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);}check(label+" whole forward",f===x.after);let r=x.after;for(const[i,o]of [...x.operations].reverse().entries()){check(label+" reverse "+i,r.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);r=r.slice(0,o.offset_utf16)+o.before+r.slice(o.offset_utf16+o.after.length);}check(label+" whole reverse",r===x.before);}
const F=C.files;for(const[k,v]of Object.entries(F))check("raw identity "+k,eq(H.textPin(v.raw),v.pin));
const c=F.controller.raw,p=F.parent_controller.raw,A=JSON.parse(F.authority.raw),P=JSON.parse(F.copy_plan.raw),T=JSON.parse(F.input_plan.raw),E=JSON.parse(F.original33_reuse.raw),R=JSON.parse(F.raw_routes.raw),oldP=JSON.parse(F.parent_copy_plan.raw),oldA=JSON.parse(F.parent_authority.raw);
inverse(C.controller_inverse,"controller");inverse(C.workflow_inverse,"workflow");inverse({before:C.restorer_inverse.old_source,after:C.restorer_inverse.new_source,operations:C.restorer_inverse.operations},"restorer");
check("controller exact inverse binding",C.controller_inverse.before===p&&C.controller_inverse.after===c);
check("workflow exact inverse binding",C.workflow_inverse.before===F.parent_workflow.raw&&C.workflow_inverse.after===F.workflow.raw);
for(const n of C.controller_inverse.unchanged_top_level_functions)check("literal old body "+n,block(c,n)===block(p,n));
check("literal final handler",c.slice(c.lastIndexOf('if __name__'))===p.slice(p.lastIndexOf('if __name__')));
for(const n of ["reuse_original33","prepare2_raw_routes"])check("whole helper "+n,block(c,n)===block(F.helpers.raw,n));
check("whole current restorer",block(c,"restore_copy125")===F.restorer.raw.trimEnd()&&C.restorer_inverse.new_source===F.restorer.raw);
check("whole old restorer",block(p,"restore_copy125")===C.restorer_inverse.old_source.trimEnd());
check("disabled authority",A.status==="DISABLED_PENDING_COMPLETE_CONTROL_PEER"&&A.execution_authorized===false);
check("disabled controller",c.includes('PLAN_STATUS="DISABLED_PENDING_COMPLETE_CONTROL_PEER"'));
check("new task",A.task===P.task&&A.task==="root494839-root972-copy125-prepare2");
check("separate workflow",A.workflow_path===".github/workflows/research-root972-copy125-prepare2-once.yml");
check("separate activation",A.activation_path==="research/checkpoints/494839-root972-copy125-prepare2/ACTIVATE.json");
check("no native authority",A.target_execution_authorized===false&&A.checker_execution_authorized===false&&P.native_entry_authorized===false);
const constants={PLAN_PIN:"input_plan",WORKER_PIN:"fixture_worker",COPY_PLAN_PIN:"copy_plan",PREPARE_WORKER_PIN:"prepare_worker",AUTHORITY_PIN:"authority",RESTORATION_HELPER_PIN:"restorer",MEASURED_HELPERS_PIN:"helpers",RAW_ROUTES_PIN:"raw_routes",ORIGINAL33_REUSE_PIN:"original33_reuse"};
for(const[k,v]of Object.entries(constants)){const m=c.match(new RegExp("^"+k+"=(.*)$","m"));check("constant "+k,!!m&&eq(JSON.parse(m[1]),F[v].pin));}
for(const[k,v]of Object.entries({fixture_plan:"input_plan",fixture_worker:"fixture_worker",copy_plan:"copy_plan",prepare_worker:"prepare_worker",restoration_helper:"restorer",measured_helpers:"helpers",raw_routes:"raw_routes",original33_reuse:"original33_reuse"}))check("authority "+k,eq(A[k],F[v].pin));
for(const[k,v]of Object.entries({fixture_plan:"input_plan",fixture_worker:"fixture_worker",measured_helpers:"helpers",raw_route_override:"raw_routes",original33_reuse:"original33_reuse"}))check("copyplan "+k,eq(P[k],F[v].pin));
const policy=JSON.parse(c.match(/^POLICY=(.*)$/m)[1].replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false"));
check("policy exact",eq(policy,A.policy));check("one worker zero fixtures",policy.python_workers===1&&policy.fixture_workers===0&&policy.reused_original_fixture_tests===33);
for(const k of ["memory_bytes","output_file_bytes","concurrent_workers","automatic_retry"])check("unchanged limit "+k,eq(policy[k],oldA.policy[k]));
for(const k of ["source_compiler_calls","provider_compiler_calls","checker_calls"])check("zero native "+k,policy[k]===0&&A[k]===0&&P.execution_policy[k]===0);
for(const k of ["pure_preparation_recipe","carrier_scope","historical_config","metadata_materialization","intake_map","adapter","donor_restorer","transport","runtime_readiness","checker_source_index","checker_runtime_record","checker_archive","original334_metadata","original334_archive","local_f894_carrier","local_f894_object","official_sdk","roots","transport_policy","historical_authority_qualification"])check("literal plan dependency "+k,eq(P[k],oldP[k]));
check("unchanged prepare worker",eq(F.prepare_worker.pin,oldA.prepare_worker));
check("unchanged test worker",eq(F.fixture_worker.pin,oldA.fixture_worker));
const main=block(c,"main");check("no suite rerun",!/\brun_suite\s*\(/.test(main));
check("ordered reuse hydrate restore",main.indexOf("results=reuse_original33")<main.indexOf("inputs=hydrate")&&main.indexOf("inputs=hydrate")<main.indexOf("restoration=restore_copy125"));
check("new helper no native call",!/(subprocess\.|os\.system|\.exec\(|\.run\(|exec\(|eval\()/.test(F.helpers.raw));
const transport=JSON.parse(F.transport.raw),matrix=JSON.parse(F.schema_matrix.raw),decoded=JSON.parse(F.raw_receipt.raw);
check("original donor",eq(R.original_donor,F.donor.pin)&&eq(P.donor_restorer,F.donor.pin));
check("original transport",eq(R.original_transport,F.transport.pin)&&eq(P.transport,F.transport.pin));
check("124 original rows",transport.rows.length===124&&transport.provider_count===124);
const modules=["P196.Actual196BSecondNongrowingRootOneGrowingRestriction","P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness"];
check("two exact modules",eq(R.rows.map(x=>x.module),modules)&&decoded.length===2&&matrix.length===10);
for(const r of R.rows){const row=transport.rows.find(x=>x.module===r.module),d=decoded.find(x=>x.module===r.module),m=matrix.find(x=>x.module===r.module);
check("whole original row "+r.module,eq(row,r.original_row));
check("raw object "+r.module,eq(core(row.raw_object),r.raw_object)&&eq(core(d.object),r.raw_object)&&eq(core(m.raw),r.raw_object));
check("original carrier "+r.module,eq(core(d.carrier),core(m.carrier))&&eq(core(d.carrier),core(row.object_transport.physical[0])));
check("original schema "+r.module,d.schema===m.schema&&m.schema===r.original_schema&&m.schema!=="p196.hosted-registry-recovery.complete-prefix-capture.v1");
check("whole decoded receipt "+r.module,eq(d,r.decoded_record));check("original member "+r.module,d.member===m.member&&m.member===row.object_transport.member);}
check("eight supported rows",matrix.filter(x=>!modules.includes(x.module)).length===8&&matrix.filter(x=>!modules.includes(x.module)).every(x=>x.schema==="p196.hosted-registry-recovery.complete-prefix-capture.v1"));
const rest=block(c,"restore_copy125");for(const s of ['self.original_restore_one=types.MethodType(O.Run.restore_one,self)','need(row==selected["original_row"]','if kind=="object":','raw=blob(selected["raw_object"])','checked(raw,core_pin(row["raw_object"]))','return self.original_restore_one(row,kind)','set(adapter.raw_restored)==set(raw_routes)'])check("raw-route guard "+s,rest.includes(s));
check("old schema rejection preserved",F.donor.raw.includes('document["schema"] == "p196.hosted-registry-recovery.complete-prefix-capture.v1"'));
const inv=JSON.parse(F.inventory.raw),review=JSON.parse(F.root_review.raw);
check("original20",inv.raw_files===20&&inv.files.length===20&&inv.raw_bytes===163201&&inv.all_raw_blobs_published===true);
check("original failure retained",review.status==="THIRTY_THREE_TESTS_PASS_RESTORATION_REJECTED"&&review.ready===false);
check("original ids",E.run===inv.run&&E.run===review.run&&E.run===52952967906&&E.job===163946887642&&E.head===inv.head&&E.head===review.head);
check("original fixtures bound",eq(E.input_plan,F.input_plan.pin)&&eq(E.fixture_worker,F.fixture_worker.pin));
check("17 exact members",E.members.length===17&&new Set(E.members.map(x=>x.path)).size===17);
for(const r of E.members){const original=inv.files.find(x=>x.path===r.path);check("inventory member "+r.path,!!original&&eq(core(original),r.pin));check("raw member "+r.path,eq(H.textPin(C.original_members[r.path]),r.pin));}
const act=JSON.parse(C.original_members["ACTIVATE.json"]),cu=JSON.parse(C.original_members["ACTIVATION_CUSTODY.json"]);
check("original activation",eq(act.controller,F.parent_controller.pin)&&eq(act.authority,F.parent_authority.pin)&&eq(act.workflow,F.parent_workflow.pin)&&act.stage_commit===E.stage);
check("original activation custody",cu.run.id===E.run&&cu.run.head_sha===E.head&&cu.commit.sha===E.head&&eq(cu.commit.parents.map(x=>x.sha),[E.stage]));
const failure=JSON.parse(C.original_members["CONTROLLER_FAILURE.json"]);
check("actual schema error",failure.error==="Original JSON file-carrier schema differs"&&failure.error_type==="VerificationError"&&failure.ready===false&&eq(failure.targets_entered,[]));
for(const[i,s]of E.suites.entries()){const prefix=s.id+"/",r=JSON.parse(C.original_members[prefix+"RECEIPT.json"]),v=JSON.parse(C.original_members[prefix+"RESULT.json"]),p=JSON.parse(C.original_members[prefix+"PYTHON_FIXTURE_PROCESS_STARTED.json"]);
check("suite source "+s.id,eq(s.test_source,T.tests[i].pin)&&eq(r.test_source,s.test_source)&&eq(v.test_source,s.test_source)&&eq(p.test_source,s.test_source));
check("suite PASS "+s.id,r.status==="PASS_FIXTURES_ONLY"&&v.status==="PASS_FIXTURES_ONLY"&&r.python_exit_code===0&&r.timed_out===false&&v.tests_run===s.expected_tests&&v.expected_tests===s.expected_tests);
check("all test names "+s.id,eq(v.tests,s.expected_test_names)&&v.tests.length===s.expected_tests);
for(const k of ["boundary_rejections","errors","failures","input_integrity_errors","skipped"])check("empty "+k+" "+s.id,eq(v[k],[]));
for(const[k,n]of Object.entries({result:"RESULT.json",stdout:"STDOUT.txt",stderr:"STDERR.txt"}))check("stream "+s.id+" "+k,eq(H.textPin(C.original_members[prefix+n]),r[k]));
check("process marker "+s.id,eq(p.argv.slice(5,7),["--suite",s.id])&&p.argv[2].endsWith("/p196-root972-copy125-prepare1-52952967906/FIXTURE_WORKER.py"));
const q=review.fixture_receipts.find(x=>x.suite===s.id);check("Root qualification "+s.id,eq(q.receipt,H.textPin(C.original_members[prefix+"RECEIPT.json"]))&&eq(q.result,H.textPin(C.original_members[prefix+"RESULT.json"])));}
check("historical synthetic probes qualified",E.original_synthetic_probes.includes("three synthetic A.run probes"));
check("original33 reused only",E.counts.tests_previously_passed===33&&E.counts.fixture_processes_in_prepare2===0&&P.counts.original_fixture_tests_reused===33&&P.counts.python_fixture_tests===0&&P.counts.python_regression_tests===0);
const w=F.workflow.raw;check("new workflow route only",w.includes("research/checkpoints/494839-root972-copy125-prepare2/ACTIVATE.json")&&!w.includes("root972-copy125-prepare1"));
check("workflow controller",w.includes("CONTROLLER_PIN="+JSON.stringify(F.controller.pin)));
check("no checkout",!w.includes("actions/checkout"));check("first attempt only",w.includes('GITHUB_RUN_ATTEMPT"]=="1"')&&w.includes('GITHUB_RUN_NUMBER"]=="1"'));
check("unchanged workflow budget",w.includes("timeout-minutes: 60"));
for(const s of ['need(a==expected','[p["sha"] for p in commit["parents"]]==[stage]','len(commit["files"])==1','commit["files"][0]["status"]=="added"','run["run_attempt"]==run["run_number"]==1'])check("activation gate "+s,block(c,"activation_guard").includes(s));
const failures=checks.filter(x=>!x.pass);return{schema:"P196_COPY125_PREPARE2_AUTHOR_STATIC_CHECKS_V1",status:failures.length?"FINDINGS":"PASS_STATIC_ONLY",checks,counts:{comparisons:checks.length,findings:failures.length},failures,control_execution:false,source_compiler_calls:0,provider_compiler_calls:0,checker_calls:0,qualification:"JavaScript text/data comparisons only; no reviewed Python/controller/archive/fixture or target execution."};
}