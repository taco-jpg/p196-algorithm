function compareNative125(raw,H){
const rows=[],canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
const check=(id,ok)=>rows.push({id,pass:!!ok}),read=n=>JSON.parse(raw[n]),pin=n=>H.pin(raw[n]),core=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const I=read("authorIndex"),A=read("author_api"),IF=read("author_interface"),M=read("author_map"),F=read("fixture_plan"),C=read("copy_plan"),U=read("authority"),T=read("transport"),R=read("runtime_readiness"),HC=read("historical_config");
const S=raw.controller,W=raw.workflow,FW=raw.fixture_worker,PW=raw.prepare_worker,AD=raw.adapter;
for(const [k,n]of Object.entries({api:"author_api",review:"author_review",interface:"author_interface",map:"author_map",controller:"controller",workflow:"workflow",authority:"authority",copy_plan:"copy_plan",template:"activation_template"}))check("index:"+k,same(I[k],pin(n)));
for(const [k,n]of Object.entries({controller:"controller",authority:"authority",fixture_plan:"fixture_plan",fixture_worker:"fixture_worker",copy_plan:"copy_plan",prepare_worker:"prepare_worker",restoration_helper:"restoration_helper",workflow:"workflow",disabled_template:"activation_template",controller_inverse:"controller_inverse",workflow_inverse:"workflow_inverse"}))check("interface:"+k,same(IF.pins[k],pin(n)));
for(const k of ["pure_preparation_recipe","carrier_scope","historical_config","metadata_materialization","intake_map","adapter","donor_restorer","transport","runtime_readiness","checker_source_index","checker_runtime_record","fixture_plan","fixture_worker"])check("copy-plan:"+k,same(C[k],pin(k)));
check("api:interface",same(A.compact_interface,pin("author_interface"))&&same(A.activation_interface,IF));
check("api:map",same(A.physical_map,pin("author_map")));check("api:review",same(A.author_review,pin("author_review")));
for(const [k,n]of Object.entries({adapter:"adapter",donor:"donor_restorer",pure_recipe:"pure_preparation_recipe",fixtures16:"fixtures16",regressions17:"regressions17"}))check("api:retained:"+k,same(A.retained_original_sources[k],pin(n)));
check("disabled:authority",U.status==="DISABLED_PENDING_ROOT_FREEZE"&&U.execution_authorized===false&&U.target_execution_authorized===false&&U.checker_execution_authorized===false);
check("disabled:controller",S.includes('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"')&&S.includes('need(PLAN_STATUS=="ROOT_FROZEN_COPY125_PREPARATION"'));
const template=read("activation_template");check("disabled:template",template.status==="DISABLED_PENDING_ROOT_FREEZE"&&template.stage_commit===null&&template.target_execution_authorized===false);
check("stage:no-activation",M.activation_file_included===false&&!M.entries.some(e=>e.path===IF.activation_path));
check("stage:143-unique",M.count===143&&M.entries.length===143&&new Set(M.entries.map(e=>e.path)).size===143);
for(const[i,e]of M.entries.entries())check("stage:path:"+i,e.mode==="100644"&&e.type==="blob"&&/^[a-f0-9]{40}$/.test(e.sha)&&/^[a-f0-9]{64}$/.test(e.sha256)&&e.bytes>=0&&!e.path.startsWith("/")&&!e.path.split("/").some(v=>["",".",".."].includes(v))&&(e.path.startsWith(IF.root+"/")||e.path===IF.workflow_path));
const entries=new Map(M.entries.map(e=>[e.path,e]));
for(const[i,r]of F.files.entries()){const e=entries.get(IF.root+"/fixture_inputs/"+r.root+"/"+r.path);check("stage:fixture:"+i,!!e&&e.sha===r.pin.git_blob&&e.bytes===r.pin.bytes&&e.sha256===r.pin.sha256);}
check("fixture:counts",F.files.length===114&&new Set(F.files.map(r=>r.pin.git_blob)).size===100&&F.files.reduce((s,r)=>s+r.pin.bytes,0)===14395615);
for(const t of F.tests){check("fixture:test-source:"+t.id,same(t.pin,pin(t.id)));check("fixture:inventory:"+t.id,(raw[t.id].match(/^\s+def test_/gm)||[]).length===t.expected_tests);}
check("fixture:exact-counts",same(F.tests.map(t=>[t.id,t.expected_tests]),[["fixtures16",16],["regressions17",17]]));
check("fixture:authority-tests",same(F.tests,U.tests));

for(const[k,n]of Object.entries({controller:"controller",fixture_worker:"fixture_worker",prepare_worker:"prepare_worker",restorer:"restoration_helper"})){
 const c=A.function_contracts[k],s=raw[n];check("contract:source:"+k,same(c.source,pin(n)));
 check("contract:inventory:"+k,same([...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>m[1]),c.functions.map(f=>f.name)));
 for(const f of c.functions){const starts=[...s.matchAll(/^def [^\n]+/gm)].filter(m=>m[0]===f.signature).map(m=>m.index);check("contract:body:"+k+":"+f.name,starts.length===1&&same(H.pin(s.slice(starts[0],starts[0]+f.whole_body.bytes)),f.whole_body));}
}
check("restorer:literal-embedded",S.includes(raw.restoration_helper));
for(const[k,bn,an]of[["controller_inverse","full_before","full_after"],["workflow_inverse","original_source","current_source"]]){
 const v=read(k),before=v[bn],after=v[an];check("inverse:selected:"+k,after===(k==="controller_inverse"?S:W));
 check("inverse:before-pin:"+k,same(H.pin(before),v.before||v.parent));check("inverse:after-pin:"+k,same(H.pin(after),v.after||v.current));
 let f=before;for(const[i,o]of v.operations.entries()){check("inverse:forward-slot:"+k+":"+i,f.slice(o.offset,o.offset+o.before.length)===o.before);f=f.slice(0,o.offset)+o.after+f.slice(o.offset+o.before.length);}check("inverse:forward-whole:"+k,f===after);
 let r=after;for(const[i,o]of[...v.operations].reverse().entries()){check("inverse:reverse-slot:"+k+":"+i,r.slice(o.offset,o.offset+o.after.length)===o.after);r=r.slice(0,o.offset)+o.before+r.slice(o.offset+o.after.length);}check("inverse:reverse-whole:"+k,r===before);
}
check("transport:124",T.provider_count===124&&T.rows.length===124&&new Set(T.rows.map(r=>r.module)).size===124);
check("transport:order",T.topological_order.length===124&&new Set(T.topological_order).size===124&&T.topological_order.every(m=>T.rows.some(r=>r.module===m)));
check("transport:raw-totals",T.rows.reduce((s,r)=>s+r.raw_source.bytes,0)===1481532&&T.rows.reduce((s,r)=>s+r.raw_object.bytes,0)===97609120);
check("transport:90-carriers",T.physical_git_inputs.length===90&&new Set(T.physical_git_inputs.map(p=>p.pin.git_blob)).size===90);
check("transport:categories",same(T.categories,{original334_actions:84,historical_physical_carriers:38,individual_accepted_archives:2,m203_ordinary_git_files:0}));
check("transport:no-ordinary-file",T.rows.every(r=>r.source_transport.kind!=="ordinary_git_file"&&r.object_transport.kind!=="ordinary_git_file"));
const paths=[],base="/workspace/scratch/5c8c105226cc/fresh_restore";
for(const[i,r]of T.rows.entries()){check("transport:provider-pin:"+i,same(core(r.selected_record.source),core(r.raw_source))&&same(core(r.selected_record.object),core(r.raw_object))&&same(r.imports,r.selected_record.imports));paths.push(base+"/providers124/sources/"+r.module.replaceAll(".","/")+".lean",base+"/providers124/lib/"+r.module.replaceAll(".","/")+".olean");}
const localModule="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth";paths.push(base+"/local_verified_f894/sources/"+localModule.replaceAll(".","/")+".lean",base+"/local_verified_f894/lib/"+localModule.replaceAll(".","/")+".olean");
check("runtime:1497",R.records.length===1476&&R.official_checker_source_records.length===21&&R.failures.length===0);
check("runtime:zero-execution",R.lean_invocations===0&&R.checker_invocations===0&&R.provider_builds===0&&R.provider_replays===0);
const sdk=R.records.filter(r=>r.actual.path.startsWith(R.toolchain+"/")),checker=R.records.filter(r=>r.actual.path.startsWith(R.checker_root+"/"));
check("runtime:1475-plus-one",sdk.length===1475&&checker.length===1);check("runtime:checker-pin",checker.length===1&&same(core(checker[0].actual),C.checker_archive.object));
const all=[...R.records,...R.official_checker_source_records];
check("runtime:unique-paths",new Set(all.map(r=>r.actual.path)).size===1497);
check("runtime:metadata",all.every(r=>r.pass===true&&r.actual.path.startsWith(base+"/")&&Number.isInteger(r.actual.permissions)&&r.actual.bytes>=0&&/^[a-f0-9]{40}$/.test(r.actual.git_blob)&&/^[a-f0-9]{64}$/.test(r.actual.sha256)));
paths.push(...all.map(r=>r.actual.path));check("restoration:1747-unique",paths.length===1747&&new Set(paths).size===1747);
check("restoration:no-consumption-context",paths.every(p=>!p.includes("/local_first_entry_consumption/")&&!p.includes("/contexts/")));
check("limits:largest-provider-file",Math.max(...T.rows.map(r=>r.raw_object.bytes),C.local_f894_object.bytes)<33554432);

check("preparer:unchanged-adapter",same(HC.adapter_pin,pin("adapter"))&&same(HC.source_repair.helper_pin,pin("source_successor_helper"))&&same(HC.provider_finalizer.pin,pin("provider_finalizer")));
check("preparer:old-nine-reuse",!!HC.targets["646137"].original_pure_evidence&&Object.keys(HC.targets["646137"].original_pure_evidence).length===2&&AD.includes('reuse=D.get("original_pure_evidence")')&&AD.includes('if reuse is not None:'));
check("preparer:local-helper",same(HC.targets["646137"].local_provider.helper_pin,pin("local_provider_helper")));check("preparer:custody-helper",same(HC.source_repair.files.custody_helper.pin,pin("custody_helper")));
check("preparer:public-calls",same([...PW.matchAll(/\bA\.([A-Za-z_]\w*)\(/g)].map(m=>m[1]),["configuration","prepare"]));
check("preparer:253-files",PW.includes('len(ready["context_files"])==253')&&PW.includes('len(ready["source_paths"])==3'));
check("preparer:no-native-result",PW.includes('ready["native_actions"]==ready["provider_builds"]==ready["provider_replays"]==0')&&PW.includes('not EVENTS and not CONSUMPTION.exists()'));
check("preparer:before-after",PW.includes('for row in fixture["files"]:')&&PW.includes('for row in restoration["files"]:')&&PW.includes('for path,row in protected.items():'));
check("boundary:no-process",/event\s*==\s*"subprocess\.Popen"/.test(FW)&&PW.includes('event=="subprocess.Popen"'));
check("boundary:no-network",FW.includes('event.startswith("socket.")')&&PW.includes('event.startswith("socket.")'));
check("boundary:no-consumption",PW.includes('inside(p,CONSUMPTION)'));
check("boundary:context-report-only",PW.includes('return path==report or inside(path,allowed_root) or path==allowed_root.parent'));
check("control:order",S.indexOf('results=[run_suite(')<S.indexOf('restoration=restore_copy125(copy_plan)')&&S.indexOf('restoration=restore_copy125(copy_plan)')<S.indexOf('receipt,actual=run_prepare_worker()'));
check("control:fixture-cache-boundary",S.includes('not CONSUMPTION.exists() and not FRESH_RESTORE.exists(),"Fixture crossed'));
check("control:ready-pin",S.includes('identity(ready_path.read_bytes())==actual["ready"]'));
check("control:process-sites",same([...S.matchAll(/subprocess\.Popen\(([^,\n]*)/g)].map(m=>m[1].trim()),["argv",'["zstd"',"argv"]));
check("control:no-donor-instance",!/\bO\.Run\(/.test(S)&&!/\b(?:O|R)\.execute\(/.test(S)&&["decode_historical","zip_member","accepted_zip","restore_one"].every(n=>S.includes("types.MethodType(O.Run."+n+",self)")));
check("control:re-import",S.indexOf("import re")>=0&&S.indexOf("import re")<S.indexOf('if __name__=="__main__"'));
check("control:process-count-claims",S.includes('"python_worker_processes":3')&&S.includes('"zstd_data_decompression_processes":1'));
check("control:no-retry",W.includes("cancel-in-progress: false")&&S.includes('"automatic_retry":False'));
check("activation:sole-parent-file",S.includes('[p["sha"] for p in commit["parents"]]==[stage]')&&S.includes('len(commit["files"])==1')&&S.includes('commit["files"][0]["status"]=="added"'));
check("activation:run-attempt-one",S.includes('os.environ["GITHUB_RUN_NUMBER"]=="1"')&&S.includes('os.environ["GITHUB_RUN_ATTEMPT"]=="1"')&&W.includes('os.environ["GITHUB_RUN_NUMBER"]=="1"'));
check("activation:push-main",W.includes("branches: [main]")&&W.includes("paths:\n      - "+IF.activation_path)&&W.includes("actions: read")&&W.includes("contents: read"));
check("activation:seven-files",IF.stage_files.length===7);
check("activation:no-native",C.native_entry_authorized===false&&IF.scope.target_entries.length===0&&IF.activation.target_execution_authorized===false);
check("freeze:authority-two-fields",same(IF.freeze[0].fields,{status:{before:"DISABLED_PENDING_ROOT_FREEZE",after:"ROOT_FROZEN_COPY125_PREPARATION"},execution_authorized:{before:false,after:true}}));
check("workflow:evidence",W.includes("if: always()")&&W.includes("include-hidden-files: true")&&W.includes("if-no-files-found: error")&&W.includes("/workspace/scratch/5c8c105226cc/"));
const E=read("read_only_evidence");
for(const[i,spec]of[C.checker_archive,C.original334_archive].entries()){const a=E.artifact_responses[i].artifacts.find(x=>x.id===(spec.id||spec.artifact_id));check("live:artifact:"+i,!!a&&a.expired===false&&a.size_in_bytes===spec.bytes&&a.digest==="sha256:"+spec.sha256&&a.workflow_run.id===spec.run_id&&a.workflow_run.head_sha===spec.head&&(!spec.name||a.name===spec.name));}
check("regression:three-probes",(raw.regressions17.match(/self\.ready_count_probe\(/g)||[]).length===3);
check("regression:before-entry",raw.regressions17.includes('mock.patch.object(\n       A,"pairs",side_effect=ReachedPairs)')&&AD.indexOf('    pairs(D,providers)\n',AD.indexOf("def run("))<AD.indexOf("    CONSUMPTION.mkdir",AD.indexOf("def run(")));
const documentation_findings=A.execution_boundary.target_run_function_calls===0?[{id:"API_BOUNDARY_FIXTURE_RUN_GATE_PROBES",severity:"documentation-only",path:"execution_boundary.target_run_function_calls",observed:0,required_qualification:"Three unchanged synthetic regression A.run gate probes all stop before consumption or LocalRun. Actual preparation A.run calls and all compiler/checker/target entries remain zero.",control_change_required:false}]:[];
return {schema:"P196_ROOT972_COPY125_INDEPENDENT_STATIC_COMPARISON_V1",status:rows.every(r=>r.pass)?"PASS_STATIC_COMPARISONS_WITH_DOCUMENTATION_QUALIFICATION":"STATIC_COMPARISON_FINDINGS",comparisons:rows.length,failed:rows.filter(r=>!r.pass).length,failures:rows.filter(r=>!r.pass),documentation_findings,rows,execution:{python_controls:0,fixture_tests:0,regression_tests:0,restoration:0,preparation:0,compiler:0,checker:0,workflow:0,artifact_binary_downloads:0}};
}
return compareNative125;
