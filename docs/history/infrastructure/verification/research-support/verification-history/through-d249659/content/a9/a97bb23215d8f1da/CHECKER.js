return (() => {
"use strict";
const H=new Function(I.hash_helper)();
const rows=[];
const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
function sort(v){return Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;}
const ck=(name,ok,detail=null)=>{rows.push({name,pass:!!ok,detail});};
const F=I.files, body=k=>F[k].body, obj=k=>JSON.parse(body(k)), pin=k=>F[k].pin;
const rawKey=k=>"source_repair:"+k;
const C=obj("selected_config"),B=obj("baseline_config"),D=obj("selected_delta");
const a=body("selected_adapter"),old=body("baseline_adapter"),helper=body("selected_helper");
const source=body(rawKey("source")),oldSource=body(rawKey("historical_source"));
const target=obj(rawKey("selected_target")),oldTarget=obj(rawKey("historical_target"));
const oldPlan=obj(rawKey("historical_plan")),plan=obj(rawKey("selected_plan"));
const sourceId="f894740007f227d4f45507d8b9ca9620a8dc8d90";
const oldId="d7906c60f590e3eb9247b76359cfa139627065ed";
const module="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth";
const known={
 selected_adapter:"d220e0387776dd04b7270584a28fc893848c4c25",
 selected_helper:"d4ab034308ef7223ed14ed7fc00b0aad089493bc",
 selected_config:"82d3965216df9bf6cdaef77d5840cc999fde6300",
 selected_delta:"b0b5f351290f905dc84b1227fc02ba88ad80b7f9",
 baseline_adapter:"6b0b95913e04f38548c43a0b91869aa3848bed24",
 baseline_helper:"fae70f5e208f8cba347c3f0a69ca42e6e604543e",
 baseline_config:"e0358985849beca4ebf924b54e09be84c7539322"
};
for(const[k,id]of Object.entries(known)){
 ck("selected exact identity "+k,eq(H.pin(body(k)),pin(k))&&pin(k).git_blob===id);
}
const prior=obj("baseline_review_report");
ck("completed original control peer reused",prior.failed===0&&prior.passed===484);
ck("exact ten adapter changes",D.edits.length===10);
let forward=old;
for(const e of D.edits){
 ck("forward unique "+e.id,forward.split(e.before).length===2);
 forward=forward.replace(e.before,e.after);
}
ck("complete adapter forward",forward===a);
let inverse=a;
for(const e of [...D.edits].reverse()){
 ck("inverse unique "+e.id,inverse.split(e.after).length===2);
 inverse=inverse.replace(e.after,e.before);
}
ck("complete adapter inverse",inverse===old);
ck("delta original and selected bindings",eq(D.baseline,pin("baseline_adapter"))&&eq(D.selected,pin("selected_adapter")));
ck("entire execute finalize run main literal",a.slice(a.indexOf("    def execute(self):"))===old.slice(old.indexOf("    def execute(self):")));
ck("fresh source only",D.original_consumed_source===oldId&&D.selected_source===sourceId);
ck("same helper and limits",eq(D.source_repair_helper,pin("selected_helper"))&&eq(D.resources,C.limits)&&eq(C.limits,B.limits));
ck("zero new execution in delta",D.native_actions===0&&D.provider_replays===0);
const W1="/workspace/scratch/5c8c105226cc/local_firstentry_d790_v1";
const W2="/workspace/scratch/5c8c105226cc/local_firstentry_d790_v2";
const changed=new Set(["adapter_pin","current","qualification","runtime_readiness","source_repair","targets"]);
ck("same top-level configuration keys",eq(Object.keys(C).sort(),Object.keys(B).sort()));
for(const k of Object.keys(C))if(!changed.has(k))ck("unchanged config "+k,eq(C[k],B[k]));
ck("original packet paths only relocate",eq(C.targets,JSON.parse(JSON.stringify(B.targets).split(W1).join(W2))));
ck("runtime metadata only relocates",eq(C.runtime_readiness,JSON.parse(JSON.stringify(B.runtime_readiness).split(W1).join(W2))));
ck("selected adapter/helper pins",eq(C.adapter_pin,pin("selected_adapter"))&&eq(C.source_repair.helper_pin,pin("selected_helper")));
ck("singleton same module",eq(C.selection_order,["d790"])&&eq(Object.keys(C.targets),["d790"])&&a.includes('"source":"'+sourceId+'"'));
ck("Root invocation and disabled CI retained",C.invocation_owner==="/root"&&C.ci_route==="HELD_DISABLED_UNCHANGED"&&C.automatic_target_iteration===false);
for(const k of ["registry","global_consumption","active_selection"])ck("unchanged current "+k,eq(C.current[k],B.current[k]));
for(const k of Object.keys(C.current))ck("current input binding "+k,eq(C.current[k].pin,pin("current:"+k)));
for(const[k,r]of Object.entries(C.source_repair.files)){
 ck("full repair input binding "+k,eq(r.pin,pin(rawKey(k))));
 ck("safe repair relative path "+k,!r.path.startsWith("/")&&!r.path.split("/").some(x=>x===".."||x==="."||x===""));
}
for(const k of Object.keys(B.source_repair.files)){
 const map={source:"historical_source",selected_plan:"historical_plan",selected_target:"historical_target"};
 const selected=map[k]||k;
 ck("original input identity retained "+k,eq(B.source_repair.files[k].pin,C.source_repair.files[selected].pin));
}
const repair=obj(rawKey("repair_delta"));
ck("repair exact original and successor pins",eq(repair.original_source,H.pin(oldSource))&&eq(repair.selected_source,H.pin(source)));
ck("repair exactly three insertions",repair.edits.length===3&&eq(repair.edits.map(x=>x.original_line),[271,357,437]));
let lines=oldSource.match(/[^\n]*\n|[^\n]+$/g)||[];
for(const e of [...repair.edits].reverse()){
 ck("original proof site "+e.original_line,lines[e.original_line-1]===e.before+"\n");
 lines[e.original_line-1]=e.after+"\n";
}
ck("exact selected three-line source",lines.join("")===source);
lines=source.match(/[^\n]*\n|[^\n]+$/g)||[];
for(let j=repair.edits.length-1;j>=0;j--){
 const e=repair.edits[j],i=e.original_line-1+j,after=(e.after+"\n").match(/[^\n]*\n|[^\n]+$/g)||[];
 ck("inverse source site "+e.original_line,eq(lines.slice(i,i+after.length),after));
 lines.splice(i,after.length,e.before+"\n");
}
ck("exact source inverse",lines.join("")===oldSource);
ck("consumed old source permanent",repair.original_source_consumed===true&&repair.original_reentry_allowed===false);
let expected=JSON.parse(JSON.stringify(oldPlan));
expected.targets[0].source=pin(rawKey("source"));
expected.source_successor={original_plan:pin(rawKey("historical_plan")),original_source:pin(rawKey("historical_source")),
 exact_repair:pin(rawKey("repair_delta")),status:"FRESH_UNENTERED_SOURCE_AFTER_THREE_ACTUAL_LOCAL_Q_WIDTH_ERRORS",
 original_source_consumed:true,original_reentry_allowed:false,distinct_successor_peer:"PENDING"};
ck("whole source-only plan transformation",eq(plan,expected));
ck("literal 124 whole rows",Object.keys(plan.providers).length===124&&eq(plan.providers,oldPlan.providers));
ck("literal graph and order",eq(plan.graph,oldPlan.graph)&&eq(plan.topological_order,oldPlan.topological_order));
ck("125 nodes 193 project edges no pending",plan.node_count===125&&plan.project_import_edges===193&&plan.pending_provider_count===0&&Object.keys(plan.pending_providers).length===0);
ck("whole full/imported audits unchanged",body(rawKey("audit"))===body("baseline_audit")&&body(rawKey("imported_axiom"))===body("baseline_imported_axiom"));
const scope="Original complete Root365/0+12 source/API review is retained for consumed d790. Exact f894 three-line definitional proof repair has the additive distinct Root18/0 review153a2064. Public contracts, both audits, source0/imported2/full2 queries, imports and all124 providers remain literal.";
expected=JSON.parse(JSON.stringify(oldTarget));
expected.source_pin=[pin(rawKey("source")).bytes,pin(rawKey("source")).sha256];
expected.source_git_sha1=sourceId;
expected.source_plan_git_sha1=pin(rawKey("selected_plan")).git_blob;
expected.source_review_scope=scope;
expected.source_successor={original_source:pin(rawKey("historical_source")),selected_source:pin(rawKey("source")),
 exact_delta:pin(rawKey("repair_delta")),distinct_repair_peer:pin(rawKey("repair_peer")),
 original_whole_source_peer:"335bb0bf1b94f525e85cdab264996c7c9914fd35",
 original_failed_outcome:pin(rawKey("original_file_LEAN_VERIFICATION.json")),
 original_source_entry:pin(rawKey("original_file_source_consumption.json")),original_reentry_allowed:false};
ck("complete exact target descriptor",eq(target,expected));
ck("query contract remains 0 0 2 2",eq([target.source_queries.length,0,target.imported_axiom_queries.length,target.audit_queries.length],[0,0,2,2]));
ck("two full literal declarations no predicate",target.literal_declarations===2&&target.predicate_declarations===0);
ck("four gate order",eq(target.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
ck("no inferred activation",target.enabled===false&&target.activation_authority==="NONE_UNACTIVATED_REVIEW_REQUIRED");
const E=obj(rawKey("original_export")),R=obj(rawKey("original_file_LEAN_VERIFICATION.json")),completion=obj(rawKey("original_file_COMPLETION.json"));
const entry=obj(rawKey("original_file_source_consumption.json")),session=obj(rawKey("original_file_ROOT_ORIGINAL_SESSION.json"));
const later=["default_replay","imported_axiom_audit","full_literal_audit"];
const expectedPaths=["COMPLETION.json","LEAN_VERIFICATION.json","LOCAL_EXCEPTION.txt",
 "logs/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_compile.log","original_pure/PREPARATION.json",
 "original_pure/PREPARATION_TESTS.log","resources/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_compile.json",
 "source/P196/Direct196Overflow/BFiveNineTenFifteenFourSixth.lean","source/audits/BFiveNineTenFifteenFourSixthFullAudit.lean",
 "source/audits/BFiveNineTenFifteenFourSixthImportedAxioms.lean","source_consumption.json","ROOT_ORIGINAL_SESSION.json"];
ck("all twelve original texts",E.files.length===12&&eq(E.files.map(x=>x.path).sort(),expectedPaths.sort()));
for(const r of E.files){
 const k=rawKey("original_file_"+r.path),p={bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob};
 ck("original failure text identity "+r.path,eq(pin(k),p)&&eq(H.pin(body(k)),p));
}
ck("original report and completion binding",eq(E.report,pin(rawKey("original_file_LEAN_VERIFICATION.json")))&&eq(completion.result,E.report));
ck("original actual failure truth",R.status==="FAILED_OR_INCOMPLETE_PRESERVED"&&completion.status===R.status&&completion.accepted===false);
ck("only one failed stage",R.stages.length===1&&completion.started_stages===1&&completion.actual_stages===1);
const st=R.stages[0];
ck("exact first stage failure",st.kind==="compile"&&st.status==="FAILED_ACTUAL_STAGE"&&st.started===true&&st.returncode===1&&st.timed_out===false&&st.stage_elapsed_seconds==="6.867902898");
ck("later stages explicitly not run",eq(R.not_run_required_stages,later)&&eq(completion.not_run_stages,later));
ck("no old admission or generated object",R.canonical_pool_admission===false&&R.accepted_modules.length===0&&R.generated_objects_preserved.length===0);
ck("old entry source and module",entry.source===oldId&&entry.module===module&&entry.automatic_reentry_allowed===false);
ck("old entry original controls",eq(entry.adapter,pin("baseline_adapter"))&&eq(entry.config,pin("baseline_config")));
ck("failure entry binding",eq(R.source_consumption.pin,pin(rawKey("original_file_source_consumption.json")))&&eq(completion.source_consumption,R.source_consumption.pin));
const log=body(rawKey("original_file_logs/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_compile.log"));
ck("exact three reported lines",log.split(": error:").length-1===3&&[271,357,437].every(n=>log.includes(":"+n+":")));
ck("exact original session",session.session_id===44640&&session.original_completion_return.exit_code===1&&session.source===oldId&&session.accepted===false&&session.later_three==="NOT_RUN");
ck("original elapsed observations",session.whole_seconds==="13.937521405"&&session.compile_seconds==="6.867902898");
const rp=obj(rawKey("repair_peer"));
ck("genuine distinct repair peer",rp.reviewer==="Root972; distinct from repair author"&&rp.passed===18&&rp.failed===0&&rp.checks.length===18&&rp.checks.every(x=>x.pass===true));
ck("repair peer exact selected bindings",eq(rp.selected_source,pin(rawKey("source")))&&eq(rp.selected_plan,pin(rawKey("selected_plan")))&&eq(rp.original_failure,E.report));
ck("repair peer source-only status",rp.status==="SOURCE_ONLY_REPAIR_PEER_CLOSED_UNCOMPILED"&&rp.native_entries===0);
const author=obj(rawKey("repair_packet"));
ck("original author packet exact",eq(author.selected_source,pin(rawKey("source")))&&eq(author.selected_plan,pin(rawKey("selected_plan")))&&author.passed===26&&author.failed===0&&author.files.length===7);
for(const r of author.files)ck("literal author payload "+r.path,eq(pin(rawKey("repair_author_"+r.path)),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
const union=obj("current:consumed"),global=obj("current:global_consumption"),registry=obj("current:registry"),active=obj("current:active_selection"),owner=obj("current:owner_snapshot");
const ids=union.consumed_source_ids,gids=global.consumed_source_ids,local=union.local_actual_entries.map(x=>x.source);
const oldUnion=obj("baseline_current_consumed");
ck("current count 761",ids.length===761&&new Set(ids).size===761&&union.count===761);
ck("literal global 756",gids.length===756&&new Set(gids).size===756&&global.count===756&&global.automatic_reentry_allowed===false);
ck("literal five local entries",eq(local,["bef9e986b1492d774274e3febf196b1e97e9e4a7","3c9a58a9b06971dcd8228fa4a5c798704f44dbde","5a810e0f284330b9b08299990785dd83349735ea","e1b0000cbe677da2b3cf47d6563ce20d5a7b899b",oldId]));
ck("original four local rows preserved",eq(union.local_actual_entries.slice(0,4),oldUnion.local_actual_entries));
ck("exact observed union",eq([...new Set([...gids,...local])].sort(),[...ids].sort()));
ck("old source consumed new absent",ids.includes(oldId)&&!ids.includes(sourceId)&&union.automatic_reentry_allowed===false&&union.native_entries===0);
ck("current scope exact selected source",union.source===sourceId&&union.source_peer===pin(rawKey("repair_peer")).git_blob&&union.schema==="p196-root972-fresh-f894-current-consumption-overlay-v1");
ck("current immutable authority joins",eq(union.global_registry,pin("current:registry"))&&eq(union.global_consumption,pin("current:global_consumption"))&&eq(union.current_owner_snapshot,pin("current:owner_snapshot"))&&eq(union.active_native62_selection,pin("current:active_selection")));
ck("actual public reservation",body("current:reservation").includes("Root972 reserves one original local attempt for fresh proof-only successor "+sourceId+","));
ck("current owner identity and date",owner.id===8219860240&&owner.updated_at===union.current_owner_updated_at);
ck("current registry and selection sizes",registry.length===1073&&active.counts.subjects===71&&active.subjects.length===71);
ck("fresh source absent registry",!registry.some(r=>r.module===module||r.source?.git_blob===sourceId));
ck("fresh source absent selected71",!active.subjects.some(r=>r.module===module||r.source?.git_blob===sourceId));
const d790row=union.local_actual_entries[4];
ck("new consumed row binds actual failure",eq(d790row.original_outcome,E.report)&&eq(d790row.source_entry,pin(rawKey("original_file_source_consumption.json")))&&d790row.session===44640&&d790row.later_stages==="NOT_RUN");
ck("helper keeps historical original validator",helper.includes('H.select(historical,ROOT,P,original_spec,need,pin,exact,safe,read,consumption)')&&helper.includes('H.exact_plan(new_plan,read(P/"SELECTED124_DEPENDENCY_PLAN.json"),raw,need,pin)'));
ck("helper requires old durable entry",helper.includes('exact(consumption/(ORIGINAL+".json"),pin(raw["original_file_source_consumption.json"]))'));
ck("helper checks old failure before original intake",helper.indexOf("original_failure(raw,need,pin)\n")<helper.indexOf("old_spec=H.select("));
ck("helper strictly retains all bound files",helper.includes('for k,d in files.items():')&&helper.includes('exact(path,d["pin"]);raw[k]=path.read_bytes()'));
ck("helper has no process/network/cleanup actions",!/\b(?:subprocess|Popen|requests|urllib|shutil|rmtree|unlink)\b/.test(helper));
ck("original exclusive source marker and lock remain",a.includes('with path.open("xb")')&&a.includes("fcntl.LOCK_EX|fcntl.LOCK_NB"));
ck("exclusive entry precedes execution",a.indexOf("obj.consumption_path,obj.consumption_pin=consume_once")<a.indexOf("try:obj.execute()"));
ck("original stage method aliases remain",["stage","stop_group","native_environment","remaining"].every(x=>a.includes("self."+x+"=types.MethodType(O.Run."+x+",self)")));
ck("no extra new target operation",Object.keys(C.targets).length===1&&C.limits.cpu_count===1&&C.limits.wall_seconds===600&&C.runner_budget_seconds===750);

const ready=obj("evidence:ready"),oldReady=obj("baseline_ready"),capsule=obj("evidence:capsule"),invoke=obj("evidence:invocation");
const testResult=obj("evidence:F894_PURE_TESTS.json"),testSource=body("evidence:controls/test_f894_intake.py"),testLog=body("evidence:F894_PURE_TESTS.log");
const prep=obj("evidence:PREPARATION_CALL.json"),prepLog=obj("evidence:PREPARATION_CALL.log");
for(const k of ["ready","invocation","capsule","F894_PURE_TESTS.json","F894_PURE_TESTS.log","PREPARATION_CALL.json","PREPARATION_CALL.log","controls/test_f894_intake.py","AUTHOR_REPORT.json","diagnostics/AUTHOR_REPORT.initial.json","diagnostics/AUTHOR_REPORT_CORRECTION.json"])
 ck("actual selected evidence identity "+k,eq(H.pin(body("evidence:"+k)),pin("evidence:"+k)));
ck("ready exact selected source and controls",ready.source===sourceId&&ready.module===module&&eq(ready.config,pin("selected_config"))&&eq(ready.adapter,pin("selected_adapter")));
ck("pure unentered status",ready.status==="PASS_PURE_PREPARATION_UNENTERED"&&ready.native_actions===0&&ready.provider_builds===0&&ready.provider_replays===0);
ck("ready exact descriptor and repair inputs",eq(ready.selected_target,target)&&eq(ready.source_repair,C.source_repair));
ck("fresh owned context",ready.context===W2+"/contexts/d790"&&ready.target==="d790");
ck("original provider/runtime inventory counts",ready.provider_count===124&&ready.restored_accepted_objects.length===124&&ready.runtime_records.length===1497&&ready.context_files.length===251);
ck("runtime records completely literal",eq(ready.runtime_records,oldReady.runtime_records));
ck("provider metadata path-only copies",eq(ready.restored_accepted_objects,JSON.parse(JSON.stringify(oldReady.restored_accepted_objects).split(W1).join(W2))));
ck("all provider copies retain no execution flag",ready.restored_accepted_objects.every(r=>r.provider_compilation_or_replay===false&&r.permissions===292&&r.source_identity.permissions===292));
ck("original 248 copied-pair file identities literal",eq(ready.context_files.slice(0,248),oldReady.context_files.slice(0,248)));
for(const [j,k]of ["source","imported_axiom","audit"].entries()){
 const row=ready.context_files[248+j],p=pin(rawKey(k));
 ck("selected copy exact "+k,eq({bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},p)&&row.permissions===292&&row.path==="work/source/"+target[k+"_path"]);
 ck("selected source path exact "+k,ready.source_paths[j]===ready.context+"/"+row.path);
}
ck("actual current union in ready",ready.public_authority.local_consumption_union===761&&ready.public_authority.target_unconsumed===true&&eq(ready.public_authority.consumption,pin("current:consumed"))&&eq(ready.public_authority.reservation,pin("current:reservation")));
ck("ready prior nine honest reuse",ready.original_pure_tests.reused_existing_actual_evidence===true&&ready.original_pure_tests.tests===9&&eq(ready.original_pure_tests,oldReady.original_pure_tests));
ck("actual fourteen tests status",testResult.status==="PASS"&&testResult.returncode===0&&testResult.wall_ns===314840108&&testResult.native_actions===0&&testResult.provider_executions===0&&testResult.actual_source_entries===0);
ck("actual test source/log binding",eq(testResult.test_source,pin("evidence:controls/test_f894_intake.py"))&&eq(testResult.log,pin("evidence:F894_PURE_TESTS.log")));
const names=[...testSource.matchAll(/^    def (test_[A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
ck("all fourteen test methods appear successful",names.length===14&&names.every(n=>testLog.includes(n+" (__main__.SuccessorPureTests."+n+") ... ok"))&&testLog.includes("Ran 14 tests")&&testLog.trimEnd().endsWith("OK"));
ck("meaningful rejection coverage",["test_extra_source_change_rejected","test_original_source_change_rejected","test_extra_repair_edit_rejected","test_changed_provider_rejected","test_changed_graph_rejected","test_original_failure_not_relabeled","test_original_outcome_tamper_rejected","test_absent_reservation_rejected","test_consumed_successor_rejected","test_old_consumed_source_rejected","test_accepted_module_rejected","test_missing_or_wrong_exact_input_rejected"].every(n=>names.includes(n)));
ck("tests use actual config and no target entry",testSource.includes('ROOT/"CONFIG.local.json"')&&!/A\.run\(|\.execute\(|Popen|subprocess/.test(testSource));
ck("actual preparation status and duration",prep.status==="PASS_PURE_PREPARATION_UNENTERED"&&prep.returncode===0&&prep.wall_ns===4226471274&&prep.native_actions===0&&prep.provider_compilations===0&&prep.provider_replays===0&&prep.source_entries===0);
ck("preparation binds exact ready and log",eq(prep.ready,pin("evidence:ready"))&&eq(prep.log,pin("evidence:PREPARATION_CALL.log"))&&eq(prepLog.ready,prep.ready)&&prepLog.native_actions===0);
ck("preparation was prepare only",prep.command.includes("prepare")&&!prep.command.includes("run")&&prep.command[prep.command.indexOf("--config-sha256")+1]===pin("selected_config").sha256);
ck("exact capsule counts",capsule.path_count===95&&capsule.unique_blobs===87&&capsule.files.length===95&&new Set(capsule.files.map(x=>x.path)).size===95&&new Set(capsule.files.map(x=>x.git_blob)).size===87);
ck("capsule selected execution bindings",eq(capsule.selected_adapter,pin("selected_adapter"))&&eq(capsule.configuration,pin("selected_config"))&&eq(capsule.readiness,pin("evidence:ready")));
ck("capsule no source entry or promotion",capsule.native_actions===0&&capsule.source_entry_created===false&&capsule.provider_builds===0&&capsule.provider_replays===0&&capsule.canonical_pool_admission===false);
for(const [k,d]of Object.entries(C.source_repair.files)){
 const row=capsule.files.find(x=>x.path===d.path);
 ck("capsule repair input "+k,!!row&&eq(d.pin,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob})&&row.whole_readback===true);
}
ck("invocation only Root owns",invoke.invocation_owner==="/root"&&invoke.env_invocation_authorized===false&&invoke.source===sourceId&&invoke.original_source_permanently_consumed===oldId);
ck("invocation exact selected config/readiness",eq(invoke.configuration,pin("selected_config"))&&eq(invoke.readiness,pin("evidence:ready"))&&invoke.argv[invoke.argv.indexOf("--config-sha256")+1]===pin("selected_config").sha256&&invoke.argv[invoke.argv.indexOf("--ready-sha256")+1]===pin("evidence:ready").sha256);
ck("invocation retains exact stages/resources",eq(invoke.ordered_stages,target.required_leaf_stage_order)&&eq(invoke.query_counts,[0,0,2,2])&&eq(invoke.limits,C.limits));
ck("invocation fresh durable marker",invoke.source_entry_file===C.consumption_root+"/"+sourceId+".json"&&invoke.automatic_reentry===false&&invoke.canonical_pool_admission===false&&invoke.provider_replays===false);
const ar=obj("evidence:AUTHOR_REPORT.json"),ao=obj("evidence:diagnostics/AUTHOR_REPORT.initial.json"),ac=obj("evidence:diagnostics/AUTHOR_REPORT_CORRECTION.json");
const fixed=JSON.parse(JSON.stringify(ao));fixed.exact_source_delta=pin(rawKey("repair_delta"));
ck("author summary exact one-field correction",eq(ar,fixed)&&eq(ac.original_report,pin("evidence:diagnostics/AUTHOR_REPORT.initial.json"))&&eq(ac.selected_report,pin("evidence:AUTHOR_REPORT.json"))&&ac.field==="exact_source_delta"&&eq(ac.after,pin(rawKey("repair_delta"))));
ck("author summary leaves executable controls unchanged",eq(ar.selected_adapter,pin("selected_adapter"))&&eq(ar.configuration,pin("selected_config"))&&eq(ar.readiness,pin("evidence:ready"))&&ac.tests_repeated===0&&ac.native_actions===0);

const failed=rows.filter(x=>!x.pass);
return {schema:"p196-f894-local-control-delta-peer-checks-v1",status:failed.length?"FAIL":"PASS_SOURCE_CONTROL_DELTA",
 passed:rows.length-failed.length,failed:failed.length,checks:rows,
 qualification:"Independent V8 source/metadata checks only. No Python, Lean, provider/object payload read, source entry, ref action, or native verdict."};
})();