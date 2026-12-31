
"use strict";
const H=new Function(I.hash_helper)();
const rows=[];
const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
const equal=(a,b)=>stable(a)===stable(b);
const check=(id,ok,detail)=>rows.push({id,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
const F=I.files,body=k=>F[k].body,J=k=>JSON.parse(body(k)),pin=k=>H.pin(body(k));
for(const [k,x] of Object.entries(F))check("input_identity."+k,equal(H.pin(x.body),x.pin));
const A=body("adapter"),B=body("baseline_adapter"),C=J("config"),D=J("delta"),S=J("selected_target"),P=J("selected_plan"),O=J("original_plan"),orig=J("TARGETS.json")[0];
const MOD="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth",OLD="P196.Direct196Overflow.BThreeZeroEighteenSixTenReturn";
const SOURCE="d7906c60f590e3eb9247b76359cfa139627065ed";
check("exact_selected_controls",pin("adapter").git_blob==="6b0b95913e04f38548c43a0b91869aa3848bed24"&&pin("helper").git_blob==="fae70f5e208f8cba347c3f0a69ca42e6e604543e"&&pin("config").git_blob==="e0358985849beca4ebf924b54e09be84c7539322");
check("exact_baseline",pin("baseline_adapter").git_blob==="4864bc6e14eea06dc62d63aa48a1c2e7f1ae2fde"&&equal(D.historical_baseline,pin("baseline_adapter"))&&equal(D.selected_adapter,pin("adapter")));
check("twelve_edits",D.edits.length===12);
let forward=B;
for(const e of D.edits){const count=forward.split(e.before).length-1;check("forward_unique."+e.id,count===1,{count});if(count===1)forward=forward.replace(e.before,e.after);}
check("whole_forward_exact",forward===A);
let inverse=A;
for(const e of [...D.edits].reverse()){const count=inverse.split(e.after).length-1;check("inverse_unique."+e.id,count===1,{count});if(count===1)inverse=inverse.replace(e.after,e.before);}
check("whole_inverse_exact",inverse===B);
const tail=(s,start)=>s.slice(s.indexOf(start));
check("execute_finalize_run_main_literal",tail(A,"    def execute(self):")===tail(B,"    def execute(self):"));
for(const name of ["stage","stop_group","native_environment","remaining"])
 check("original_method_alias."+name,A.includes("self."+name+"=types.MethodType(O.Run."+name+",self)"));
check("finalizer_literal_alias",A.includes("original_ok=self.support.Run.finalize(self)"));
check("original_runner_bound",A.includes('"runner":"a0c243df19181b5181d8979930b752c1b494b375"')&&pin("HOSTED_RUNNER.py").git_blob==="a0c243df19181b5181d8979930b752c1b494b375");
check("singleton",equal(Object.keys(C.targets),["d790"])&&equal(C.selection_order,["d790"])&&C.automatic_target_iteration===false&&A.includes('choices=tuple(SELECTED)'));
const LIMITS={cpu_count:1,cpu_seconds:600,memory_bytes:8589934592,output_file_bytes:67108864,stack_bytes:67108864,tooling_file_bytes:536870912,wall_seconds:600};
check("resource_envelope",equal(C.limits,LIMITS)&&equal(D.resources,LIMITS)&&C.runner_budget_seconds===750&&C.finalization_reserve_seconds===30);
check("local_owner_and_disabled_CI",C.invocation_owner==="/root"&&C.ci_route==="HELD_DISABLED_UNCHANGED"&&C.authority_kind==="EXACT_PUBLIC_GITHUB_RESERVATION");
check("config_adapter_helper_pins",equal(C.adapter_pin,pin("adapter"))&&equal(C.source_repair.helper_pin,pin("helper")));
check("direct_original_descriptor_validation",A.includes('spec["module"]==T["original_module"] and spec["source_git_sha1"]==T["original_source"]'));
check("all_three_selected_inputs",A.includes('raw=safe(ROOT,C["source_repair"]["files"][kind]["path"]).read_bytes()'));
check("raw_query_import_audit_checks_retained",A.includes('O.bind_raw(raw,tuple(spec[kind+"_pin"]),kind)')&&A.includes('pin(raw)["git_blob"]==spec[kind+"_git_sha1"]')&&A.includes('spec["literal_declarations"]'));
check("durable_entry_precedes_execute",A.indexOf("consume_once(CONSUMPTION,T,entry)")<A.indexOf("try:obj.execute()")&&A.includes('fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)')&&A.includes('with path.open("xb")'));
check("no_reentry_guard",A.includes('need(not (CONSUMPTION/(T["source"]+".json")).exists()')&&A.includes('need(not target.exists() and not (W/"evidence/LEAN_VERIFICATION.json").exists()'));
check("postrun_exact_inputs",A.includes('for r in self.ready["runtime_records"]:exact(r["path"],r)')&&A.includes('for r in self.ready["context_files"]:exact(safe(self.root,r["path"]),r)')&&A.includes('exact(self.consumption_path,self.consumption_pin)'));
check("pending_failure_status_and_no_admission",A.includes('"canonical_pool_admission":False')&&A.includes('"FAILED_OR_INCOMPLETE_PRESERVED"')&&A.includes('"not_run_required_stages"'));
check("stage_order_exact",equal(S.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&S.required_leaf_stage_count===4);
check("source_full_imported_pins",S.source_git_sha1===pin("source").git_blob&&S.audit_git_sha1===pin("audit").git_blob&&S.imported_axiom_git_sha1===pin("imported_axiom").git_blob&&S.source_git_sha1===SOURCE);
check("queries_0_0_2_2",equal([S.source_queries.length,0,S.imported_axiom_queries.length,S.audit_queries.length],[0,0,2,2])&&S.literal_declarations===2&&S.predicate_declarations===0);
check("source_scope_uncompiled",S.source_status==="SOURCE_ONLY_CURRENT_PEER_COMPLETE_UNACTIVATED"&&S.enabled===false&&S.activation_authority==="NONE_UNACTIVATED_REVIEW_REQUIRED");
const rename=m=>m===OLD?MOD:m;
check("minimal_graph_exact",equal(P.graph,Object.fromEntries(Object.entries(O.graph).map(([m,ds])=>[rename(m),ds.map(rename)]))));
check("topological_order_exact",equal(P.topological_order,O.topological_order.map(rename)));
check("standard_roots_literal",equal(P.standard_roots,O.standard_roots));
check("exact_scope124_125_193",P.accepted_provider_count===124&&P.pending_provider_count===0&&P.target_count===1&&P.node_count===125&&P.project_import_edges===193&&Object.keys(P.pending_providers).length===0);
check("all124_whole_rows_literal",equal(P.providers,O.providers));
for(const [m,r] of Object.entries(P.providers))check("literal_provider."+m,equal(r,O.providers[m]));
check("no_new_actual_provider",Object.values(P.providers).every(r=>![SOURCE,"e1b0000cbe677da2b3cf47d6563ce20d5a7b899b","bef9e986b1492d774274e3febf196b1e97e9e4a7"].includes(r.source?.git_blob))&&Object.keys(P.pending_providers).length===0);
const tp=P.targets[0],EP=[
 "Direct196Overflow.BFiveNineTenFifteenFourSixth.actual_two_nine_fifteen_seven_small_impossible",
 "Direct196Overflow.BFiveNineTenFifteenFourSixth.actual_five_nine_ten_fifteen_four_small_sixth_impossible"];
check("target_plan_contract",P.targets.length===1&&tp.module===MOD&&equal(tp.source,pin("source"))&&equal(tp.audit,pin("audit"))&&equal(tp.imported_audit,pin("imported_axiom"))&&tp.full_theorem_count===2&&tp.predicate_bodies===0&&equal(tp.theorem_endpoints,EP)&&equal(tp.definition_endpoints,[])&&tp.status==="SOURCE_ONLY_UNCOMPILED"&&tp.object===null);
const gen=JSON.parse(JSON.stringify(orig)),N="BFiveNineTenFifteenFourSixth";
gen.module=MOD;gen.source_path=gen.source_relative_path="P196/Direct196Overflow/"+N+".lean";
gen.source_archive_path="source/"+gen.source_path+".txt";gen.object_relative_path="P196/Direct196Overflow/"+N+".olean";
for(const [kind,suffix] of [["audit","FullAudit"],["imported_axiom","ImportedAxioms"]]){
 gen[kind+"_path"]=gen[kind+"_relative_path"]="audits/"+N+suffix+".lean";gen[kind+"_archive_path"]="source/"+gen[kind+"_path"]+".txt";
}
for(const kind of ["source","audit","imported_axiom"]){
 const p=pin(kind),text=body(kind),commands=text.split(/\r?\n/).filter(line=>line.trimStart().startsWith("#"));
 const imports=Array.from(text.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
 gen[kind+"_pin"]=[p.bytes,p.sha256];gen[kind+"_git_sha1"]=p.git_blob;gen[kind+"_commands"]=commands;
 gen[kind+"_queries"]=kind==="source"?[]:EP.map(x=>["axioms",x]);gen[kind+"_imports"]=imports;
 check("exact_query_inventory."+kind,equal(commands,kind==="source"?[]:EP.map(x=>"#print axioms "+x)));
 check("exact_import_inventory."+kind,equal(imports,kind==="source"?["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]:[MOD]));
}
gen.literal_declarations=gen.public_theorem_declarations=2;gen.predicate_declarations=0;
gen.source_plan_git_sha1=pin("selected_plan").git_blob;
gen.source_review_blob="8272609b4b99e027ebac60e33b2b1bb421b1e6c4";gen.source_review_packet="335bb0bf1b94f525e85cdab264996c7c9914fd35";
gen.source_review_scope="Existing complete distinct Root source/API peer365/0+12 binds exact standalone d790 source and unchanged full2/imported2 audits. No pending neutral/history supplier is imported; whole124 provider records equal the restored original context.";
check("entire_selected_descriptor_exact",equal(gen,S));
check("literal_full_audit_count",(body("audit").match(/^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?/gm)||[]).length===2);
const PM=J("peer_map"),PR=J("peer_REPORT.json");
check("distinct_peer_pin_scope",pin("peer_map").git_blob===gen.source_review_packet&&pin("peer_REPORT.json").git_blob===gen.source_review_blob&&PM.status==="DISTINCT_SOURCE_API_REVIEW_CLOSED_UNCOMPILED"&&equal([PM.passed,PM.failed,PM.assessment_count],[365,0,12]));
check("distinct_reviewer_author_disclosure",PR.reviewer==="Root972"&&PR.author==="retained169_scope_check"&&PR.status===PM.status&&PR.failed===0&&PR.assessments.length===12);
check("whole_peer_selected_bindings",equal(PM.selected,{source:SOURCE,full:pin("audit").git_blob,imported:pin("imported_axiom").git_blob,plan:pin("selected_plan").git_blob})&&equal(PR.selected,PM.selected));
for(const r of PM.files){const k="peer_"+r.path;check("peer_payload."+r.path,!!F[k]&&equal(pin(k),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));}
const expectedKeys=["source","audit","imported_axiom","selected_plan","selected_target","peer_map","custody_helper","actual_restoration","restoration_view","fresh_runtime","original_runtime"];
for(const k of expectedKeys)check("helper_fixed_pin."+k,body("helper").includes('"'+pin(k).git_blob+'"')&&equal(C.source_repair.files[k].pin,pin(k)));
check("custody_helper_not_reentered",body("helper").includes("H.restoration_view(")&&body("helper").includes("H.runtime_metadata(")&&!body("helper").includes("H.select("));
check("original_plan_pin_literal",pin("original_plan").git_blob==="de258fb05abeecd5608e2c2df6cd63188d9e1875"&&body("helper").includes('"de258fb05abeecd5608e2c2df6cd63188d9e1875"'));


const baselineC=J("baseline_config");
const keep=["authority_kind","automatic_target_iteration","checker_root","ci_route","consumption_root","finalization_reserve_seconds","invocation_owner","limits","runner_budget_seconds","schema","toolchain"];
for(const k of keep)check("config_preserved."+k,equal(C[k],baselineC[k]));
check("new_context_only",C.targets.d790.packet_root==="/workspace/scratch/5c8c105226cc/local_firstentry_d790_v1/original/a0"&&C.runtime_readiness.path==="/workspace/scratch/5c8c105226cc/local_firstentry_d790_v1/inputs/runtime/RUNTIME_READINESS.json");
check("original_manifest_literal",equal(C.targets.d790.manifest_pin,baselineC.targets.a0.manifest_pin)&&C.targets.d790.manifest_pin.git_blob===pin("original_manifest").git_blob);
check("provider_cache_literal",C.targets.d790.provider_cache===baselineC.targets.a0.provider_cache&&C.targets.d790.provider_cache==="/workspace/scratch/5c8c105226cc/fresh_restore/providers124");
check("restoration_view_literal",equal(C.targets.d790.restoration.pin,pin("restoration_view"))&&equal(C.targets.d790.restoration.pin,baselineC.targets.a0.restoration.pin));
check("runtime_metadata_literal",equal(C.runtime_readiness.pin,pin("fresh_runtime"))&&equal(C.runtime_readiness.pin,baselineC.runtime_readiness.pin)&&pin("custody_helper").git_blob==="5ada0e48be9129a3c702118bedc9dbced21faf18");
for(const k of ["report","log"])check("original_nine_reused."+k,equal(C.targets.d790.original_pure_evidence[k].pin,baselineC.targets.a0.original_pure_evidence[k].pin));
for(const [k,d] of Object.entries(C.current))check("current_pin."+k,equal(d.pin,pin(k)));
for(const [k,d] of Object.entries(C.source_repair.files))check("source_repair_pin."+k,equal(d.pin,pin(k))&&!d.path.startsWith("/")&&!d.path.split("/").some(x=>x===".."||x==="."));
const RG=J("registry"),GC=J("global_consumption"),OV=J("consumed"),AS=J("active_selection"),OW=J("owner_snapshot");
const IDS=GC.consumed_source_ids,LOC=OV.local_actual_entries.map(x=>x.source),ALL=OV.consumed_source_ids;
check("observed1073_756",RG.length===1073&&GC.count===756&&IDS.length===756&&new Set(IDS).size===756&&GC.automatic_reentry_allowed===false);
check("exact_local_four",equal([...LOC].sort(),["bef9e986b1492d774274e3febf196b1e97e9e4a7","3c9a58a9b06971dcd8228fa4a5c798704f44dbde","5a810e0f284330b9b08299990785dd83349735ea","e1b0000cbe677da2b3cf47d6563ce20d5a7b899b"].sort()));
check("literal760_union",OV.count===760&&ALL.length===760&&new Set(ALL).size===760&&equal([...ALL].sort(),[...new Set([...IDS,...LOC])].sort()));
check("overlay_no_reentry_no_current_entry",OV.automatic_reentry_allowed===false&&OV.native_entries===0&&OV.schema==="p196-root972-fresh-d790-current-consumption-overlay-v1");
check("overlay_exact_target_source_peer",OV.owner==="Root972"&&OV.source===SOURCE&&OV.source_peer===pin("peer_map").git_blob&&OV.status==="FRESH_SOURCE_ABSENT_FROM_OBSERVED_GLOBAL_LOCAL_AND_ACTIVE_SCOPE");
for(const [a,b] of [["global_registry","registry"],["global_consumption","global_consumption"],["active_native62_selection","active_selection"],["current_owner_snapshot","owner_snapshot"]])
check("overlay_join."+a,equal(OV[a],pin(b)));
check("observed_owner_snapshot",OW.id===8219860240&&OW.updated_at===OV.current_owner_updated_at&&OW.updated_at==="2026-12-31T02:43:38Z");
check("active_same71_scope",AS.schema==="P196_NATIVE62_EXACT_SOURCE_SELECTION_V1"&&AS.execution_performed===false&&AS.accepted_provider_count===1073&&AS.counts.subjects===71&&AS.subjects.length===71&&equal(AS.accepted_provider_registry,pin("registry"))&&equal(AS.cumulative_consumption,pin("global_consumption")));
check("fresh_source_absent_union",!ALL.includes(SOURCE));
check("fresh_source_module_absent_registry",!RG.some(r=>r.module===MOD||r.source?.git_blob===SOURCE));
check("fresh_source_module_absent_external71",!AS.subjects.some(r=>r.module===MOD||r.source?.git_blob===SOURCE));
check("genuine_exact_reservation",body("reservation").includes("Root972 reserves one original local attempt for exact fresh d790 source \u0060"+SOURCE+"\u0060")&&body("reservation").includes("Only Root will invoke this fresh source after its concrete600s/8GiB/oneCPU four-stage controls are checked.")&&body("reservation").includes("No d790 native entry has occurred."));
const cm=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json");
const mods=new Set(RG.map(r=>r.module)),sources=new Set(RG.map(r=>r.source?.git_blob)),ssha=new Set(RG.map(r=>r.source?.sha256)),objs=new Set(RG.map(r=>r.object?.git_blob)),osha=new Set(RG.map(r=>r.object?.sha256));
check("original124_zero_current_overlap",cm.rows.length===124&&cm.rows.every(r=>!mods.has(r.module)&&!sources.has(r.raw_source.git_blob)&&!ssha.has(r.raw_source.sha256)&&!objs.has(r.raw_object.git_blob)&&!osha.has(r.raw_object.sha256)));
const V=J("restoration_view"),R=J("actual_restoration");
check("copy_only_view_counts",V.required===124&&V.complete===124&&V.native_actions===0&&V.provider_builds===0&&V.provider_replays===0&&V.rows.length===124);
check("copy_only_scope",equal(V.rows.map(r=>r.module).sort(),Object.keys(P.providers).sort())&&V.destination===C.targets.d790.provider_cache);
check("original_closed_manifest_join",equal(R.input_manifest,pin("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"))&&R.destination===C.targets.d790.provider_cache);
const rt=J("fresh_runtime");
check("same1497_runtime",rt.status==="PASS_EXACT_RUNTIME_CUSTODY_NO_NATIVE"&&rt.failures.length===0&&rt.records.length===1476&&rt.official_checker_source_records.length===21&&rt.official_checker_revision==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&rt.toolchain===C.toolchain&&rt.checker_root===C.checker_root);
const en=J("e1_entry"),ea=J("e1_acceptance"),oe=OV.local_actual_entries.find(x=>x.source==="e1b0000cbe677da2b3cf47d6563ce20d5a7b899b");
check("actual_E1_entry_source",en.source==="e1b0000cbe677da2b3cf47d6563ce20d5a7b899b"&&en.automatic_reentry_allowed===false&&equal(oe.source_entry,pin("e1_entry")));
check("actual_E1_authority_pin",equal(oe.component_acceptance,pin("e1_acceptance"))&&oe.status==="LOCAL_FOUR_GATE_VERIFIED");
check("preserved_old_v2_partial_scope",OV.local_actual_entries.find(x=>x.source==="5a810e0f284330b9b08299990785dd83349735ea").complete_original_outcome==="NOT_EXPORTED_UNAVAILABLE_ON_PRIOR_HOST");
check("E1_not_supplier",cm.rows.every(r=>r.raw_source.git_blob!=="e1b0000cbe677da2b3cf47d6563ce20d5a7b899b"));


const Q=J("ready"),TR=J("test_result"),PRE=J("prepare_result"),AR=J("author_report"),INV=J("invocation"),PK=J("packet");
check("actual_preparation_exact",PRE.status==="PASS_PURE_PREPARATION_UNENTERED"&&PRE.returncode===0&&PRE.wall_ns===4626477807&&PRE.native_actions===0&&PRE.provider_compilations===0&&PRE.provider_replays===0&&PRE.source_entries===0&&equal(PRE.ready,pin("ready"))&&equal(PRE.log,pin("prepare_log")));
check("actual_preparation_command",equal(PRE.command.slice(-4),["--target","d790","--config-sha256",pin("config").sha256])&&PRE.command.includes("prepare")&&!PRE.command.includes("run"));
const PL=JSON.parse(body("prepare_log"));
check("actual_preparation_log",PL.target==="d790"&&PL.context===Q.context&&PL.native_actions===0&&equal(PL.ready,pin("ready")));
check("pure12_actual_evidence",TR.status==="PASS"&&TR.returncode===0&&TR.native_actions===0&&TR.provider_executions===0&&TR.actual_source_entries===0&&equal(TR.log,pin("test_log"))&&equal(TR.test_source,pin("tests"))&&/Ran 12 tests\b/.test(body("test_log"))&&/^OK$/m.test(body("test_log")));
check("twelve_test_methods",(body("tests").match(/^    def test_/gm)||[]).length===12);
check("tests_are_pure",!/\b(?:Popen|subprocess\.run|A\.run|\.execute)\(/.test(body("tests"))&&body("tests").includes("H.exact_plan")&&body("tests").includes("A.unconsumed")&&body("tests").includes("A.reservation")&&body("tests").includes("H.descriptor"));
const NR=J("original_nine_report");
check("original_nine_genuine_reuse",NR.status==="PASS_PURE_PREPARATION_UNACTIVATED"&&NR.test_exit_code===0&&equal(NR.test_output_pin,pin("original_nine_log"))&&/Ran 9 tests\b/.test(body("original_nine_log"))&&/^OK$/m.test(body("original_nine_log"))&&Q.original_pure_tests.reused_existing_actual_evidence===true);
check("ready_exact_selection",Q.status==="PASS_PURE_PREPARATION_UNENTERED"&&Q.target==="d790"&&Q.module===MOD&&Q.source===SOURCE&&equal(Q.config,pin("config"))&&equal(Q.adapter,pin("adapter"))&&equal(Q.selected_target,S)&&equal(Q.source_repair,C.source_repair));
check("ready_original_context_and_counts",Q.original_runner===pin("HOSTED_RUNNER.py").git_blob&&equal(Q.original_manifest,pin("original_manifest"))&&Q.provider_count===124&&Q.runtime_records.length===1497&&Q.restored_accepted_objects.length===124&&Q.context_files.length===251);
check("ready_no_native_execution",Q.native_actions===0&&Q.provider_builds===0&&Q.provider_replays===0);
check("ready_current_authority",Q.public_authority.local_consumption_union===760&&equal(Q.public_authority.observed_global_counts,[1073,756])&&Q.public_authority.target_unconsumed===true&&Q.public_authority.provider_overlap===0&&Q.public_authority.canonical_registry_adoption_by_this_run===false&&Q.public_authority.private_task_or_ci_identity_claimed===false);
for(const [a,b] of [["reservation","reservation"],["registry","registry"],["consumption","consumed"],["global_consumption","global_consumption"],["active_selection","active_selection"],["owner_snapshot","owner_snapshot"],["join","consumed"]])
 check("ready_authority_pin."+a,equal(Q.public_authority[a],pin(b)));
check("ready_runtime_records_literal",equal(Q.runtime_records,J("baseline_ready").runtime_records));
const byModule=new Map(cm.rows.map(r=>[r.module,r])),cfile=new Map(Q.context_files.map(r=>[r.path,r]));
check("context_no_duplicate_or_unsafe_paths",cfile.size===251&&Q.context_files.every(r=>!r.path.startsWith("/")&&!r.path.split("/").some(p=>p===".."||p===".")&&r.permissions===292));
for(const r of Q.restored_accepted_objects){
 const old=byModule.get(r.module),rel=r.module.replaceAll(".","/");
 const sp="work/source/"+rel+".lean",op="work/objects/"+rel+".olean",fs=cfile.get(sp),fo=cfile.get(op);
 check("ready_exact_copy_pair."+r.module,!!old&&r.provider_compilation_or_replay===false&&
  r.object_path===Q.context+"/"+op&&r.source_path===Q.context+"/"+sp&&r.object_git_blob===old.raw_object.git_blob&&r.source_git_blob===old.raw_source.git_blob&&
  r.bytes===old.raw_object.bytes&&r.sha256===old.raw_object.sha256&&r.permissions===292&&
  r.source_identity.bytes===old.raw_source.bytes&&r.source_identity.sha256===old.raw_source.sha256&&r.source_identity.permissions===292&&
  !!fs&&!!fo&&equal({bytes:fs.bytes,sha256:fs.sha256,git_blob:fs.git_blob},old.raw_source)&&equal({bytes:fo.bytes,sha256:fo.sha256,git_blob:fo.git_blob},old.raw_object));
}
const expectedSourcePaths=[];
for(const kind of ["source","imported_axiom","audit"]){
 const relative="work/source/"+S[kind+"_path"],f=cfile.get(relative);
 expectedSourcePaths.push(Q.context+"/"+relative);
 check("ready_selected_raw."+kind,!!f&&f.permissions===292&&equal({bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob},pin(kind)));
}
check("exact_source_path_order",equal(Q.source_paths,expectedSourcePaths));
check("invocation_exact_control_bindings",equal(INV.configuration,pin("config"))&&equal(INV.readiness,pin("ready"))&&INV.invocation_owner==="/root"&&INV.env_invocation_authorized===false&&INV.source===SOURCE&&INV.target==="d790");
check("invocation_exact_argv",equal(INV.argv,["python3","-B","/workspace/scratch/5c8c105226cc/local_firstentry_d790_v1/controls/local_adapter.py","run","--target","d790","--config-sha256",pin("config").sha256,"--ready-sha256",pin("ready").sha256]));
check("invocation_source_entry_and_nonreentry",INV.source_entry_file===C.consumption_root+"/"+SOURCE+".json"&&INV.automatic_reentry===false&&INV.provider_replay===false&&INV.canonical_pool_admission===false);
check("packet_scope",PK.files.length===67&&PK.unique_blobs===67&&PK.provider_count===124&&PK.runtime_records===1497&&PK.source_entry_created===false&&PK.native_actions===0&&PK.provider_builds===0&&PK.provider_replays===0&&PK.canonical_pool_admission===false);
check("author_selected_controls",equal(AR.selected_adapter,pin("adapter"))&&equal(AR.source_helper,pin("helper"))&&equal(AR.exact_inverse,pin("delta"))&&equal(AR.configuration,pin("config"))&&equal(AR.readiness,pin("ready"))&&AR.first_source_entry_created===false);
check("author_preparation_and_test_joins",equal(AR.actual_preparation.report,pin("prepare_result"))&&equal(AR.actual_pure_tests.report,pin("test_result"))&&equal(AR.actual_pure_tests.log,pin("test_log"))&&AR.actual_pure_tests.tests===12);
const result={schema:"p196.retained169.d790-control-delta-checks.v1",status:rows.every(r=>r.status==="PASS")?"PASS":"FAIL",passed:rows.filter(r=>r.status==="PASS").length,failed:rows.filter(r=>r.status!=="PASS").length,rows,scope:"Independent V8 source/metadata checks only; original pure Python evidence is inspected without repetition. No native/Lean/provider/object/ref action by reviewer."};
return result;
