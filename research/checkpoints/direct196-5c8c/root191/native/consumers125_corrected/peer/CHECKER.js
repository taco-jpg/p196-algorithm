"use strict";
const checks=[];
const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const check=(id,pass,evidence)=>checks.push({id,pass:Boolean(pass),...(evidence===undefined?{}:{evidence})});
const file=p=>I.files[p], body=p=>file(p).body, json=p=>JSON.parse(body(p));
const count=(s,t)=>s.split(t).length-1;
const one=(s,a,b)=>{if(count(s,a)!==1)throw Error("Nonunique replacement: "+a.slice(0,100));return s.replace(a,b);};
const block=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i+a.length);if(i<0||j<0)throw Error("Missing block "+a);return s.slice(i,j);};
const pinEq=(body,p)=>eq(H.pin(body),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
const S=I.successor, old=body("controls/local_adapter.py"), base=body("references/c72_v2_adapter.py"), selected=S.adapter.body;
const delta=json("EXACT_CONTROL_DELTA.json"), fix=JSON.parse(S.delta.body);
const C=JSON.parse(S.config.body), C0=json("CONFIG.local.json");
const M=json("original/a0/MANIFEST.json"), driver=body("original/a0/HOSTED_RUNNER.py");
const oldPlan=json("original/a0/SELECTED124_DEPENDENCY_PLAN.json"), originalPlan=json("inputs/selected/ORIGINAL_PLAN.json"), plan=json("inputs/selected/EFFECTIVE_125_PLAN.json");
const added=json("inputs/local_provider/PROVIDER.json"), target=json("inputs/selected/TARGET.json");
const module=target.module,parent=added.module;
check("input-count80",Object.keys(I.files).length===80);
for(const [path,row]of Object.entries(I.files))check("whole-text:"+path,pinEq(row.body,row.pin));
check("original-capsule-whole",pinEq(I.capsule.body,I.capsule.pin));
check("original-findings-whole",pinEq(I.findings.body,I.findings.pin));
for(const [name,row]of Object.entries(S))check("successor-whole:"+name,pinEq(row.body,row.pin));
check("baseline-reviewed-pin",file("references/c72_v2_adapter.py").pin.git_blob==="b2baa7d6e4f0a5c016bc60bb57779fc61a5fc1c3");
check("baseline-peer-map",file("references/c72_v2_control_peer.json").pin.git_blob==="0a983117d4265217c6766b45f863157de3ad2564");
check("old-driver-literal",file("original/a0/HOSTED_RUNNER.py").pin.git_blob==="a0c243df19181b5181d8979930b752c1b494b375");
let forward=base;check("initial-delta-count",delta.edits.length===15);
for(let i=0;i<delta.edits.length;i++){const e=delta.edits[i];check("initial-edit-unique:"+i,count(forward,e.before)===1);forward=one(forward,e.before,e.after);}
check("initial-forward-exact",forward===old);
for(const e of [...delta.edits].reverse())forward=one(forward,e.after,e.before);
check("initial-inverse-exact",forward===base);
check("initial-native-tail-literal",old.slice(old.indexOf("    def execute(self):"))===base.slice(base.indexOf("    def execute(self):")));
check("historical-pairs-only-renamed",
 block(old,"def historical_pairs(", "def local_provider_join(").replace("def historical_pairs(","def pairs(")===block(base,"def pairs(","def pure_tests("));
forward=old;check("successor-edit-count",fix.adapter_edits.length===6);
for(let i=0;i<fix.adapter_edits.length;i++){const e=fix.adapter_edits[i];check("repair-edit-unique:"+i,count(forward,e.old)===1);forward=one(forward,e.old,e.new);}
check("repair-forward-exact",forward===selected);
for(const e of [...fix.adapter_edits].reverse())forward=one(forward,e.new,e.old);
check("repair-inverse-exact",forward===old);
check("repair-record-original-selected-pins",eq(fix.original_adapter,file("controls/local_adapter.py").pin)&&eq(fix.selected_adapter,S.adapter.pin));
check("repair-config-record",eq(fix.original_config,file("CONFIG.local.json").pin)&&eq(fix.selected_config,S.config.pin));
const intermediate=JSON.parse(S.intermediate_config.body);
const restoredConfig=JSON.parse(JSON.stringify(C));
check("five-owned-location-edits",fix.local_root.changes.length===5);
for(const e of fix.local_root.changes){let r=restoredConfig;for(const k of e.path.slice(0,-1))r=r[k];check("owned-location:"+e.path.join("."),r[e.path.at(-1)]===e.new&&e.new===e.old.replace(fix.local_root.original,fix.local_root.selected));r[e.path.at(-1)]=e.old;}
check("location-inverse-exact",eq(restoredConfig,intermediate));
delete restoredConfig.provider_finalizer;restoredConfig.adapter_pin=C0.adapter_pin;
check("config-only-adapter-and-finalizer",eq(restoredConfig,C0));
check("selected-adapter-config-pin",eq(C.adapter_pin,S.adapter.pin));
check("finalizer-config-pin",eq(C.provider_finalizer.pin,S.finalizer.pin));
check("original-finalizer-body-in-driver",count(driver,S.original_method.body)===1);
const dedented=S.original_method.body.split("\n").map(l=>l.startsWith("    ")?l.slice(4):l).join("\n");
const finalBody=one(one(dedented,"def finalize(self):","def finalize_125(self):"),"== 124)","== 125)");
check("finalizer-exact-transform",fix.helper_header+finalBody===S.finalizer.body);
let inv=S.finalizer.body.slice(fix.helper_header.length);
inv=one(one(inv,"def finalize_125(self):","def finalize(self):"),"== 125)","== 124)");
inv=inv.split("\n").map(l=>l?"    "+l:l).join("\n");
check("finalizer-inverse-exact",inv===S.original_method.body);
check("finalizer-original-global-binding",selected.includes('types.FunctionType(F.finalize_125.__code__,O.__dict__,"finalize_125")')&&selected.includes('F.finalize_125.__code__.co_freevars==()'));
check("finalizer-pin-before-load",selected.indexOf('exact(safe(ROOT,F["path"]),F["pin"])')<selected.indexOf('F=importlib.util.module_from_spec(FS);FS.loader.exec_module(F)'));
check("finalizer-call-effective",selected.includes('original_ok=self.support.LOCAL_FINALIZE_125(self)')&&!selected.includes("original_ok=self.support.Run.finalize(self)"));
check("all-four-stages-literal",block(selected,"    def execute(self):","    def finalize(self):")===block(base,"    def execute(self):","    def finalize(self):"));
check("original124-manifest-check-retained",selected.includes('M["provider_count"]==T["providers"]')&&selected.includes('"providers":124'));
check("original124-validator-retained",selected.includes('providers=O.validate_closed_manifest(read(P/"CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),read(P/T["plan"]))')&&selected.includes('need(len(providers)==T["providers"],"Wrong provider count")'));
check("effective125-explicit",selected.includes('need(len(providers)==125,"Wrong effective provider count")'));
check("ready-provider-count-repaired",selected.includes('R["provider_count"]==len(providers)')&&!selected.includes('R["provider_count"]==T["providers"]'));
check("ready-object-count-repaired",selected.includes('len(R["restored_accepted_objects"])==len(providers)')&&!selected.includes('len(R["restored_accepted_objects"])==T["providers"]'));
check("original-count-findings-preserved",old.includes('R["provider_count"]==T["providers"]')&&old.includes('len(R["restored_accepted_objects"])==T["providers"]')&&S.original_method.body.includes('len(self.report["restored_accepted_objects"]) == 124'));
check("finalizer-count125",S.finalizer.body.includes('len(self.report["restored_accepted_objects"]) == 125'));


const providers=Object.keys(oldPlan.providers), effective=Object.keys(plan.providers);
check("old-provider-count124",providers.length===124);
check("effective-provider-count125",effective.length===125);
check("one-addition-only",eq(effective.filter(m=>!providers.includes(m)),[parent])&&providers.every(m=>effective.includes(m)));
for(const m of providers){
 check("literal-old-row:"+m,eq(oldPlan.providers[m],originalPlan.providers[m])&&eq(oldPlan.providers[m],plan.providers[m]));
 check("literal-old-graph:"+m,eq(originalPlan.graph[m],plan.graph[m]));
}
check("whole-added-row",eq(plan.providers[parent],added));
check("original-pending-row",eq(originalPlan.pending_providers[parent],added.original_frozen_record));
check("pending-resolved-only",Object.keys(originalPlan.pending_providers).length===1&&Object.keys(plan.pending_providers).length===0);
check("target-row-literal",eq(originalPlan.targets,plan.targets)&&plan.targets.length===1&&plan.targets[0].module===module);
check("graph-literal",eq(originalPlan.graph,plan.graph));
check("order-literal",eq(originalPlan.topological_order,plan.topological_order));
check("standard-roots-literal",eq(originalPlan.standard_roots,plan.standard_roots)&&eq(plan.standard_roots,["Lean","Std"]));
check("plan125-126-194",plan.accepted_provider_count===125&&plan.historical_provider_count===124&&plan.local_four_gate_provider_count===1&&plan.pending_provider_count===0&&plan.node_count===126&&plan.project_import_edges===194);
check("whole-provider-authority-pin",eq(plan.authority_resolution.whole_selected_provider,file("inputs/local_provider/PROVIDER.json").pin));
check("canonical-admission-false",plan.authority_resolution.canonical_pool_admission===false&&target.provider_scope.canonical_pool_admission===false);
check("unchanged-source-only-target",plan.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&plan.targets[0].object===null);
for(const r of M.files)check("original-manifest-text:"+r.name,Boolean(file("original/a0/"+r.name))&&pinEq(body("original/a0/"+r.name),r.pin));
check("original-manifest-scope",M.provider_count===124&&M.target_count===1);
check("original-disabled",json("original/a0/CONFIG.unactivated.json").enabled===false&&json("original/a0/CONFIG.unactivated.json").task===null);
check("singleton-config",eq(Object.keys(C.targets),["646137"])&&eq(C.selection_order,["646137"])&&C.automatic_target_iteration===false);
check("singleton-adapter",selected.includes('"646137": {"module":"'+module+'"')&&selected.includes('"source":"'+target.source_git_sha1+'"')&&count(block(selected,"SELECTED = {","\nLOCAL_PROVIDER_MODULE="),'"original_module"')===1);
check("selected-source-full-imported-pins",target.source_git_sha1==="646137d668645465989a23a11863737669216e09"&&target.audit_git_sha1==="f72fb504499b659f913ce3c7b8290f9da287108c"&&target.imported_axiom_git_sha1==="b1d46e59aea0ff9c27cffc85250b56c5e2c62913");
const originalTarget=json("original/a0/TARGETS.json")[0],derived=JSON.parse(JSON.stringify(originalTarget));
derived.module=module;
const stem=module.split(".").at(-1),modulePath=module.replace(/\./g,"/");
for(const [kind,path,rel] of [["source","inputs/selected/SOURCE.lean.txt",modulePath+".lean"],["audit","inputs/selected/FULL.lean.txt","audits/"+stem+"FullAudit.lean"],["imported_axiom","inputs/selected/IMPORTED.lean.txt","audits/"+stem+"ImportedAxioms.lean"]]){
 const b=body(path),p=file(path).pin,commands=b.split(/\r?\n/).filter(l=>l.trimStart().startsWith("#"));
 derived[kind+"_pin"]=[p.bytes,p.sha256];derived[kind+"_git_sha1"]=p.git_blob;
 derived[kind+"_imports"]=[...b.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
 derived[kind+"_commands"]=commands;derived[kind+"_queries"]=commands.map(l=>{const m=l.match(/^#print\s+axioms\s+(\S+)$/);if(!m)throw Error("Unexpected query");return["axioms",m[1]];});
 derived[kind+"_relative_path"]=rel;derived[kind+"_archive_path"]="source/"+rel+".txt";derived[kind+"_path"]=rel;
 check("descriptor-pin:"+kind,eq(target[kind+"_pin"],[p.bytes,p.sha256])&&target[kind+"_git_sha1"]===p.git_blob);
 check("descriptor-query:"+kind,eq(target[kind+"_commands"],commands)&&eq(target[kind+"_queries"],derived[kind+"_queries"]));
 check("descriptor-path:"+kind,target[kind+"_path"]===rel&&target[kind+"_relative_path"]===rel);
}
derived.literal_declarations=1;derived.public_theorem_declarations=1;derived.predicate_declarations=0;
derived.object_relative_path=modulePath+".olean";
derived.source_review_blob=file("inputs/source_peer/REPORT.json").pin.git_blob;
derived.source_review_packet=file("inputs/source_peer/path_map.json").pin.git_blob;
derived.source_review_scope="Exact unchanged source646137/full1/imported1 and its original pending plan retain distinct source/API peer490/0+12. Only the already verified local F894 provider authority is resolved; no mathematical re-review or supplier execution.";
derived.source_plan_git_sha1=file("inputs/selected/EFFECTIVE_125_PLAN.json").pin.git_blob;
derived.provider_scope={accepted:125,historical_accepted:124,local_four_gate_verified:1,pending:0,targets:1,nodes:126,provider_project_edges:193,total_project_edges:194,standard_runtime_roots:["Lean","Std"],provider_execution_permitted:false,canonical_pool_admission:false};
check("whole-target-independent-reconstruction",eq(derived,target));
check("four-gate-query-contract",eq([target.source_queries.length,0,target.imported_axiom_queries.length,target.audit_queries.length],[0,0,1,1])&&eq(target.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
check("full1-no-predicate",target.literal_declarations===1&&target.predicate_declarations===0&&target.public_theorem_declarations===1);
const peer=json("inputs/source_peer/REPORT.json"),peerMap=json("inputs/source_peer/path_map.json");
check("existing-peer490",peer.passed===490&&peer.failed===0&&peer.substantive_assessments===12&&peer.native_actions===0);
for(const [key,path]of [["source","inputs/selected/SOURCE.lean.txt"],["full","inputs/selected/FULL.lean.txt"],["imported","inputs/selected/IMPORTED.lean.txt"],["plan","inputs/selected/ORIGINAL_PLAN.json"]])check("source-peer-bound:"+key,eq(peer.selected[key],file(path).pin));
for(const r of peerMap.paths)check("source-peer-complete:"+r.path,pinEq(body("inputs/source_peer/"+r.path),r));
check("provider-helper-authorship-disclosed",I.scope.provider_helper_authorship===true&&I.scope.provider_helper_independent_review===false);
const intf=json("controls/LOCAL_PROVIDER_INTERFACE.json");
check("provider-helper-exact-pin",file("controls/local_provider.py").pin.git_blob==="97daa513609e74205d1f35362bf9b84b3ff582ef"&&eq(intf.source,file("controls/local_provider.py").pin));
check("provider-helper-call-contract",selected.includes('return H.verify_local_provider(I,providers,read(P/"SELECTED124_DEPENDENCY_PLAN.json"),\n                                   need,pin,exact,safe,read)'));
check("provider-helper-called-after-original124",selected.indexOf("providers=O.validate_closed_manifest(")<selected.indexOf("added,_=local_provider_join(D,providers)"));
check("provider-addition-no-overwrite",selected.includes('LOCAL_PROVIDER_MODULE not in providers')&&selected.includes("providers={**providers,LOCAL_PROVIDER_MODULE:added}"));
check("pair-revalidation125",selected.includes('LOCAL_PROVIDER_MODULE in providers and len(providers)==125')&&selected.includes('providers[LOCAL_PROVIDER_MODULE]==added and len(rows)==2'));
check("pair-exact-interface",eq(intf.descriptor_exact_keys,["module","kind","path","relative","pin"])&&selected.includes('set(r)=={"module","kind","path","relative","pin"}'));
check("pair-actual-hash-and-mode",selected.includes('exact(r["path"],{**r["pin"],"permissions":0o444})'));
check("copy-source-before-and-after-hashes",selected.includes('need(pin(raw)==row["pin"],"Provider changed before copy");new(dest,raw,0o444)')&&selected.includes('got=exact(dest,{**row["pin"],"permissions":0o444})'));
check("whole125-preserved-in-ready-and-result",selected.includes('"provider_count":len(providers)')&&selected.includes('"restored_accepted_objects":records')&&selected.includes('"restored_accepted_objects":R["restored_accepted_objects"]'));
for(const [k,d]of Object.entries(C.source_repair.files))check("config-source-input:"+k,pinEq(body(d.path),d.pin));
check("source-helper-projection-correction-exact",
one(body("reference_tests/source_helper.initial.py"),json("reference_tests/SOURCE_HELPER_SCHEMA_CORRECTION.json").before,json("reference_tests/SOURCE_HELPER_SCHEMA_CORRECTION.json").after)===body("controls/source_successor.py"));


const registry=json("inputs/current/registry.json"),global=json("inputs/current/global_consumption.json"),union=json("inputs/current/consumed.json"),active=json("inputs/current/active_selection.json"),owner=json("inputs/current/owner_snapshot.json");
for(const [key,d]of Object.entries(C.current))check("current-whole:"+key,pinEq(body(d.path),d.pin)&&selected.includes('"'+key+'": "'+d.pin.git_blob+'"'));
check("global-registry1073",registry.length===1073);
check("global-consumed756",global.count===756&&global.consumed_source_ids.length===756&&new Set(global.consumed_source_ids).size===756&&global.automatic_reentry_allowed===false);
const localExpected=["bef9e986b1492d774274e3febf196b1e97e9e4a7","3c9a58a9b06971dcd8228fa4a5c798704f44dbde","5a810e0f284330b9b08299990785dd83349735ea","e1b0000cbe677da2b3cf47d6563ce20d5a7b899b","d7906c60f590e3eb9247b76359cfa139627065ed","f894740007f227d4f45507d8b9ca9620a8dc8d90","c72dc4a1317d498e92f56ef2c9d38afb3dba59ae","825cab035cbdd7334df26f53b1114b67c90806dc"];
const local=union.local_actual_entries.map(r=>r.source),u=new Set([...global.consumed_source_ids,...local]);
check("authentic-local8",eq([...local].sort(),[...localExpected].sort())&&new Set(local).size===8);
check("exact-union764",u.size===764&&union.count===764&&union.consumed_source_ids.length===764&&eq([...u].sort(),[...union.consumed_source_ids].sort()));
check("union-no-automatic-reentry",union.automatic_reentry_allowed===false&&union.native_entries===0);
check("observed-active71-original",active.schema==="P196_NATIVE62_EXACT_SOURCE_SELECTION_V1"&&active.execution_performed===false&&active.counts.subjects===71&&active.subjects.length===71);
check("active-registry-and-consumption-pins",eq(active.accepted_provider_registry,C.current.registry.pin)&&eq(active.cumulative_consumption,C.current.global_consumption.pin));
const additions=["55c1c4ec26ac5132f59f92802de7f4d65ae7df4a","22aa7f13f75f2542a229fad7c89746ea63ddc647"];
check("two-published-additions",eq([...union.external_native64_additions].sort(),[...additions].sort())&&additions.every(s=>owner.body.includes(s)));
check("active-owner-exact-status",owner.id===8219860240&&owner.updated_at===union.current_owner_updated_at&&owner.body.includes("CP520 published; Native64 original run64 active")&&owner.body.includes("run52899638109 / job163771010839 / run_number64 / attempt1** is active")&&owner.body.includes("73 sources /559 ordered audits /1155557 source bytes"));
check("external-outcome-unknown-preserved",union.checks.unreported_external_outcome_not_zero===true&&selected.includes('OWNER_CP520_REPORTS_NATIVE64_ACTIVE_OUTCOMES_UNKNOWN')&&selected.includes('"externally_reserved_count":73'));
check("reservation-exact-module-source",body("inputs/current/reservation.md").includes("Root972 reserves one original local attempt for exact source \u0060"+target.source_git_sha1+"\u0060, module "+module+","));
check("target-unconsumed",!u.has(target.source_git_sha1));
check("target-not-current-accepted",registry.every(r=>r.module!==module&&r.source?.git_blob!==target.source_git_sha1));
check("target-not-active73",active.subjects.every(r=>r.module!==module&&r.source?.git_blob!==target.source_git_sha1)&&!additions.includes(target.source_git_sha1));
const rm=new Set(registry.map(r=>r.module)),rs=new Set(registry.map(r=>r.source?.git_blob)),rss=new Set(registry.map(r=>r.source?.sha256)),ro=new Set(registry.map(r=>r.object?.git_blob)),ros=new Set(registry.map(r=>r.object?.sha256));
for(const [m,r]of Object.entries(plan.providers))check("no-current-provider-overlap:"+m,!rm.has(m)&&!rs.has(r.source.git_blob)&&!rss.has(r.source.sha256)&&!ro.has(r.object.git_blob)&&!ros.has(r.object.sha256));
check("consumption-exclusive-write",selected.includes('with path.open("xb")')&&selected.includes('new(destination,raw,0o444)')&&selected.includes("os.fsync(fd)"));
check("one-native-lane",selected.includes('fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)'));
check("durable-entry-before-execute",selected.indexOf("obj.consumption_path,obj.consumption_pin=consume_once(")<selected.indexOf("try:obj.execute()")&&selected.includes('need(not (CONSUMPTION/(T["source"]+".json")).exists(),"Source already entered locally")'));
check("no-private-or-ci-identity",selected.includes('"private_task_or_github_actions_identity_claimed":False')&&C.authority_kind==="EXACT_PUBLIC_GITHUB_RESERVATION"&&C.ci_route==="HELD_DISABLED_UNCHANGED");


check("resources600-8GiB-j1-750",eq(C.limits,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&C.runner_budget_seconds===750&&C.finalization_reserve_seconds===30&&selected.includes('str(lean), "-j1", "-s65536", "-DElab.async=false"'));
for(const n of ["stage","stop_group","native_environment","remaining"])check("original-method-alias:"+n,selected.includes('self.'+n+'=types.MethodType(O.Run.'+n+',self)'));
check("strict-warning-and-no-autoImplicit",selected.includes('"-DwarningAsError=true", "-DautoImplicit=false"'));
check("same-object-across-gates",["default replay","imported axiom audit","full literal audit"].every(s=>selected.includes('require(fingerprint(target) == pin, "New object changed after '+s+'")')));
check("all-four-ordered-pass-before-local-accept",selected.includes('ordered=(len(rows)==4 and [r["kind"] for r in rows]==STAGES')&&selected.includes('all(r["status"]=="PASS" and r["role"]=="leaf" for r in rows)')&&selected.includes("ok=original_ok and not errors and ordered"));
check("actual-inputs-final-revalidated",selected.includes('for r in self.ready["runtime_records"]:exact(r["path"],r)')&&selected.includes('for r in self.ready["context_files"]:exact(safe(self.root,r["path"]),r)'));
check("final-object-scope-exact125-plus-target",selected.includes('expected={str(self.support.module_path(m,".olean")) for m in self.providers}')&&selected.includes('expected<=found<=expected|{t}'));
check("failure-preserves-stages-and-object",selected.includes('"FAILED_OR_INCOMPLETE_PRESERVED"')&&selected.includes('"not_run_required_stages"')&&S.finalizer.body.includes('self.report["generated_objects_preserved"] = generated'));
check("canonical-finalizer-false",S.finalizer.body.includes('self.report["canonical_pool_admission"] = False'));
check("source-entry-once-no-loop",count(selected,"try:obj.execute()")===1&&count(selected,"obj.consumption_path,obj.consumption_pin=consume_once(")===1);
const initial=json("actual/SOURCE_HELPER_INITIAL_TOOL.json"),tested=json("actual/SOURCE_HELPER_SELECTED_TOOL.json"),integr=json("actual/INTEGRATION_TOOL.json"),integration=JSON.parse(integr.output.trim());
check("initial-test-error-preserved",initial.exit_code!==0&&initial.output.includes("Ran 9 tests")&&initial.output.includes("FAILED (errors=1)"));
check("selected9-tests-actual-pass",tested.exit_code===0&&/Ran 9 tests/.test(tested.output)&&/\bOK\b/.test(tested.output));
check("actual-integration125-250",integr.exit_code===0&&integration.providers===125&&integration.pairs===250&&integration.elapsed_ns===458033688&&integration.status==="PASS_EXACT_ORIGINAL124_PLUS_LOCAL_F894");
check("actual-integration-native-zero",integration.native_actions===0&&integration.source_entries===0&&integration.provider_builds===0&&integration.provider_replays===0);
check("actual-integration-original-candidate-qualified",eq(integration.config,file("CONFIG.local.json").pin));
check("actual-integration-query-counts",eq(integration.ordered_queries,[0,0,1,1]));
const testNames=s=>[...s.matchAll(/^\s+def (test_[A-Za-z0-9_]+)\(/gm)].map(m=>m[1]);
check("six-local-tests-source-retained",testNames(body("controls/test_local_consumer.py")).length===6);
check("selected17-test-source",testNames(S.tests.body).length===17&&new Set(testNames(S.tests.body)).size===17);
check("original-six-tests-retained",testNames(body("controls/test_local_consumer.py")).every(n=>testNames(S.tests.body).includes(n)));
check("selected-tests-config-sha",S.tests.body.includes('CONFIG_SHA="'+S.config.pin.sha256+'"'));
check("test-config-only-location-rebind",one(S.intermediate_tests.body,JSON.parse(S.intermediate_config.body).adapter_pin?S.intermediate_config.pin.sha256:"",S.config.pin.sha256)===S.tests.body);
check("ready125-probe-before-entry",S.tests.body.includes('A,"pairs",side_effect=ReachedPairs')&&S.tests.body.includes('self.ready_count_probe(125,125)')&&S.tests.body.includes('self.ready_count_probe(124,125)')&&S.tests.body.includes('self.ready_count_probe(125,124)'));
check("finalizer-tests-use-original-globals",S.tests.body.includes('self.O.LOCAL_FINALIZE_125.__globals__,self.O.__dict__')&&S.tests.body.includes('return self.O.LOCAL_FINALIZE_125(obj)'));
check("finalizer-positive-and-count-negative-tests",["test_finalizer125_preserves_all_rows_and_new_object","test_finalizer124_rejected","test_finalizer126_rejected"].every(n=>testNames(S.tests.body).includes(n)));
check("finalizer-integrity-negative-tests",["provider_object","provider_source","runtime","target_input","archive"].every(n=>testNames(S.tests.body).includes("test_finalizer_changed_"+n+"_rejected")));
check("synthetic-fixture-qualified",S.tests.body.includes("Synthetic bytes exercise finalization only. They are never passed to Lean.")&&S.tests.body.includes("synthetic-new-object-no-execution"));

check("review-scope-no-python-native",I.scope.python==="NOT_RUN"&&I.scope.native===0&&I.scope.host_probe===0&&I.scope.provider_payload_reads===0);
const passed=checks.filter(r=>r.pass).length,failed=checks.length-passed;
return {schema:"p196.consumer646137.independent-control-checks.v1",status:failed?"CHECKS_WITH_FINDINGS":"PASS_STATIC_CONTROL_CHECKS",
selected:{adapter:S.adapter.pin,config:S.config.pin,finalizer:S.finalizer.pin,source_helper:file("controls/source_successor.py").pin},
original_capsule:I.capsule.pin,passed,failed,checks,
findings:{resolved:["CONSUMER125-COUNT-01","CONSUMER125-FINALIZE-02"],open:failed?checks.filter(r=>!r.pass).map(r=>r.id):[]},
qualifications:{checks:"Actual pure JavaScript source/identity checks; no Python execution",provider_helper_author_owned:true,provider_helper_independent_peer:false,old_source_proofs_repeated:false,native:0,host:0,provider_payload_reads:0,selected17_tests:"NOT_RUN",full_preparation:"NOT_RUN",ready:null},
reviewer:"/root/lean_environment/retained169_scope_check"};
