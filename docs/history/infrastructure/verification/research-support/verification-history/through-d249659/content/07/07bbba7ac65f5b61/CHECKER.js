"use strict";
const H=new Function(I.hash_helper)();
const results=[];
function ck(label,ok,detail=null){results.push({label,pass:!!ok,...(!ok?{detail}:{} )});}
function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const triple=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
const obj=r=>JSON.parse(r.body);
function exactRecord(label,r){ck(label,eq(H.pin(r.body),triple(r.pin)));}
function method(s,name){const a=s.indexOf("    def "+name+"(");if(a<0)throw Error("Missing method "+name);let b=s.indexOf("\n    def ",a+1);if(b<0)b=s.indexOf("\ndef ",a+1);return s.slice(a,b<0?undefined:b);}
function tail(s){const a=s.indexOf("        common = [str(lean)");const b=s.indexOf("\n    def finalize(",a);if(a<0||b<0)throw Error("Missing four-action tail");return s.slice(a,b).trimEnd()+"\n";}
for(const group of ["controls","authority","custody","evidence"])for(const[k,r]of Object.entries(I[group]))exactRecord("pin:"+group+"/"+k,r);
for(const[n,O]of Object.entries(I.originals))for(const[k,r]of Object.entries(O))exactRecord("pin:original/"+n+"/"+k,r);
const A=I.controls.adapter.body,C=obj(I.controls.config),T=I.controls.tests.body;
ck("selected adapter exact",C.adapter_pin.git_blob==="6bcb204a0f42cccbb0e55473ed0d3ebb3a6b2a51"&&eq(C.adapter_pin,I.controls.adapter.pin));
ck("explicit owner and singleton selection",C.invocation_owner==="/root"&&C.automatic_target_iteration===false&&eq(C.selection_order,["late333","a0"]));
ck("CI held disabled",C.ci_route==="HELD_DISABLED_UNCHANGED");
ck("resource envelope",eq(C.limits,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&C.runner_budget_seconds===750&&C.finalization_reserve_seconds===30);
ck("local authority has no private-task identity",C.authority_kind==="EXACT_PUBLIC_GITHUB_RESERVATION"&&A.includes('"private_task_or_github_actions_identity_claimed":False'));
ck("no target iteration in main",A.includes('p.add_argument("--target",required=True,choices=tuple(SELECTED))')&&!A.includes("for name in SELECTED"));
ck("explicit reviewed config and readiness arguments",A.includes('"--config-sha256",required=True')&&A.includes('need(args.ready_sha256 is not None,"Explicit reviewed readiness required")'));
ck("exclusive marker durable before launch",A.indexOf('obj.consumption_path,obj.consumption_pin=consume_once')<A.indexOf('try:obj.execute()')&&A.includes('with path.open("xb")')&&A.includes("os.fsync(fd)")&&A.includes('new(destination,raw,0o444)'));
ck("single nonblocking native lane lock",A.includes("fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)"));
ck("already entered source and context rejected",A.includes('"Source already entered locally"')&&A.includes('"Context already entered"')&&A.includes('"Selected source is consumed"'));
ck("live object path is unavailable until selected compile",A.includes('need(not target.exists() and not (W/"evidence/LEAN_VERIFICATION.json").exists()'));
ck("source and cache modes read only",A.includes('new(dest,raw,0o444)')&&A.includes('"permissions":0o444'));
ck("exact file binding includes SHA and Git and length",A.includes('need(got=={k:expected[k] for k in got}')&&A.includes('before.st_mtime_ns')&&A.includes('before.st_ino'));
ck("no symlink input paths",A.includes("not path.is_symlink()")&&A.includes('need(not q.is_symlink(),"Symlink path")'));
ck("duplicate JSON keys rejected",A.includes('need(k not in out,"Duplicate JSON key")'));
for(const m of ["stage","stop_group","native_environment","remaining"]){
 ck("method alias:"+m,A.includes("self."+m+"=types.MethodType(O.Run."+m+",self)"));
 ck("original methods equal:"+m,method(I.originals.a0.runner.body,m)===method(I.originals.late333.runner.body,m));
}
const ta=tail(A),t0=tail(I.originals.a0.runner.body),t1=tail(I.originals.late333.runner.body);
ck("four gates tail literal in both originals",ta===t0&&ta===t1);
ck("four gates original tail pin",H.pin(ta).git_blob==="7b49ab1444ca90905dfc19e90c176a7132e10b0c");
ck("original selected finalizer direct call",A.includes("original_ok=self.support.Run.finalize(self)"));
ck("finalizer additionally requires four ordered successful leaf stages",A.includes('len(rows)==4 and [r["kind"] for r in rows]==STAGES')&&A.includes('all(r["status"]=="PASS" and r["role"]=="leaf" for r in rows)')&&A.includes("ok=original_ok and not errors and ordered"));
ck("local final integrity precedes inherited admission",A.indexOf('for r in self.ready["runtime_records"]:exact')<A.indexOf("original_ok=self.support.Run.finalize(self)")&&A.includes('self.report["component_verified_prefix"]=[]'));
ck("failure cannot retain accepted modules",A.includes('if not ok:\n            self.report["accepted_modules"]=[]')&&A.includes('component["accepted"]=False'));
ck("partial objects retained by inherited finalizer",method(I.originals.late333.runner.body,"finalize").includes('self.report["generated_objects_preserved"] = generated'));
ck("explicit missing-stage and completion accounting",A.includes('"not_run_required_stages"')&&A.includes('"FAILED_OR_INCOMPLETE_PRESERVED"')&&A.includes('self.evidence/"COMPLETION.json"'));
ck("local signals enter preserved finalization",A.includes("for sig in (signal.SIGTERM,signal.SIGINT)")&&A.includes("finally:\n            for sig,handler in previous.items()")&&A.includes("ok=obj.finalize()"));
ck("stage authority and control revalidation",A.includes("authority(self.config,self.target,self.providers)")&&A.includes('exact(self.consumption_path,self.consumption_pin)')&&A.includes('exact(ROOT/"CONFIG.local.json",self.config_pin)'));
ck("pure producer log file backed and finally copied",A.includes('stdout=stream,stderr=subprocess.STDOUT,timeout=75')&&A.includes('finally:\n            new(W/"evidence/ORIGINAL_PURE_CALL.json"'));
ck("original pure successful evidence mandatory",A.includes('"PASS_PURE_PREPARATION_UNACTIVATED"')&&A.includes('re.search(rb"Ran 9 tests\\b",log)')&&A.includes('re.search(rb"(?m)^OK$",log)'));
ck("a0 old actual pure evidence reuses original bytes",C.targets.a0.original_pure_evidence!==null&&C.targets.late333.original_pure_evidence===null);
ck("no network transport or private service in adapter",!/(?:urllib|requests|http\.client|git push|serotine\.|create_task\()/i.test(A));
ck("only process creation in local pure preparation",Array.from(A.matchAll(/subprocess\.(run|Popen)\(/g)).length===1);
const stages=["compile","default_replay","imported_axiom_audit","full_literal_audit"];
const registry=obj(I.authority.current_registry),consumed=obj(I.authority.current_consumption),join=obj(I.authority.current_join);
ck("current snapshot cardinality",registry.length===1053&&consumed.count===732&&consumed.consumed_source_ids.length===732&&new Set(consumed.consumed_source_ids).size===732&&consumed.automatic_reentry_allowed===false);
ck("public comment exact body and ID",I.public_reservation_read.value.id===8234562979&&I.public_reservation_read.value.body===I.authority.reservation.body&&eq(I.public_reservation_read.body_pin,I.authority.reservation.pin));
ck("public reservation preserves local ownership",I.authority.reservation.body.includes("Root972 owns local execution")&&I.authority.reservation.body.includes("RESERVED_NOT_ENTERED"));
const bindingNames={reservation:"reservation",registry:"current_registry",consumed:"current_consumption",adoption:"current_adoption",canonical:"current_canonical",join:"current_join"};
for(const[k,v]of Object.entries(bindingNames))ck("overlay binding:"+k,eq(C.current[k].pin,I.authority[v].pin));
for(const k of ["current_adoption","current_canonical"]){const r=obj(I.authority[k]);ck("actual adoption:"+k,r.adoption_authorized===true&&r.root_adoption_required===false&&eq(r.accepted_registry_after,I.authority.current_registry.pin)&&eq(r.consumption_after,I.authority.current_consumption.pin));}
const runtime=obj(I.custody.runtime_readiness),standard=obj(I.originals.late333.standard).files;
ck("exact runtime receipt pin",eq(C.runtime_readiness.pin,I.custody.runtime_readiness.pin));
ck("runtime custody only actual receipt",runtime.status==="PASS_EXACT_RUNTIME_CUSTODY_NO_NATIVE"&&runtime.failures.length===0&&runtime.lean_invocations===0&&runtime.checker_invocations===0&&runtime.provider_builds===0&&runtime.provider_replays===0);
ck("runtime exact scope",runtime.expected_standard_inputs===1471&&runtime.runtime_identity_inputs===5&&runtime.records.length===1476&&runtime.official_checker_source_records.length===21);
ck("official checker revision",runtime.official_checker_revision==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
const runtimeRows=[...runtime.records,...runtime.official_checker_source_records],rtByPath=new Map(runtimeRows.map(r=>[r.actual.path,r]));
ck("runtime paths unique",rtByPath.size===1497);
const st=new Map(standard.map(r=>[r.path,r]));
ck("standard inventory exact both originals",eq(I.originals.a0.standard.pin,I.originals.late333.standard.pin)&&standard.length===1471);
for(const r of runtime.records){
 let good=r.pass===true;
 if(r.kind==="original_standard_input")good=good&&eq(r.expected,st.get(r.expected.path))&&r.actual.path===C.toolchain+"/"+r.expected.path&&r.actual.bytes===r.expected.bytes&&r.actual.sha256===r.expected.sha256&&r.actual.permissions===r.expected.permissions;
 else good=good&&r.kind==="original_runtime_identity"&&r.actual.bytes===r.expected.bytes&&r.actual.sha256===r.expected.sha256;
 ck("runtime original identity:"+r.actual.path,good);
}
for(const r of runtime.official_checker_source_records)ck("official source identity:"+r.path,r.pass===true&&r.actual.git_blob===r.expected_git_blob&&r.actual.path===C.checker_root+"/"+r.path&&r.actual.permissions===parseInt(r.expected_mode.slice(-3),8));
const compiler=rtByPath.get(C.toolchain+"/bin/lean").actual,checker=rtByPath.get(C.checker_root+"/.lake/build/bin/lean4checker").actual;
ck("official compiler digest",compiler.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&compiler.bytes===8880);
ck("official checker exact binary",checker.bytes===154840392&&checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
const allA0=new Map(obj(I.originals.a0.closed).rows.map(r=>[r.module,r]));
for(const name of ["late333","a0"]){
 const O=I.originals[name],M=obj(O.manifest),D=C.targets[name],closed=obj(O.closed),plan=obj(O.plan),targets=obj(O.targets),s=targets[0],R=obj(I.custody["ready_"+name]),restore=obj(I.custody[name==="a0"?"restoration124":"restoration26"]),count=name==="a0"?124:26,q=name==="a0"?3:1;
 ck(name+":original manifest scope",M.provider_count===count&&M.target_count===1&&eq(D.manifest_pin,O.manifest.pin));
 const manifest=new Map(M.files.map(r=>[r.name,r.pin]));
 for(const[k,file]of Object.entries({runner:"HOSTED_RUNNER.py",prepare:"prepare_receiver.py",tests:"test_receiver_context.py",config:"CONFIG.unactivated.json",closed:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",targets:"TARGETS.json",standard:"STANDARD_LIBRARY_PINS.json",plan:name==="a0"?"SELECTED124_DEPENDENCY_PLAN.json":"SELECTED26_DEPENDENCY_PLAN.json"}))ck(name+":literal original file:"+file,eq(O[k].pin,manifest.get(file)));
 const old=obj(O.config);ck(name+":CI config remains disabled",old.enabled===false&&old.task===null&&old.current_control_review_pin===null);
 ck(name+":original target singleton",targets.length===1&&s.source_git_sha1===O.source.pin.git_blob&&R.source===s.source_git_sha1&&R.module===s.module&&eq(s.required_leaf_stage_order,stages));
 ck(name+":four query inventories",eq([s.source_queries.length,0,s.imported_axiom_queries.length,s.audit_queries.length],[q,0,q,q])&&s.literal_declarations===q);
 for(const[k,original]of [["source","source"],["audit","full"],["imported_axiom","imported"]]){
  const b=O[original];ck(name+":target body:"+k,eq(b.pin,manifest.get(s[k+"_archive_path"]))&&s[k+"_git_sha1"]===b.pin.git_blob&&s[k+"_pin"][0]===b.pin.bytes&&s[k+"_pin"][1]===b.pin.sha256);
  ck(name+":target imports:"+k,eq(Array.from(b.body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)).map(x=>x[1]),s[k+"_imports"]));
  ck(name+":exact query commands:"+k,eq(b.body.split("\n").filter(x=>x.trimStart().startsWith("#")),s[k+"_commands"]));
 }
 ck(name+":literal plan counts",(plan.inherited_provider_count??plan.provider_count)===count&&Object.keys(plan.pending_providers).length===0&&Object.keys(plan.providers).length===count&&plan.target_count===1&&plan.node_count===count+1&&closed.rows.length===count&&closed.provider_count===count);
 ck(name+":current target absent",!consumed.consumed_source_ids.includes(s.source_git_sha1)&&!registry.some(r=>r.module===s.module||r.source.git_blob===s.source_git_sha1||r.source.sha256===s.source_pin[1]));
 ck(name+":root current target join",join.targets.some(r=>r.source===s.source_git_sha1&&r.module===s.module&&r.consumed===false&&r.accepted===false));
 ck(name+":readiness precise configuration",R.status==="PASS_PURE_PREPARATION_UNENTERED"&&eq(R.config,I.controls.config.pin)&&eq(R.adapter,I.controls.adapter.pin)&&R.target===name&&R.provider_count===count&&eq(R.selected_target,s)&&R.original_runner===O.runner.pin.git_blob&&eq(R.original_manifest,O.manifest.pin));
 ck(name+":readiness native zero",R.native_actions===0&&R.provider_builds===0&&R.provider_replays===0);
 ck(name+":restoration exact count",restore.required===count&&restore.complete===count&&restore.rows.length===count&&restore.native_actions===0&&restore.provider_builds===0&&restore.provider_replays===0&&eq(D.restoration.pin,I.custody[name==="a0"?"restoration124":"restoration26"].pin));
 const objects=new Map(R.restored_accepted_objects.map(r=>[r.module,r])),restored=new Map(restore.rows.map(r=>[r.module,r])),context=new Map(R.context_files.map(r=>[r.path,r]));
 ck(name+":complete unique context",objects.size===count&&R.restored_accepted_objects.length===count&&context.size===count*2+3&&R.context_files.length===count*2+3);
 for(const p of closed.rows){
  const r=objects.get(p.module),v=restored.get(p.module),mp=p.module.replace(/\./g,"/");
  ck(name+":whole inherited row:"+p.module,eq(p,allA0.get(p.module)));
  ck(name+":original source tuple:"+p.module,eq(triple(p.selected_record.source),p.raw_source)&&eq(triple(p.selected_record.object),p.raw_object));
  ck(name+":staged object:"+p.module,!!r&&eq(triple({bytes:r.bytes,sha256:r.sha256,git_blob:r.object_git_blob}),p.raw_object)&&r.permissions===292&&r.object_path===R.context+"/work/objects/"+mp+".olean"&&r.provider_compilation_or_replay===false);
  ck(name+":staged source:"+p.module,!!r&&eq({bytes:r.source_identity.bytes,sha256:r.source_identity.sha256,git_blob:r.source_git_blob},p.raw_source)&&r.source_identity.permissions===292&&r.source_path===R.context+"/work/source/"+mp+".lean");
  ck(name+":restoration pair:"+p.module,!!v&&v.complete===true&&["source","object"].every(k=>v.files[k].status==="EXACT_WHOLE_READBACK"&&eq(v.files[k].pin,p["raw_"+k])));
  ck(name+":both staged context entries:"+p.module,["source","object"].every(k=>{const f=context.get("work/"+(k==="source"?"source":"objects")+"/"+mp+(k==="source"?".lean":".olean"));return !!f&&eq(triple(f),p["raw_"+k])&&f.permissions===292;}));
  ck(name+":no current canonical overlap:"+p.module,!registry.some(x=>x.module===p.module||x.source.git_blob===p.raw_source.git_blob||x.source.sha256===p.raw_source.sha256||x.object.git_blob===p.raw_object.git_blob||x.object.sha256===p.raw_object.sha256));
 }
 for(const[k,original]of [["source","source"],["audit","full"],["imported_axiom","imported"]]){const f=context.get("work/source/"+s[k+"_path"]);ck(name+":staged target:"+k,!!f&&eq(triple(f),O[original].pin)&&f.permissions===292&&R.source_paths.includes(R.context+"/work/source/"+s[k+"_path"]));}
 ck(name+":source path count",R.source_paths.length===3);
 ck(name+":runtime readiness complete unique",R.runtime_records.length===1497&&new Set(R.runtime_records.map(x=>x.path)).size===1497);
 for(const r of R.runtime_records)ck(name+":runtime frozen row:"+r.path,eq(r,rtByPath.get(r.path)?.actual));
 const report=obj(I.evidence["pure_"+name+"_report"]),log=I.evidence["pure_"+name+"_log"];
 ck(name+":actual original nine tests",report.status==="PASS_PURE_PREPARATION_UNACTIVATED"&&report.test_exit_code===0&&eq(report.test_output_pin,log.pin)&&report.manifest_sha256===O.manifest.pin.sha256&&report.native_actions===0&&report.provider_downloads===0&&report.provider_builds===0&&report.provider_replays===0&&/Ran 9 tests\b/.test(log.body)&&/^OK$/m.test(log.body));
 ck(name+":pure report every original input bound",eq(report.inputs.map(x=>[x.name,x.pin]),M.files.map(x=>[x.name,x.pin])));
 ck(name+":readiness exact pure evidence",eq(R.original_pure_tests.report,I.evidence["pure_"+name+"_report"].pin)&&eq(R.original_pure_tests.log,log.pin)&&R.original_pure_tests.reused_existing_actual_evidence===(name==="a0"));
}
const guard=obj(I.evidence.local_guard_result),guardlog=I.evidence.local_guard_log.body;
ck("actual ten local rejection/acceptance tests",guard.test_exit_code===0&&guard.native_actions===0&&guard.syntax.length===2&&guard.syntax.every(r=>r.syntax==="PASS")&&/Ran 10 tests\b/.test(guardlog)&&/^OK$/m.test(guardlog));
ck("ten test definitions",Array.from(T.matchAll(/^\s+def test_/gm)).length===10&&!/subprocess\.(?:run|Popen)\(/.test(T));
for(const n of ["no_reservation_rejected","changed_reservation_rejected","consumed_source_rejected","accepted_module_rejected","unconsumed_fixture_allowed","missing_exact_pair_rejected","changed_pair_rejected","exact_pair_fixture_allowed","consumption_exclusive_preserved","unselected_target_rejected"])ck("actual guard case:"+n,guardlog.includes("test_"+n+" ")&&guardlog.includes(" ... ok"));
const failed=results.filter(r=>!r.pass);
return {schema:"p196.retained.local-firstentry.peer-actual.v1",status:failed.length?"FAIL":"PASS",checks:results.length,failed:failed.length,failures:failed,checks_detail:results,native_actions:0,python_actions:0,objects_read:0,provider_replays:0,qualification:I.execution_scope};