function independentContext(files,I,P){
 const checks=[],c=(group,name,pass)=>checks.push({group,name,pass:pass===true});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.computed_git_blob}),count=(s,t)=>s.split(t).length-1;
 const A=JSON.parse(files["author/INPUT.json"]),S=JSON.parse(files["selected/scope.json"]),B=JSON.parse(files["selected/run-binding.inactive.json"]),C=files["selected/fresh2.py"],G=files["selected/helpers/standalone_gate.py"],X=files["selected/helpers/export_stage_bytes.py"];
 const E=n=>A.evidence.find(x=>x.name===n),base=JSON.parse(E("reviewed_baseline_input").body),BF=p=>base.files.find(x=>x.path===p).body,oldS=JSON.parse(BF("scope.json")),contract=JSON.parse(files["selected/Contract.json"]),proposal=JSON.parse(E("source_context_proposal").body);
 function blocks(raw){
  const out={},ls=raw.split("\n");let cls="";
  for(let i=0;i<ls.length;i++){
   if(/^class /.test(ls[i]))cls=ls[i].match(/^class ([A-Za-z0-9_]+)/)[1];
   if(/^def /.test(ls[i]))cls="";
   const m=ls[i].match(/^( {0}| {4})def (\w+)\(/);if(!m)continue;let j=i+1;const ind=m[1].length;
   while(j<ls.length){const l=ls[j];if(l.trim()&&!l.trim().startsWith("#")&&l.length-l.trimStart().length<=ind)break;j++;}
   out[(ind?cls+".":"")+m[2]]={start:i+1,end:j,body:ls.slice(i,j).join("\n")+"\n"};
  }return out;
 }
 const cb=blocks(C),ob=blocks(BF("fresh2.py")),gb=blocks(G),xb=blocks(X);
 const has=(gr,n,t,a)=>c(gr,n,a.every(x=>t.includes(x))),before=(gr,n,t,a,b)=>c(gr,n,t.includes(a)&&t.includes(b)&&t.indexOf(a)<t.indexOf(b));
 return {files,I,P,checks,c,eq,pin,count,A,S,B,C,G,X,E,BF,oldS,contract,proposal,cb,ob,gb,xb,has,before,interfaces:[]};
}

function checkCustodyAndTypes(Q){
 const{files,I,P,c,eq,pin,count,A,S,E,BF,contract,proposal,cb,ob,interfaces}=Q;
 const ids={
 "author/INDEX.json":"ac150631557f7d9a255a2260036ad383f2dc2d64","author/INPUT.json":"e74f3a1c850a7b1ee41b449e9ec8d16186e42214","author/VERIFIER.js":"5ce037bcaad6b3b048708da7bcb0dadf290c6de9","author/CHECKS.json":"fdd7c9cd3cc60473e707c8d2ef30143a3a39b297","author/AUTHOR_REVIEW.json":"fe1ba6ca28550668ebb22d5994d5d11fea3be040","author/CHECKER_HISTORY.json":"7465d34162c3b2b0a00f2eb0803acd690b8ae23a","author/INVERSE.json":"294163c9f052f9ee4204151347613f7d216b91b9"};
 for(const[p,id]of Object.entries(ids))c("custody","complete outer "+p,I(files[p]).git_blob===id);
 c("custody","13 unique selected/11 evidence bodies",A.files.length===13&&new Set(A.files.map(x=>x.path)).size===13&&A.evidence.length===11);
 for(const f of A.files){c("custody","selected identity "+f.path,eq(I(f.body),pin(f.record)));c("custody","literal selected "+f.path,files["selected/"+f.path]===f.body);}
 for(const e of A.evidence)c("custody","evidence identity "+e.name,eq(I(e.body),pin(e.record)));
 c("custody","whole inverse literal",files["author/INVERSE.json"]===JSON.stringify(A.inverse,null,2)+"\n");
 const ar=JSON.parse(files["author/CHECKS.json"]);
 c("custody","complete author375 reproduction",files["review/AUTHOR_REPRODUCTION.json"]===files["author/CHECKS.json"]&&ar.checks===375&&ar.failed===0);
 c("custody","source-only actions",A.python_executed===false&&A.python_AST_executed===false&&A.Lean_executed===false&&A.provider_requests===0&&A.ref_mutations===0&&A.inherited_checks_executed===false);
 const peer=JSON.parse(E("reviewed_baseline_peer").body);
 c("baseline","prior108 source-only review",peer.status==="PASS_SOURCE_COMPONENT_REVIEW"&&peer.independent.passed===108&&peer.independent.failed===0&&peer.qualification.full_host_review===false);
 for(const[p,k]of [["fresh2.py","controller"],["scope.json","scope"],["run-binding.inactive.json","inactive_binding"]])c("baseline","reviewed selected body "+p,eq(I(BF(p)),pin(peer.selected[k])));
 for(const p of ["helpers/standalone_gate.py","helpers/export_stage_bytes.py","helpers/exact_r95.py"])c("baseline","whole unchanged helper "+p,files["selected/"+p]===BF(p));
 const changed=["load_spec","FreshTwo.__init__","FreshTwo.prepare","FreshTwo.run","FreshTwo.close_receipt"],fresh=["FreshTwo.remaining","FreshTwo.auxiliary_unchanged","FreshTwo.process"];
 c("baseline","28 current/25 prior functions",Object.keys(cb).length===28&&Object.keys(ob).length===25);
 c("baseline","five changed original functions",eq(Object.keys(ob).filter(k=>cb[k]?.body!==ob[k].body).sort(),changed.sort()));
 c("baseline","three new functions",eq(Object.keys(cb).filter(k=>!ob[k]).sort(),fresh.sort()));
 for(const name of Object.keys(ob))if(!changed.includes(name))c("baseline","literal function "+name,cb[name]?.body===ob[name].body);
 c("baseline","20 whole function blocks literal",Object.keys(ob).filter(k=>cb[k]?.body===ob[k].body).length===20);
 for(const[n,t]of S.targets.entries()){
  const src=files["selected/"+t.source.path],a=files["selected/"+t.audit.path],st=t.full_statements[0],pub=P.declarations(src).filter(d=>d.header.startsWith("theorem ")),at=a.indexOf("example\n"),ah=a.slice(at,a.indexOf(":=",at)).trimEnd(),args=P.binderNames(pub[0]?.header||"");
  c("full interfaces","literal owner source "+n,src===proposal.targets[n].source_raw);
  c("full interfaces","literal owner audit "+n,a===proposal.targets[n].audit_raw);
  c("full interfaces","selected source/audit pins "+n,eq(I(src),pin(t.source))&&eq(I(a),pin(t.audit)));
  c("full interfaces","one public exact header "+n,pub.length===1&&pub[0].header===st.public_header);
  c("full interfaces","literal full audit header "+n,a.includes(st.full_header+st.header_delimiter));
  c("full interfaces","complete unspecialized type "+n,P.norm(ah.replace(/^example/,"theorem "+pub[0]?.name))===P.norm(pub[0]?.header||""));
  c("full interfaces","all arguments order "+n,eq(args,st.argument_names)&&args.length===[7,9][n]);
  c("full interfaces","one exact full application "+n,count(a,st.full_call)===1);
  c("full interfaces","source/imported axiom queries "+n,count(a,"#print axioms "+st.endpoint)===1&&(count(src,"#print axioms "+st.endpoint)===1||count(src,"#print axioms "+pub[0]?.name)===1));
  c("full interfaces","Foundation-only source/target-only audit "+n,eq([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"])&&eq([...a.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[t.module]));
  c("full interfaces","no source proof placeholders/custom axioms/native tactic "+n,!P.tokens(src).some(x=>["sorry","admit","axiom","native_decide"].includes(x)));
  c("full interfaces","raw audit no stray doc token "+n,!a.includes("/--"));
  c("full interfaces","selected native remains pending "+n,t.source_native_acceptance===null);
  interfaces.push({module:t.module,public_header:pub[0]?.header,arguments:args,full_application:st.full_call,source:I(src),audit:I(a)});
 }
 c("full interfaces","two endpoints/full16",interfaces.length===2&&interfaces.reduce((n,x)=>n+x.arguments.length,0)===16);
 c("full interfaces","six spatial correlated rows retained",count(interfaces[1].public_header,"([q i,q (i+1),q (i+2)] =")===6&&count(interfaces[1].public_header,"carry q (L-(i+3))")===6);
 c("full interfaces","namespace openings supplied by Foundation",A.foundation.body.includes("namespace DecimalDigits")&&A.foundation.body.includes("namespace FoldedDecimal"));
}

function checkContextAuthorityBudget(Q){
 const{I,c,eq,pin,count,A,S,B,C,G,E,oldS,contract,cb,gb,has,before}=Q;
 const wanted={fresh_modules:2,new_full_endpoints:2,explicit_arguments:16,source_compiles:2,same_object_replays:2,full_audit_files:2,native_stages:6,retained_parent_objects:25,retained_parent_context_files:60,new_fixed_source_audit_files:4,initial_context_files:64,final_context_objects:27,final_context_files:66,accepted_dependency_compiles:0,accepted_dependency_replays:0,infrastructure_compiles:0,canonical_ledger_entries_added:0};
 c("scope/context","exact scope count map",eq(S.counts,wanted)&&S.infrastructure.length===0);
 c("scope/context","whole60 parent context unchanged",eq(S.parent_context,oldS.parent_context)&&Object.keys(S.parent_context).length===60);
 for(const[p,r]of Object.entries(S.parent_context))c("scope/context","literal parent input "+p,eq(r,oldS.parent_context[p]));
 c("scope/context","25objects/35texts",Object.keys(S.parent_context).filter(x=>x.endsWith(".olean")).length===25&&Object.keys(S.parent_context).filter(x=>!x.endsWith(".olean")).length===35);
 c("scope/context","no Foundation ilean invented",!Object.keys(S.parent_context).some(x=>x.endsWith("LychrelDigitSums.ilean"))&&contract.parent_authority.Foundation_ilean_record===null);
 c("scope/context","one Foundation-only new-source dependency",S.dependency_closure.length===1&&S.dependency_closure[0].module==="P196.Foundations.LychrelDigitSums");
 c("scope/context","R95 exact Foundation pair",eq(I(A.foundation.body),pin(S.dependency_closure[0].source))&&S.dependency_closure[0].object.bytes===13922984&&S.dependency_closure[0].object.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
 c("scope/context","whole parent authority and genuine ledger unchanged",eq(S.parent_contract,oldS.parent_contract)&&eq(S.admitted_parent,oldS.admitted_parent)&&eq(B.parent,S.admitted_parent));
 c("scope/context","exact R95 runtime remains",eq(S.runtime,oldS.runtime)&&S.runtime.regular_file_count===4672&&S.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
 has("scope/context","all three exact authority/context joins",cb["FreshTwo.prepare"].body,['root_review["retained_context"] == s["parent_context"]','peer_review["final60_context"] == s["parent_context"]','parent["acceptance_record"]']);
 has("scope/context","new targets cannot replace admitted objects",cb["FreshTwo.prepare"].body,['row["module"] not in self.objects','row["module"] not in p["modules"]','len(self.context_snapshot()) == 64']);
 has("scope/context","final exact66/27/6 and all old files unchanged",cb["FreshTwo.run"].body,['len(self.objects) == 27','len(final) == 66','len(self.stage_records) == 6','all(self.objects[m] == old','all(final[p] == old']);
 c("inactive authority","exact inactive status",B.state==="INACTIVE_SOURCE_ONLY_OWNER_REVIEW_AND_EXECUTION_UNBOUND");
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"])c("inactive authority","NULL "+k,B[k]===null);
 c("inactive authority","compact and scope authority still NULL",B.compact_parent.status==="UNBOUND_NO_COMPACT_ARCHIVE_OBSERVED"&&B.compact_parent.archive_record===null&&S.future_compact_authority===null&&S.future_current_execution===null);
 has("inactive authority","inactive template rejected before native",cb.check_binding.body,['binding["state"] == "ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_TWO_FRESH"','"Inactive: future compact carrier and current execution remain unbound"']);
 before("inactive authority","binding check precedes preparation",cb.main.body,"check_binding(binding, spec)","prepared = CompactInput(spec, binding)");
 before("inactive authority","complete input authentication before gate",cb.main.body,"prepared.authenticate().materialize_runtime()","gate = FreshTwo");
 for(const env of ["GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW","GITHUB_JOB"])c("inactive authority","current exact environment "+env,cb.check_binding.body.includes('os.environ.get("'+env+'")'));
 has("inactive authority","current source/base/review run/job a1",cb.check_binding.body,['("source_commit", "base_commit", "root_input_review")','binding["attempt"] == 1','binding["job_id"] > 0','binding["run_id"] > 0']);
 has("inactive authority","exact controller/scope binds",cb.check_binding.body,['valid_pin(binding["scope_record"], "scope") == SPEC','valid_pin(binding["controller_record"], "controller")']);
 has("inactive authority","fresh compact cannot conflate historical/current",cb.check_binding.body,['ROOT_AUTHENTICATED_COMPACT25_CUSTODY','c["artifact_id"] != binding["parent"]["artifact_id"]','c["source_commit"] != binding["source_commit"]','c["primary_artifact_id"] != c["artifact_id"]']);
 has("inactive authority","transport not proof/interoperability credit",cb.check_binding.body,['c["source_compiles_claimed"] == 0','c["new_mathematical_credit"] == 0','c["interoperability_success_required"] is False']);
 c("inactive authority","no workflow/provider route in component",!A.files.some(x=>/\.(yml|yaml)$/.test(x.path))&&contract.carrier_plan.host_authored_here===false&&contract.no_execution_or_mutation.provider===0);
 c("inactive authority","whole nested compact future route remains separate",contract.carrier_plan.required_unchanged_nested_path==="original/compact320.zip"&&contract.carrier_plan.future_current_carrier===null);
 c("budget","aggregate1800/audit60/cleanup3/8GiB literal",eq(S.limits,oldS.limits)&&S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&S.limits.per_audit_wall_seconds===60&&S.limits.cleanup_wall_seconds===3&&S.limits.virtual_memory_bytes===8589934592);
 for(const[n,t]of S.targets.entries()){
  c("budget","module1190 wall/CPU shared "+n,eq(t.module_limits,{native_wall_seconds:1190,native_cpu_seconds:1190,cleanup_wall_seconds:3}));
  c("budget","stage1200 outer ceilings "+n,eq(t.stage_limits,{wall_seconds:1200,cpu_seconds:1200}));
 }
 before("budget","single wall origin before all3 stages",cb["FreshTwo.run"].body,"self.module_started = time.monotonic()", 'for kind in ("compile", "replay", "audit"):');
 before("budget","single CPU origin before all3 stages",cb["FreshTwo.run"].body,"self.module_cpu_start =", 'for kind in ("compile", "replay", "audit"):');
 c("budget","no stage budget-origin reset",count(cb["FreshTwo.run"].body,"self.module_started =")===1&&count(cb["FreshTwo.run"].body,"self.module_cpu_start =")===1);
 has("budget","wall and measured child CPU decremented",cb["FreshTwo.remaining"].body,['module["native_wall_seconds"] - (time.monotonic() - self.module_started)','g.resource.RUSAGE_CHILDREN','- self.module_cpu_start.ru_utime - self.module_cpu_start.ru_stime','module["native_cpu_seconds"] - used_cpu']);
 has("budget","minimum of aggregate module and stage",cb["FreshTwo.remaining"].body,['super().remaining()','min(wall, module_wall), min(cpu, module_cpu)','min(wall, active["wall_seconds"])','min(cpu, active["cpu_seconds"])','require(module_wall > 0','require(module_cpu >= 1']);
 has("budget","60s audit remains tighter",gb["StandaloneGate.stage"].body,['cap = self.limits["per_audit_wall_seconds"]']);
 has("budget","OS resource bounds",gb["StandaloneGate.child_limits"].body,["resource.RLIMIT_AS","resource.RLIMIT_CPU","resource.RLIMIT_FSIZE",'self.limits["virtual_memory_bytes"]','self.limits["per_output_file_bytes"]']);
 has("budget","stage process gets computed remaining cap",gb["StandaloneGate.process"].body,['wall, cpu = self.remaining()','timeout = min(wall, stage_limit)']);
 has("budget","singleCPU and clean fixed env",gb["StandaloneGate.__init__"].body,['os.sched_setaffinity(0, {self.cpu})','"LEAN_NUM_THREADS": "1"','"KERNEL_REPLAY_JOBS": "1"','"LEAN_PATH": str(self.context)','"LEAN_SYSROOT": str(self.runtime / "runtime/toolchain")']);
 c("historical charge","actual spatial failure record retained",E("spatial_repair").body.includes("28.735116752002796")&&E("spatial_repair").body.includes("cause unknown")&&contract.spatial_history.prior_failure_cause==="UNKNOWN"&&contract.spatial_history.selected_native_acceptance===null);
 c("historical charge","fresh1190 is not claimed lifetime1190",!C.includes("28.735116752002796")&&!C.includes("prior_module_cost")&&count(cb["FreshTwo.run"].body,"self.module_started = time.monotonic()")===1);
 c("historical charge","old failure not erased/reclassified",contract.spatial_history.old_charge_reset===false&&contract.spatial_history.old_failed_source==="8365a45421f3f4a6541142c290f9c481a202d458");
 has("historical charge","fresh measured costs separately recorded",cb["FreshTwo.run"].body,['"historical_owner_charges_changed": False','"budget_reset_between_native_stages": False','"wall_elapsed_including_stage_evidence_seconds"','"measured_child_cpu_seconds"']);
}

function checkProcessAndCapture(Q){
 const{c,eq,count,S,C,G,X,E,contract,cb,gb,xb,has,before}=Q;
 has("strict process","four strict compiler flags",G,['"-j1"','"-DautoImplicit=false"','"-DElab.async=false"','"-DwarningAsError=true"']);
 has("strict process","fresh work refuses collisions/overlap",gb["StandaloneGate.__init__"].body,['not self.work.exists() and not self.work.is_symlink()','not self.inputs.is_relative_to(self.work)','not self.runtime.is_relative_to(self.work)']);
 has("strict process","fresh stage and exclusive raw files",gb["StandaloneGate.process"].body,['stage.mkdir(parents=True, exist_ok=False)','out_path.open("xb")','err_path.open("xb")']);
 before("strict process","start receipt before child",gb["StandaloneGate.process"].body,'write_json(stage / "started.json", start)','subprocess.Popen');
 has("strict process","owned group and signal-safe PID assignment",gb["StandaloneGate.process"].body,['signal.pthread_sigmask(signal.SIG_BLOCK','start_new_session=True','signal.pthread_sigmask(signal.SIG_SETMASK','kill_group()']);
 has("strict process","timeout and stream overflow kill",gb["StandaloneGate.process"].body,['if left <= 0:','timed = True','if stdout.tell() > self.limits["per_stream_bytes"]','overflow = True','kill_group()']);
 has("strict process","unconditional SIGKILL/reap/3sec bound",gb["StandaloneGate.process"].body,['# Cleanup is unconditional even if the process leader has already exited.','signal.SIGKILL','deadline = time.monotonic() + self.limits["cleanup_wall_seconds"]','proc.wait(timeout=max(0.01','cleanup_error = "Owned process group survived cleanup"']);
 has("strict process","fsync and full raw identities",gb["StandaloneGate.process"].body,['stdout.flush()','stderr.flush()','os.fsync(stdout.fileno())','os.fsync(stderr.fileno())','stdout_record = file_record','stderr_record = file_record']);
 has("strict process","success requires rc0/no warning/no residual",gb["StandaloneGate.process"].body,['passed = returncode == 0 and complete and failure is None and not warning and not residual_group','write_json(stage / "process-result.json", rec)','require(passed,']);
 has("same-object stages","compile refuses an existing object",gb["StandaloneGate.stage"].body,['require(module not in self.objects','"-o", row["context_object"], row["context_source"]']);
 has("same-object stages","official replay exact new module",gb["StandaloneGate.stage"].body,['classification == "NEW_SOURCE" and module in self.objects','command = [str(self.checker), "-v", module]','Official replay changed its object or imports']);
 has("same-object stages","full audit imported exact statements",gb["StandaloneGate.stage"].body,['row["context_audit"]','expected_prints = [s["endpoint"] for s in row["full_statements"]]','Imported audit changed objects or source bytes']);
 has("same-object stages","axiom exact endpoints and allowed names",gb.observed_axioms.body,['set(values) == set(expected)','set(x) <= set(allowed)','Duplicate printed axiom endpoint']);
 c("same-object stages","standard allowlist only",eq(S.allowed_axioms,["Classical.choice","Quot.sound","propext"]));
 has("same-object stages","each stage complete command/context/error",gb["StandaloneGate.stage"].body,['"context_before": before','"context_after": after','"direct_dependency_objects": direct','"command": command','"error": integrity_error','require(integrity_error is None']);
 before("same-object stages","protection before native stage",gb["StandaloneGate.stage"].body,"self.protected_unchanged()","self.process(name, command, cap)");
 has("same-object stages","compile/audit axioms must agree",cb["FreshTwo.run"].body,['observations["compile"] == observations["audit"]','"Fresh source/full imported audit axiom observations differ"']);
 c("N4 ilean","N4-only requested output outside66",S.targets[0].auxiliary_ilean!==null&&S.targets[0].auxiliary_ilean.part_of_strict_context===false&&S.targets[1].auxiliary_ilean===null);
 has("N4 ilean","only exact N4 compile command mutated",cb["FreshTwo.process"].body,['name.endswith("-compile") and command == expected','"-o", row["context_object"], row["context_source"]']);
 before("N4 ilean","real-i before inherited process/receipts",cb["FreshTwo.process"].body.slice(cb["FreshTwo.process"].body.indexOf("        expected =")),'command[-1:-1] = ["-i", str(path)]','super().process(name, command, stage_limit)');
 has("N4 ilean","fresh owned non-symlink output",cb["FreshTwo.process"].body,['path.parent == self.evidence / "auxiliary-products"','not path.parent.is_symlink()','not path.exists() and not path.is_symlink()']);
 has("N4 ilean","nonempty bounded readonly full fingerprint",cb["FreshTwo.process"].body,['g.file_record(path, policy["maximum_bytes"])','record["bytes"] > 0','path.chmod(0o444)']);
 has("N4 ilean","complete command/source/identity receipt",cb["FreshTwo.process"].body,['"source": g.source_pin(row)','"command": list(command)','"record": record','"os_file_size_limit_bytes"']);
 has("N4 ilean","failed/partial output captured",cb["FreshTwo.process"].body,['status = "FAILED_OR_PARTIAL_COMPILER_OUTPUT"','except BaseException as error:','finally:','if record is None and (path.exists() or path.is_symlink())','"failure": failure, "partial_record_error": partial_error']);
 has("N4 ilean","receipt retained/raw exported",cb["FreshTwo.process"].body,['g.write_json(self.evidence / "n4-ilean-original.json", receipt)','self.export("required", "n4-ilean-original.json")']);
 has("N4 ilean","no Foundation ilean/math credit",cb["FreshTwo.process"].body,['"part_of_strict_context": False','"separate_mathematical_credit": 0','"Foundation_ilean_created": False']);
 has("N4 ilean","exact output set and full unchanged fingerprints",cb["FreshTwo.auxiliary_unchanged"].body,['exact_paths(directory) == expected','g.file_record(g.regular_path(self.evidence, saved["evidence_path"])','actual == saved["record"]']);
 c("N4 ilean","before/after every stage/final checks",count(cb["FreshTwo.run"].body,"self.auxiliary_unchanged()")===3);
 has("N4 ilean","one final N4 output required",cb["FreshTwo.run"].body,['set(auxiliary) == {self.scope["targets"][0]["module"]}','"auxiliary_outputs_in_strict_context": False']);
 c("N4 ilean","official4.19 -i contract supplied",E("official_lean_cli_v4_19_0").body.includes("create ilean file")&&E("official_lean_cli_v4_19_0").body.includes("ilean_fn = optarg"));
 c("N4 ilean","whole binary retention distinct from metadata console export",contract.ilean.whole_file_retained_in_child_evidence===true&&contract.ilean.binary_console_export===false&&contract.ilean.raw_receipt_export===true);
 has("complete capture","whole raw bytes/hash/chunks",xb["RawStageExporter.emit"].body,['raw_bytes_not_reserialized','base64.b64encode(raw)','sha.hexdigest() == pin["sha256"]','git.hexdigest() == pin["git_blob"]','self.g.file_record(path, maximum) == original']);
 has("complete capture","all six required originals per stage",X,['("started.json", "process-result.json", "stdout.bin", "stderr.bin")','"stage-inputs/" + name + ".json"','"stage-results/" + name + ".json"']);
 has("complete capture","missing file explicit/no fabrication",xb["RawStageExporter.required"].body,['self.missing_members.add(member)','"raw_bytes_invented": False']);
 has("complete capture","stage exports even failure",cb["FreshTwo.run"].body,['finally:','self.export("stage", name)']);
 has("complete capture","complete export required for full acceptance",cb["FreshTwo.run"].body,['not self.export_errors and not self.raw_exporter.missing_members','"Native originals remain retained but raw export did not complete"']);
 has("complete capture","failed batch/partial object qualified",cb["FreshTwo.close_receipt"].body,['FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE','"present_fresh_objects": partial','"partial_object_presence_is_not_acceptance": True','"raw_export_errors": self.export_errors']);
 has("complete capture","attempt receipt plus existing raw collection",cb["FreshTwo.close_receipt"].body,['"attempt-result.json"','self.raw_exporter.collect_existing()','"raw-export-summary.json"']);
 c("complete capture","no full host/dispatch clearance inferred",contract.carrier_plan.host_authored_here===false&&contract.pending.current_carrier_binding===true&&contract.pending.activation===true);
}

function checkCompleteInverse(Q){
 const{files,I,c,eq,pin,A,BF}=Q,inv=JSON.parse(files["author/INVERSE.json"]);
 c("inverse","13 whole pairs/48 reversible positions",inv.pairs.length===13&&inv.pairs.reduce((n,p)=>n+p.stages.length,0)===48&&inv.counts.positions===48);
 for(const p of inv.pairs){
  c("inverse","before identity "+p.path,eq(I(p.before),pin(p.before_record)));
  c("inverse","after identity "+p.path,eq(I(p.after),pin(p.after_record)));
  c("inverse","selected literal after "+p.path,p.after===files["selected/"+p.path]);
  let f=p.before;
  for(const[i,e]of p.stages.entries()){
   c("inverse","forward span "+p.path+" #"+(i+1),f.slice(e.position,e.position+e.before.length)===e.before);
   f=f.slice(0,e.position)+e.after+f.slice(e.position+e.before.length);
  }
  c("inverse","complete forward "+p.path,f===p.after);
  let b=p.after;
  for(const[i,e]of [...p.stages].reverse().entries()){
   c("inverse","inverse span "+p.path+" #"+(p.stages.length-i),b.slice(e.position,e.position+e.after.length)===e.after);
   b=b.slice(0,e.position)+e.before+b.slice(e.position+e.after.length);
  }
  c("inverse","complete inverse "+p.path,b===p.before);
  if(p.kind==="DERIVED_FROM_REVIEWED_COMPONENT")c("inverse","complete reviewed baseline restored "+p.path,b===BF(p.path));
  if(p.kind==="LITERAL_COPY")c("inverse","unchanged literal boundary "+p.path,p.before===p.after&&p.stages.length===0);
 }
 c("inverse","six retained whole intermediate checkpoints",inv.intermediate_checkpoints.length===6);
 for(const x of inv.intermediate_checkpoints){
  const p=inv.pairs.find(p=>p.path===x.path);let raw=p.before;
  for(const e of p.stages.slice(0,x.stages_from_baseline))raw=raw.slice(0,e.position)+e.after+raw.slice(e.position+e.before.length);
  c("inverse","full intermediate "+x.name,raw===x.body&&eq(I(raw),pin(x.record)));
 }
 const h=JSON.parse(files["author/CHECKER_HISTORY.json"]);
 c("checker history","375/1 expected-hash failure preserved",h.prior_check_counts.checks===375&&h.prior_check_counts.failed===1&&h.prior_check_counts.failure==="exact byte utility"&&h.runtime_changed===false);
 c("checker history","complete corrected verifier selected",files["author/VERIFIER.js"]===h.after);
 c("checker history","both full checker bodies retained",eq(I(h.before),pin(h.before_record))&&eq(I(h.after),pin(h.after_record)));
 c("checker history","unchanged20372-byte no-LF utility",I(A.utility.body).bytes===20372&&I(A.utility.body).git_blob==="61094a018a439ca09337395e61977ffd1612c009");
}
function verifyN4SpatialIndependent(files,I,P){
 const Q=independentContext(files,I,P);
 checkCustodyAndTypes(Q);checkContextAuthorityBudget(Q);checkProcessAndCapture(Q);checkCompleteInverse(Q);
 const groups={},failed=Q.checks.filter(x=>!x.pass);
 for(const r of Q.checks){groups[r.group]??={checks:0,passed:0,failed:0};groups[r.group].checks++;groups[r.group][r.pass?"passed":"failed"]++;}
 return {schema:"p196-n4-spatial-independent-component-checks-v1",status:failed.length?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_COMPONENT_ONLY_EXECUTION_UNBOUND",checks:Q.checks.length,passed:Q.checks.length-failed.length,failed:failed.length,group_count:Object.keys(groups).length,groups,failures:failed,records:Q.checks,full_interfaces:Q.interfaces,scope:{modules:2,endpoints:2,arguments:16,stages:6,parent_objects:25,parent_context_files:60,final_objects:27,final_context_files:66,N4_auxiliary_ilean_outside_context:1},actions:{Python:0,Python_AST:0,Lean:0,native:0,provider_originals:0,binary_reads:0,ref_or_workflow_mutations:0},qualification:{component_only:true,host_review_separate:true,activation:false,historical_spatial_cost_preserved:true,historical_spatial_cost_deducted_by_controller:false,new_attempt_module_cap_only:true}};
}
