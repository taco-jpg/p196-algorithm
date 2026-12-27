function verifyN4SpatialTwoLeafSource(input, U) {
  if (!U) U = Function(input.utility.body + ";return P196RawDataBytes;")();
  const checks = [];
  const check = (name, pass) => checks.push({name, pass: pass === true});
  const stable = x => x === null || typeof x !== "object" ? JSON.stringify(x) : Array.isArray(x) ? "[" + x.map(stable).join(",") + "]" : "{" + Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",") + "}";
  const equal = (a,b) => stable(a) === stable(b);
  const identity = raw => U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));
  const pin = rec => ({bytes:rec.bytes,sha256:rec.sha256,git_blob:rec.git_blob || rec.computed_git_blob});
  const count = (text, part) => text.split(part).length - 1;
  const file = name => input.files.find(f=>f.path===name);
  const evidence = name => input.evidence.find(e=>e.name===name);
  const method = (raw, name, startAt=0) => {
    const r = new RegExp("^    def "+name+"\\(","m"), part=raw.slice(startAt), rel=part.search(r);
    if(rel<0) throw Error("Missing method "+name);
    const from=startAt+rel, tail=raw.slice(from+1), next=tail.search(/^    def /m);
    return raw.slice(from,next<0?undefined:from+1+next);
  };
  check("source-only input status", input.status === "COMPLETE_SOURCE_ONLY_CURRENT_EXECUTION_UNBOUND");
  check("thirteen complete selected files", input.files.length === 13 && new Set(input.files.map(f=>f.path)).size === 13);
  for(const f of input.files) check("whole selected identity: "+f.path,equal(pin(identity(f.body)),pin(f.record)));
  for(const e of input.evidence) check("whole evidence identity: "+e.name,equal(pin(identity(e.body)),pin(e.record)));
  check("exact byte utility",identity(input.utility.body).computed_git_blob==="61094a018a439ca09337395e61977ffd1612c009");
  check("whole Foundation source",identity(input.foundation.body).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  const baseline=JSON.parse(evidence("reviewed_baseline_input").body);
  const proposal=JSON.parse(evidence("source_context_proposal").body);
  const scope=JSON.parse(file("scope.json").body);
  const oldScope=JSON.parse(baseline.files.find(f=>f.path==="scope.json").body);
  const binding=JSON.parse(file("run-binding.inactive.json").body);
  const oldBinding=JSON.parse(baseline.files.find(f=>f.path==="run-binding.inactive.json").body);
  const controller=file("fresh2.py").body;
  const oldController=baseline.files.find(f=>f.path==="fresh2.py").body;
  const engine=file("helpers/standalone_gate.py").body;
  const api=JSON.parse(file("API.json").body), contract=JSON.parse(file("Contract.json").body);
  const ids={
    "scope.json":"6ee47fc6b84f1a0c56f1e8ae58479d2b570e7ab3",
    "fresh2.py":"89d0c96efd1e209c5730eb9c564379dda5c1ba97",
    "run-binding.inactive.json":"973283f4606bcb7d4e2788973b01876f6d3e08b3"
  };
  for(const [name,sha] of Object.entries(ids)) check("selected runtime pin: "+name,identity(file(name).body).computed_git_blob===sha);
  const unchangedScopeKeys=Object.keys(oldScope).filter(k=>!["status","counts","targets","dependency_closure","fixed_input_files","qualification"].includes(k));
  check("scope top-level schema unchanged",equal(Object.keys(scope),Object.keys(oldScope)));
  for(const k of unchangedScopeKeys) check("unchanged scope field: "+k,equal(scope[k],oldScope[k]));
  const countDiff=Object.keys(oldScope.counts).filter(k=>!equal(scope.counts[k],oldScope.counts[k]));
  check("only scope count change is full arguments",equal(countDiff,["explicit_arguments"])&&scope.counts.explicit_arguments===16);
  check("fixed exact stage/object/context counts",equal([scope.counts.fresh_modules,scope.counts.new_full_endpoints,scope.counts.native_stages,scope.counts.retained_parent_objects,scope.counts.retained_parent_context_files,scope.counts.initial_context_files,scope.counts.final_context_objects,scope.counts.final_context_files],[2,2,6,25,60,64,27,66]));
  check("only Foundation logical dependency",scope.dependency_closure.length===1 && scope.dependency_closure[0].module==="P196.Foundations.LychrelDigitSums");
  check("all sixty parent records literal",Object.keys(scope.parent_context).length===60&&equal(scope.parent_context,oldScope.parent_context));
  check("twenty-five existing olean files",Object.keys(scope.parent_context).filter(p=>p.endsWith(".olean")).length===25);
  check("no retained Foundation ilean invented",!Object.keys(scope.parent_context).some(p=>p.endsWith("LychrelDigitSums.ilean")));
  const expectedSources=["673f66619f52acd35fedf116da3c52bd00d17335","07931447f45f57d19d32a7da3333c0e3693cab30"];
  const expectedAudits=["aec016117c26f5c24601173be1af376c776f2804","a950288f604f1985e57e0dfbf9a7ebf030f76125"];
  for(let i=0;i<2;i++){
    const t=scope.targets[i], p=proposal.targets[i], src=file(t.source.path), audit=file(t.audit.path), h=t.full_statements[0];
    check("owner source literal "+i,src.body===p.source_raw && identity(src.body).computed_git_blob===expectedSources[i]);
    check("owner full audit literal "+i,audit.body===p.audit_raw && identity(audit.body).computed_git_blob===expectedAudits[i]);
    check("source pin join "+i,equal(pin(src.record),pin(t.source))&&equal(pin(src.record),pin(t)));
    check("audit pin join "+i,equal(pin(audit.record),pin(t.audit)));
    check("Foundation-only exact imports "+i,equal([...src.body.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"])&&equal(t.imports,["P196.Foundations.LychrelDigitSums"]));
    check("complete one endpoint "+i,t.full_statements.length===1&&h.explicit_arguments===[7,9][i]&&h.argument_names.length===[7,9][i]);
    check("full public type literal "+i,count(src.body,h.public_header+" := by")===1);
    check("full imported type literal "+i,count(audit.body,h.full_header+h.header_delimiter)===1);
    check("full supplied application literal "+i,count(audit.body,h.full_call)===1);
    check("exact full audit delimiter "+i,h.header_delimiter===([":=",":= by"][i])&&h.full_header.endsWith(" "));
    check("new target never replaces parent "+i,!scope.parent_contract.modules.includes(t.module)&&!Object.keys(scope.parent_context).includes(t.context_object));
    check("exact per-stage ceiling "+i,equal(t.stage_limits,{wall_seconds:1200,cpu_seconds:1200}));
    check("one cumulative module ceiling "+i,equal(t.module_limits,{native_wall_seconds:1190,native_cpu_seconds:1190,cleanup_wall_seconds:3}));
    check("API row complete literal "+i,equal(api.targets[i].full_statements,t.full_statements)&&equal(api.targets[i].source,t.source)&&equal(api.targets[i].audit,t.audit));
    check("new source status remains pending "+i,t.source_native_acceptance===null&&t.classification==="NEW_SOURCE");
  }
  check("four new fixed texts exact",equal(scope.fixed_input_files.map(x=>x.record.git_blob),[expectedSources[0],expectedAudits[0],expectedSources[1],expectedAudits[1]]));
  check("six ordered native stage names",equal(api.ordered_stages.map(x=>x.name),["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"]));
  check("audit arities seven and nine",equal(api.ordered_stages.filter(x=>x.kind==="audit").map(x=>x.full_arguments),[7,9]));
  for(const f of input.files.filter(f=>f.path.startsWith("helpers/"))) check("literal established helper: "+f.path,f.body===baseline.files.find(b=>b.path===f.path).body);
  check("strict engine exact c7b3",identity(engine).computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  check("unchanged strict compiler flags",engine.includes('FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]'));
  for(const name of ["check_binding","load_spec","local_module","exact_paths"]){
    if(name==="load_spec") continue;
    const fn=(raw,n)=>{const start=raw.indexOf("\ndef "+n+"(");const rem=raw.slice(start+1);const next=rem.slice(1).search(/^\S/m);return start<0?"":raw.slice(start+1,next<0?undefined:start+2+next);};
    check("top-level stable function "+name,fn(controller,name)===fn(oldController,name));
  }
  const compact=raw=>raw.slice(raw.indexOf("class CompactInput:"),raw.indexOf("class FreshTwo("));
  check("whole compact admission/runtime reader literal",compact(controller)===compact(oldController));
  check("parent receipt validator literal",method(controller,"validate_parent_receipt")===method(oldController,"validate_parent_receipt"));
  check("compiler observer literal",method(controller,"observed_compiler")===method(oldController,"observed_compiler"));
  check("raw exporter method literal",method(controller,"export")===method(oldController,"export"));
  check("checked_pin alias retained",count(controller,"checked_pin = valid_pin")===1);
  const remaining=method(controller,"remaining",controller.indexOf("class FreshTwo"));
  for(const text of ['wall, cpu = super().remaining()','module["native_wall_seconds"] - (time.monotonic() - self.module_started)','g.resource.getrusage(g.resource.RUSAGE_CHILDREN)','module["native_cpu_seconds"] - used_cpu','require(module_wall > 0','require(module_cpu >= 1','wall, cpu = min(wall, module_wall), min(cpu, module_cpu)','wall = min(wall, active["wall_seconds"])','cpu = min(cpu, active["cpu_seconds"])']) check("budget narrowing source: "+text,remaining.includes(text));
  const run=method(controller,"run"), close=method(controller,"close_receipt");
  check("one wall start per module",count(run,"self.module_started = time.monotonic()")===1 && run.indexOf("self.module_started = time.monotonic()")<run.indexOf('for kind in ("compile", "replay", "audit")'));
  check("one CPU start per module",count(run,"self.module_cpu_start = g.resource.getrusage")===1 && run.indexOf("self.module_cpu_start =")<run.indexOf('for kind in ("compile", "replay", "audit")'));
  check("no reset between native stages declared",run.includes('"budget_reset_between_native_stages": False'));
  check("historical charges unchanged declared",run.includes('"historical_owner_charges_changed": False'));
  check("strict stage calls only new source",count(run,'self.stage(number, kind, row, "NEW_SOURCE")')===1);
  check("module budget rechecked before accepted record",run.indexOf("self.remaining()",run.indexOf('for kind in'))<run.indexOf('self.accepted[row["module"]] ='));
  check("module observations survive failure",close.includes('"module_budget_observations": self.module_budget_observations'));
  check("module cumulative actual child CPU retained",run.includes('"measured_child_cpu_seconds": (used.ru_utime + used.ru_stime'));
  check("module limits cleared in finally",run.includes("self.active_module_limits = None"));
  check("aggregate limits remain1800",scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800);
  check("audit wall remains60",scope.limits.per_audit_wall_seconds===60&&engine.includes('cap = self.limits["per_audit_wall_seconds"]'));
  check("cleanup remains3",scope.limits.cleanup_wall_seconds===3&&engine.includes('deadline = time.monotonic() + self.limits["cleanup_wall_seconds"]'));
  check("memory/j1/default stack unchanged",scope.limits.virtual_memory_bytes===8589934592&&scope.limits.threads===1&&scope.limits.one_cpu===true&&scope.limits.default_stack_unchanged===true);
  const process=method(engine,"process"), limits=method(engine,"child_limits");
  check("returned budget feeds inherited real timeout",process.includes("wall, cpu = self.remaining()")&&process.includes("timeout = min(wall, stage_limit)"));
  check("returned CPU feeds inherited child limits",process.includes("preexec_fn=lambda: self.child_limits(cpu, inherited_mask)")&&limits.includes("resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))"));
  check("inherited per-file OS cap covers ilean",limits.includes("resource.setrlimit(resource.RLIMIT_FSIZE")&&limits.includes('self.limits["per_output_file_bytes"]'));
  check("owned group cleanup retains unconditional kill",process.includes("Cleanup is unconditional even if the process leader has already exited.")&&process.includes("kill_group()"));
  check("only N4 receives ilean policy",scope.targets[0].auxiliary_ilean.required_after_compile===true&&scope.targets[1].auxiliary_ilean===null);
  const aux=method(controller,"auxiliary_unchanged"), command=method(controller,"process",controller.indexOf("class FreshTwo"));
  for(const text of ['row = self.active_ilean_target','return super().process(name, command, stage_limit)','require(name.endswith("-compile") and command == expected','command[-1:-1] = ["-i", str(path)]','and not path.exists() and not path.is_symlink()','record = g.file_record(path, policy["maximum_bytes"])','require(record["bytes"] > 0','path.chmod(0o444)','"command": list(command)','"Foundation_ilean_created": False','self.export("required", "n4-ilean-original.json")']) check("exact auxiliary output guard: "+text,command.includes(text));
  check("command augmented before inherited process evidence",command.indexOf('command[-1:-1] = ["-i", str(path)]')<command.indexOf("result = super().process"));
  check("auxiliary exact closure and immutable fingerprint",aux.includes("exact_paths(directory) == expected")&&aux.includes('require(actual == saved["record"]'));
  check("auxiliary checked around every stage",count(run,"self.auxiliary_unchanged()")===3);
  check("only exact target compile activates auxiliary",run.includes('row if kind == "compile" and row["auxiliary_ilean"] is not None else None'));
  check("separate output never counted in context66",run.includes('"auxiliary_outputs_in_strict_context": False')&&run.includes('len(final) == 66'));
  check("final one N4 output mandatory",run.includes('require(set(auxiliary) == {self.scope["targets"][0]["module"]}'));
  check("partial auxiliary failure receipt preserved",command.includes('"partial_record_error": partial_error')&&command.includes('status = "FAILED_OR_PARTIAL_COMPILER_OUTPUT"'));
  check("auxiliary caller output does not create Foundation file",contract.ilean.Foundation_ilean_created===false&&contract.parent_authority.Foundation_ilean_record===null);
  const cli=evidence("official_lean_cli_v4_19_0");
  check("official v4.19 CLI option actual source",cli.record.computed_git_blob==="ba106b5349e17f088c70394170a03d230685b459"&&cli.body.includes("-i, --i=iname          create ilean file")&&cli.body.includes("ilean_fn = optarg;"));
  check("current binding controller identity",equal(binding.controller_record,pin(identity(controller))));
  check("current binding scope identity",equal(binding.scope_record,pin(identity(file("scope.json").body))));
  check("controller scope constant exact",controller.includes("SPEC = "+JSON.stringify(binding.scope_record)));
  for(const k of Object.keys(oldBinding).filter(k=>!["state","controller_record","scope_record"].includes(k)))check("literal binding field: "+k,equal(binding[k],oldBinding[k]));
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"])check("unbound current field: "+k,binding[k]===null);
  check("future scope authority unbound",scope.future_compact_authority===null&&scope.future_current_execution===null);
  check("no provider request implementation",!/\burlopen\b|\brequests\.(get|post)\b|api\.github\.com\/repos/.test(controller)&&binding.provider_requests_by_component===0);
  check("no workflow in component files",!input.files.some(f=>/workflow|\.ya?ml$/.test(f.path)));
  check("future carrier route remains unbound",contract.carrier_plan.future_current_carrier===null&&contract.carrier_plan.future_run===null&&contract.carrier_plan.required_unchanged_nested_path==="original/compact320.zip");
  check("no compact320 endpoint reacquisition",contract.carrier_plan.old_provider_endpoint_reacquisition===false&&contract.carrier_plan.requests_to_existing_compact320_by_this_component===0);
  const decision=JSON.parse(evidence("context_decision").body);
  check("owner budget exactly reconciled",decision.active_budget_per_new_module===1190&&decision.per_stage_cpu_wall_outer_ceiling===1200&&decision.cleanup_upper_seconds===3&&decision.audit_wall_upper_seconds===60);
  check("owner Foundation ilean absence exact",decision.support.ilean===null&&decision.support.source==="8a865176625283648a8a20dd2411ed77670eb0a2"&&decision.support.olean==="63f80c5d3211e3835241337b7622593246519fb3");
  check("owner reviews and activation pending",contract.pending.owner_control_reviews===true&&contract.pending.activation===true&&contract.owner_reservations.N4.control_review===null&&contract.owner_reservations.spatial.control_review===null);
  check("spatial source review remains native-pending",JSON.parse(evidence("spatial_source_peer").body).status==="PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING");
  check("spatial report reproduction not rerun",evidence("spatial_root_replay").executed===false&&JSON.parse(evidence("spatial_root_replay").body).status==="PASS_COMPLETE_REPORT_BYTES");
  const inv=input.inverse;
  check("whole inverse identity",equal(pin(identity(JSON.stringify(inv,null,2)+"\n")),pin(input.inverse_record)));
  check("thirteen inverse pairs and48 stages",inv.pairs.length===13&&inv.pairs.reduce((n,p)=>n+p.stages.length,0)===48&&inv.counts.stages===48);
  for(const p of inv.pairs){
    check("inverse whole before identity: "+p.path,equal(pin(identity(p.before)),pin(p.before_record)));
    check("inverse whole after identity: "+p.path,equal(pin(identity(p.after)),pin(p.after_record)));
    check("inverse selected after body: "+p.path,p.after===file(p.path).body);
    if(p.kind==="DERIVED_FROM_REVIEWED_COMPONENT")check("inverse authentic baseline: "+p.path,p.before===baseline.files.find(f=>f.path===p.path).body);
    let text=p.before;
    for(let i=0;i<p.stages.length;i++){const q=p.stages[i];const ok=Number.isInteger(q.position)&&q.position>=0&&text.slice(q.position,q.position+q.before.length)===q.before;check("forward positioned span "+p.path+" "+i,ok);if(!ok)throw Error("Invalid forward span");text=text.slice(0,q.position)+q.after+text.slice(q.position+q.before.length);}
    check("whole forward roundtrip: "+p.path,text===p.after);
    for(let i=p.stages.length-1;i>=0;i--){const q=p.stages[i];const ok=text.slice(q.position,q.position+q.after.length)===q.after;check("inverse positioned span "+p.path+" "+i,ok);if(!ok)throw Error("Invalid reverse span");text=text.slice(0,q.position)+q.before+text.slice(q.position+q.after.length);}
    check("whole reverse roundtrip: "+p.path,text===p.before);
    if(p.kind==="LITERAL_COPY")check("literal copy complete: "+p.path,p.before===p.after&&p.stages.length===0);
  }
  for(const c of inv.intermediate_checkpoints){const p=inv.pairs.find(x=>x.path===c.path);let text=p.before;for(const q of p.stages.slice(0,c.stages_from_baseline))text=text.slice(0,q.position)+q.after+text.slice(q.position+q.before.length);check("historical checkpoint exact: "+c.name+" "+c.path,text===c.body&&equal(pin(identity(text)),pin(c.record)));}
  check("initial published proposal pins retained",equal(inv.intermediate_checkpoints.filter(x=>x.git_created_and_read_back).map(x=>x.record.computed_git_blob),["f1ec75f482531a0b1f52c270bb220a0ad76e7374","1b2456d9577f59e33accbf8e95c410b00c1a8d4b","560080295520eff419193ea8ca8a8f1c29ffbba7"]));
  check("pure source-data boundary",input.python_executed===false&&input.python_AST_executed===false&&input.Lean_executed===false&&input.provider_requests===0&&input.ref_mutations===0&&input.inherited_checks_executed===false);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-n4-spatial-source-author-checks-v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY_OWNER_REVIEW_AND_RUNTIME_PENDING",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,records:checks,scope:{new_modules:2,full_endpoints:2,full_arguments:16,native_stages:6,parent_objects:25,parent_context_files:60,final_objects:27,final_context_files:66,auxiliary_ilean_files:1},inverse_counts:inv.counts,python_or_Lean_executed:false,native_calls:0,provider_requests:0,ref_mutations:0,inherited_author_or_peer_reexecuted:false};
}
