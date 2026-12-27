"use strict";
function verifyN4Retry332ComponentIndependent(input,U){
  const checks=[];
  const need=(ok,label)=>{if(!ok)throw Error(label);};
  const check=(label,ok)=>{need(ok,label);checks.push({label,status:"PASS"});};
  const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?
    "["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  const eq=(a,b)=>stable(a)===stable(b);
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob});
  const ident=body=>pin(U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes)));
  const exact=(body,r)=>eq(ident(body),pin(r));
  const read=(entry,label)=>{need(entry&&typeof entry.body==="string"&&exact(entry.body,entry.record),label);return entry.body;};
  const json=body=>JSON.parse(body), lossless=body=>U.parseLosslessJSON(body).value;
  const lex=x=>typeof x==="number"?String(x):x.source;
  const rat=text=>{
    const m=/^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(text);
    need(m,"decimal lexeme");let n=BigInt(m[2]+(m[3]||""));if(m[1])n=-n;
    const e=Number(m[4]||0)-(m[3]||"").length;
    return e>=0?[n*10n**BigInt(e),1n]:[n,10n**BigInt(-e)];
  };
  const add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]];
  const ceil=a=>{need(a[0]>=0n,"nonnegative cost");return Number((a[0]+a[1]-1n)/a[1]);};
  const exactSum=(a,b,c)=>{const q=add(rat(a),rat(b)),z=rat(c);return q[0]*z[1]===z[0]*q[1];};
  const block=(text,start)=>{
    const ls=text.split("\n"),at=ls.findIndex(l=>l.startsWith(start));need(at>=0,"missing source block "+start);
    const indent=ls[at].match(/^ */)[0].length;let end=at+1;
    for(;end<ls.length;end++)if(ls[end].trim()&&ls[end].match(/^ */)[0].length<=indent)break;
    return ls.slice(at,end).join("\n").trimEnd()+"\n";
  };
  const includes=(s,parts)=>parts.every(p=>s.includes(p));
  const once=(s,t)=>t.length>0&&s.split(t).length===2;
  const diff=(a,b)=>[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>!eq(a[k],b[k])).sort();
  check("Focused source-only input and disclosed inherited baseline authorship",
    input.schema==="p196-n4-spatial-retry332-independent-input-v1"
    && input.authorship.inherited_generic_baseline_authored_by_reviewer===true
    && input.authorship.current_retry332_component_authored_by_reviewer===false
    && input.authorship.selected_scalar_proofs_reproved===false
    && input.future_execution===null && Object.values(input.actions).every(v=>v===0));
  for(const name of ["author_input","author_index","author_verifier","author_checks","author_review",
                    "author_checker_history","actual332_stage"])
    check("Exact complete peer input record "+name,exact(input[name].body,input[name].record));
  const a=json(input.author_input.body),idx=json(input.author_index.body),authorChecks=json(input.author_checks.body);
  check("Current immutable author packet identities",
    pin(input.author_index.record).git_blob==="90501d9351afc1b55e3664a59e4c199a46e935d8"
    && pin(input.author_input.record).git_blob==="a4a02ed8cc293474c0ccabc1dd49855c0f420f25"
    && pin(input.author_verifier.record).git_blob==="b431bd87f7aff31d4d3d2647322e10ee0cd26916"
    && pin(input.author_checks.record).git_blob==="46ffcfc0250d4e261fd4abf865cbe5235de16398");
  check("Author108 exactly once, without invoking old component suites",
    input.author_reproduction.status==="EXACT_ONCE"&&input.author_reproduction.checks===108
    && authorChecks.passed===108&&authorChecks.failed===0
    && eq(pin(input.author_reproduction.verifier_record),pin(input.author_verifier.record))
    && eq(pin(input.author_reproduction.input_record),pin(input.author_input.record))
    && eq(pin(input.author_reproduction.result_record),pin(input.author_checks.record))
    && input.author_reproduction.inherited_suites_executed===0);
  check("No author native/proof/baseline execution claims",
    a.inherited215_83_executed===false&&a.inherited375_500_84_103_executed===false
    && a.Python_executed===false&&a.Python_AST_executed===false&&a.Lean_executed===false
    && a.full50_acceptance_verifier_executed===false&&a.provider_requests===0&&a.ref_mutations===0);
  check("Complete utility remains byte pinned",exact(a.utility.body,a.utility.record));
  const f=Object.fromEntries(a.files.map(x=>[x.path,x]));
  check("All13 unique current files present",a.files.length===13&&Object.keys(f).length===13);
  for(const row of a.files)check("Whole current file "+row.path,exact(row.body,row.record));
  const inv=a.inverse, invRaw=JSON.stringify(inv,null,2)+"\n";
  check("Complete inverse identity and counts",
    exact(invRaw,a.inverse_record)&&pin(a.inverse_record).git_blob==="c09f0de6e3f044258bea3d81b320b34870439b8c"
    && eq(inv.counts,{pairs:13,changed:7,literal:6,stages:29,positions:29}));
  let stageCount=0,literal=0;
  for(const p of inv.pairs){
    read(p.before,"inverse before "+p.path);read(p.after,"inverse after "+p.path);
    need(f[p.path]&&p.after.body===f[p.path].body&&eq(pin(p.after.record),pin(f[p.path].record)),"selected inverse endpoint "+p.path);
    let body=p.before.body;const beforeBodies=[];
    for(const st of p.stages){
      need(exact(body,st.before_record),"stage before "+p.path);
      need(Number.isInteger(st.offset_utf16)&&st.offset_utf16>=0
        && body.slice(st.offset_utf16,st.offset_utf16+st.before.length)===st.before,"positioned literal "+p.path);
      need(U.utf8Encode(body.slice(0,st.offset_utf16),U.LIMITS.logical_record_bytes).length===st.offset_utf8,"UTF8/UTF16 position "+p.path);
      beforeBodies.push(body);
      body=body.slice(0,st.offset_utf16)+st.after+body.slice(st.offset_utf16+st.before.length);
      need(exact(body,st.after_record),"stage after "+p.path);stageCount++;
    }
    need(body===p.after.body,"whole forward "+p.path);
    for(let n=p.stages.length-1;n>=0;n--){
      const st=p.stages[n];need(body.slice(st.offset_utf16,st.offset_utf16+st.after.length)===st.after,"inverse literal "+p.path);
      body=body.slice(0,st.offset_utf16)+st.before+body.slice(st.offset_utf16+st.after.length);
      need(body===beforeBodies[n],"inverse boundary "+p.path);
    }
    need(body===p.before.body,"whole inverse "+p.path);
    if(!p.stages.length){literal++;need(p.before.body===p.after.body,"literal copy "+p.path);}
    check("Complete forward/reverse inverse "+p.path,true);
  }
  check("Exactly29 single-position stages and six literal files",stageCount===29&&literal===6&&inv.pairs.length===13);
  const pair=path=>inv.pairs.find(p=>p.path===path);
  const code=f["fresh2.py"].body,old=pair("fresh2.py").before.body,
    s=json(f["scope.json"].body),os=json(pair("scope.json").before.body),
    b=json(f["run-binding.inactive.json"].body),ob=json(pair("run-binding.inactive.json").before.body),
    api=json(f["API.json"].body),contract=json(f["Contract.json"].body);
  check("Selected controller/scope/binding pins and propagation",
    pin(f["fresh2.py"].record).git_blob==="38bc475ffa827408d586ed8cfb63fe2c01804205"
    && pin(f["scope.json"].record).git_blob==="259cd60bcf60c736259c926106f3693d5326ac8b"
    && pin(f["run-binding.inactive.json"].record).git_blob==="25d26358076ba1ce88f44f0afe252b91dfbc568f"
    && eq(pin(b.controller_record),pin(f["fresh2.py"].record))
    && eq(pin(b.scope_record),pin(f["scope.json"].record))
    && eq(pin(JSON.parse(code.match(/^SPEC = (\{[^\n]+\})$/m)[1])),pin(f["scope.json"].record)));
  check("Exact immediate baseline remains the prior retry",
    pin(pair("fresh2.py").before.record).git_blob==="a28b31b54072046def6b68ccf7a9bbf61a966e19"
    && pin(pair("scope.json").before.record).git_blob==="03d79e54bf631bbcd67315577418bbf428cd5405"
    && pin(pair("run-binding.inactive.json").before.record).git_blob==="9c86f199e1d415435e3f273d253c6cf7cd05b2d2");
  check("Scope changes only the selected source/provenance/current cumulative-debit fields",
    eq(diff(os,s),["fixed_input_files","qualification","retry_budget","retry_history","status","targets"]));
  check("Inactive binding changes only controller and scope byte pins",
    eq(diff(ob,b),["controller_record","scope_record"]));
  check("Spatial target descriptor remains entirely literal",eq(s.targets[1],os.targets[1]));
  for(const key of ["counts","infrastructure","runtime","limits","allowed_axioms","exporter_limits","admitted_parent",
                    "parent_contract","parent_context","dependency_closure","compact_producer","paths","preparation_limits","helpers"])
    check("Preserved baseline metadata "+key,eq(s[key],os[key]));
  check("Full public statement/audit/native caps of N4 are literal",
    ["full_statements","audit","imports","endpoints","source_axiom_endpoints","stage_limits","module_limits","auxiliary_ilean"]
      .every(k=>eq(s.targets[0][k],os.targets[0][k])));
  const n4=s.targets[0],spatial=s.targets[1];
  check("Exact new N4 source is Root scalar repair only",
    pin(n4.source).git_blob==="5dd4d8a14d85fcec21b4215b821cff01521bc6c1"
    && pin(pair(n4.source.path).before.record).git_blob==="3d02955862ed2cd7ce231e2959026833ff5b79ff"
    && pair(n4.source.path).stages.length===3
    && exact(f[n4.source.path].body,n4.source));
  check("Both full7/full9 source headers and supplied audits remain literal",
    s.targets.every(r=>r.full_statements.length===1
      && once(f[r.source.path].body,r.full_statements[0].public_header+" := by")
      && once(f[r.audit.path].body,r.full_statements[0].full_header+r.full_statements[0].header_delimiter)
      && once(f[r.audit.path].body,r.full_statements[0].full_call))
    && n4.full_statements[0].explicit_arguments===7&&spatial.full_statements[0].explicit_arguments===9
    && pin(n4.audit).git_blob==="aec016117c26f5c24601173be1af376c776f2804"
    && pin(spatial.source).git_blob==="07931447f45f57d19d32a7da3333c0e3693cab30"
    && pin(spatial.audit).git_blob==="a950288f604f1985e57e0dfbf9a7ebf030f76125");
  check("No new Foundation dependency or mathematical scope",
    s.targets.every(r=>eq(r.imports,["P196.Foundations.LychrelDigitSums"]))
    && s.counts.fresh_modules===2&&s.counts.new_full_endpoints===2&&s.counts.explicit_arguments===16
    && s.counts.native_stages===6&&s.counts.initial_context_files===64
    && s.counts.final_context_objects===27&&s.counts.final_context_files===66);
  const E=name=>{const e=a.evidence.find(x=>x.name===name);need(e,"missing evidence "+name);return e;};
  for(const e of a.evidence)check("Exact original/repair evidence "+e.name,exact(e.body,e.record));
  const h=s.retry_history,budget=s.retry_budget,rawIndex=json(E("raw_index").body),
    at=lossless(E("attempt").body),proc=lossless(E("process").body),ilean=lossless(E("partial_ilean").body),
    stage=lossless(input.actual332_stage.body),a326=lossless(E("original326/attempt-result.json").body),
    p326=lossless(E("original326/stages/01-compile/process-result.json").body),
    m=at.module_budget_observations[n4.module],m326=a326.module_budget_observations[n4.module];
  check("Original326 complete history and original debit are retained verbatim",
    eq(h.historical326,os.retry_history)&&eq(h.historical326_budget,os.retry_budget)
    && U.equalLosslessValues(at.prior_native_history,h.historical326)
    && U.equalLosslessValues(at.prior_native_budget_debits,h.historical326_budget));
  check("Actual332 source/base/run/job/attempt join raw index and attempt",
    h.original_execution.source_commit===rawIndex.source&&h.original_execution.base_commit===rawIndex.base
    && h.original_execution.run_id===rawIndex.run&&h.original_execution.job_id===rawIndex.job
    && ["source_commit","base_commit","run_id","job_id","attempt"].every(k=>at[k]===h.original_execution[k]));
  const mappings=[["attempt","attempt-result.json"],["process","stages/01-compile/process-result.json"],
    ["stdout","stages/01-compile/stdout.bin"],["partial_ilean","n4-ilean-original.json"]];
  check("Saved raw14 map binds all four current cost/failure originals",
    rawIndex.count===14&&rawIndex.files.length===14&&rawIndex.native_acceptance===false
    && mappings.every(([name,member])=>eq(pin(E(name).record),pin(rawIndex.files.find(x=>x.member===member).record))));
  check("Actual failed stage is the exact saved raw14 member",
    pin(input.actual332_stage.record).git_blob==="7b11308f18ade0b5ac46bd3654dd29affccc89a2"
    && eq(pin(input.actual332_stage.record),pin(rawIndex.files.find(x=>x.member==="stage-results/01-compile.json").record))
    && at.completed_stage_records.length===1
    && eq(pin(at.completed_stage_records[0].record),pin(input.actual332_stage.record)));
  check("Failed332 has no accepted/present object and no spatial start",
    at.status==="FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE"&&proc.status==="FAILED"&&proc.returncode===1
    && Object.keys(at.accepted_fresh_modules).length===0&&Object.keys(at.present_fresh_objects).length===0
    && eq(Object.keys(at.module_budget_observations),[n4.module])
    && at.last_started_stage==="01-compile");
  check("Actual failed process and context remain NULL in the stage",
    stage.status==="FAILED"&&stage.kind==="compile"&&stage.module===n4.module
    && stage.process===null&&stage.context_after===null&&stage.observed_axioms===null
    && stage.error!==null);
  check("Failed .ilean remains diagnostic and outside strict context",
    ilean.status==="FAILED_OR_PARTIAL_COMPILER_OUTPUT"&&ilean.part_of_strict_context===false
    && ilean.separate_mathematical_credit===0&&ilean.Foundation_ilean_created===false
    && ilean.failure!==null&&h.original_outcome.partial_ilean_is_acceptance===false);
  const literals=h.exact_observed_decimal_literals;
  const observed={
    compile_elapsed_seconds:lex(proc.elapsed_seconds),
    module_current_wall_including_stage_evidence_seconds:lex(m.wall_elapsed_including_stage_evidence_seconds),
    module_current_measured_child_cpu_seconds:lex(m.measured_child_cpu_seconds),
    module_charged_wall_including_original326_seconds:lex(m.charged_native_wall_seconds),
    module_charged_cpu_including_original326_seconds:lex(m.charged_native_cpu_seconds),
    current_attempt_aggregate_wall_seconds:lex(at.aggregate_native_wall_seconds),
    start_child_user_seconds:lex(m.start_child_user_seconds),
    start_child_system_seconds:lex(m.start_child_system_seconds),
    start_aggregate_wall_seconds:lex(m.start_aggregate_wall_seconds)
  };
  check("Every original332 cost decimal lexeme is preserved exactly",eq(literals,observed));
  check("Original326 compile/module/aggregate lexemes remain exact",
    h.historical326.exact_observed_decimal_literals.compile_elapsed_seconds===lex(p326.elapsed_seconds)
    && h.historical326.exact_observed_decimal_literals.module_measured_child_cpu_seconds===lex(m326.measured_child_cpu_seconds)
    && h.historical326.exact_observed_decimal_literals.module_wall_including_stage_evidence_seconds===lex(m326.wall_elapsed_including_stage_evidence_seconds)
    && h.historical326.exact_observed_decimal_literals.attempt_aggregate_wall_seconds===lex(a326.aggregate_native_wall_seconds));
  check("Actual332 N4 charged values already include original326 exactly once",
    eq(m.prior_native_debit,{module:n4.module,wall_seconds:2,cpu_seconds:1})
    && exactSum(observed.module_current_wall_including_stage_evidence_seconds,"2",observed.module_charged_wall_including_original326_seconds)
    && exactSum(observed.module_current_measured_child_cpu_seconds,"1",observed.module_charged_cpu_including_original326_seconds));
  check("Cumulative N4 module debits are exact ceilings6 wall and3 CPU",
    ceil(rat(observed.module_charged_wall_including_original326_seconds))===6
    && ceil(rat(observed.module_charged_cpu_including_original326_seconds))===3
    && eq(budget.per_module_debits,[{module:n4.module,wall_seconds:6,cpu_seconds:3},
      {module:spatial.module,wall_seconds:0,cpu_seconds:0}])
    && eq(n4.prior_native_debit,budget.per_module_debits[0])
    && eq(spatial.prior_native_debit,budget.per_module_debits[1]));
  check("Cumulative aggregate wall25 includes prior10 plus current14.328417961",
    observed.current_attempt_aggregate_wall_seconds==="14.328417961"
    && ceil(add(rat(observed.current_attempt_aggregate_wall_seconds),rat("10")))===25
    && budget.aggregate_debit.wall_seconds===25);
  check("Aggregate CPU25 is explicitly conservative, never reported as measurement",
    budget.aggregate_debit.cpu_seconds===25&&budget.aggregate_cpu_exact_measurement===null
    && budget.aggregate_cpu_debit_is_nonmeasurement===true
    && budget.prior_integer_debit_not_an_execution_measurement===true
    && budget.aggregate_cpu_bound_basis.includes("no complete aggregate CPU measurement"));
  check("Spatial zero applies only to unstarted326/332; older unknown exit-9 is preserved",
    budget.original326_spatial_not_started===true&&budget.original332_spatial_not_started===true
    && budget.spatial_zero_debit_covers_only_unstarted326_and332===true
    && budget.earlier_spatial_minus_nine_charge_reset===false
    && h.historical326.prior_spatial_failure.exit_code===-9
    && h.historical326.prior_spatial_failure.cause==="UNKNOWN"
    && h.historical326.prior_spatial_failure.local_owner_charge_reset===false
    && h.historical326.prior_spatial_failure.elapsed_seconds_literal==="28.735116752002796");
  const guard=block(code,"def load_spec("),remaining=block(code.slice(code.indexOf("class FreshTwo(")),"    def remaining(");
  check("Runtime guard fixes aggregate and module debit literals",
    includes(guard,['{"wall_seconds": 25, "cpu_seconds": 25}','"wall_seconds": 6, "cpu_seconds": 3',
      '["aggregate_cpu_exact_measurement"] is None','["aggregate_cpu_debit_is_nonmeasurement"] is True',
      '["historical326_budget"]["aggregate_debit"] == {"wall_seconds": 10, "cpu_seconds": 1}']));
  const oldRemaining=block(old.slice(old.indexOf("class FreshTwo(")),"    def remaining(");
  check("Budget enforcement body differs only in historical error-label wording",
    remaining===oldRemaining.replaceAll("Original326 plus current aggregate","Original326/332 plus current aggregate"));
  check("Prior aggregate debit is subtracted from unchanged overall counters",
    includes(remaining,['wall, cpu = super().remaining()','wall -= prior["wall_seconds"]',
      'cpu -= prior["cpu_seconds"]','require(wall > 0','require(cpu >= 1']));
  check("Module and stage limits intersect remaining aggregate without resetting its counters",
    includes(remaining,['module["native_wall_seconds"] - prior_module["wall_seconds"]',
      '- (time.monotonic() - self.module_started)',
      'module["native_cpu_seconds"] - prior_module["cpu_seconds"] - used_cpu',
      'wall, cpu = min(wall, module_wall), min(cpu, module_cpu)',
      'wall = min(wall, active["wall_seconds"])','cpu = min(cpu, active["cpu_seconds"])']));
  const own=code.slice(code.indexOf("class FreshTwo(")),oldOwn=old.slice(old.indexOf("class FreshTwo("));
  for(const name of ["__init__","auxiliary_unchanged","process","export","validate_parent_receipt","prepare","observed_compiler","close_receipt"])
    check("Unchanged native method "+name,block(own,"    def "+name+"(")===block(oldOwn,"    def "+name+"("));
  check("Entire compact input authenticator remains literal",block(code,"class CompactInput:")===block(old,"class CompactInput:"));
  check("Binding/native entry guards remain literal",block(code,"def check_binding(")===block(old,"def check_binding(")
    && block(code,"def main(")===block(old,"def main("));
  const run=block(own,"    def run("),oldRun=block(oldOwn,"    def run(");
  const oldField='"prior_original326_attempt": self.scope["retry_history"]["original_attempt_record"],';
  const newField='"prior_original326_attempt": self.scope["retry_history"]["historical326"]["original_attempt_record"],\n                "prior_original332_attempt": self.scope["retry_history"]["original_attempt_record"],';
  check("Run method only appends exact332 provenance while retaining326",
    once(oldRun,oldField)&&run===oldRun.replace(oldField,newField));
  check("Module starts once, prior debit applies across all three stages",
    run.indexOf("self.module_started = time.monotonic()")<run.indexOf('for kind in ("compile", "replay", "audit"):')
    && once(run,"self.module_started = time.monotonic()")
    && includes(run,['"budget_reset_between_native_stages": False',
      '"charged_native_wall_seconds": self.active_module_debit["wall_seconds"] + wall_elapsed',
      '"charged_native_cpu_seconds": self.active_module_debit["cpu_seconds"] + cpu_elapsed']));
  check("Module and final acceptance retain finite remaining() gates",
    includes(run,['self.remaining()\n                self.accepted[row["module"]] =',
      'self.remaining()\n        self.status = "TWO_NEW_MODULES_TWO_FULL_ENDPOINTS16_ACCEPTED"']));
  check("Original caps stay1190/1800/1200/60/3 with8GiB one-thread strict flags",
    s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800
    && s.limits.per_audit_wall_seconds===60&&s.limits.cleanup_wall_seconds===3
    && s.limits.virtual_memory_bytes===8589934592&&s.limits.threads===1
    && s.targets.every(r=>eq(r.stage_limits,{wall_seconds:1200,cpu_seconds:1200})
      && eq(r.module_limits,{native_wall_seconds:1190,native_cpu_seconds:1190,cleanup_wall_seconds:3}))
    && f["helpers/standalone_gate.py"].body.includes('"-DwarningAsError=true"'));
  const aux=block(own,"    def process(");
  check("N4 -i remains fresh, separately fingerprinted and outside strict context",
    includes(aux,['command[-1:-1] = ["-i", str(path)]','not path.exists() and not path.is_symlink()',
      'record = g.file_record(path, policy["maximum_bytes"])','"part_of_strict_context": False',
      '"separate_mathematical_credit": 0','"n4-ilean-original.json"'])
    && spatial.auxiliary_ilean===null&&n4.auxiliary_ilean.part_of_strict_context===false);
  check("Success still requires six clean stages and exact27/66, no accepted-prefix rerun",
    includes(run,['len(self.stage_records) == 6 and all(r["status"] == "PASS"',
      'len(self.accepted) == 2 and len(self.objects) == 27 and len(final) == 66',
      '"retained_prefix_recompilations": 0','"retained_prefix_replays": 0',
      '"canonical_ledger_entries_added": 0','"provider_requests_by_component": 0']));
  check("Both failed historical objects stay outside installed parent25",
    s.parent_context===undefined?false:Object.keys(s.parent_context).length===60
    && !s.parent_context[n4.context_object]&&!s.parent_context[spatial.context_object]
    && s.counts.retained_parent_objects===25);
  check("New source owner reviews are honestly pending and not inherited from old repair",
    h.source_owner358_review===null&&h.source_independent295_review===null
    && h.current_source_review_status==="REQUESTED_PENDING_NO_SYNTHETIC_APPROVAL"
    && h.selected_source_native_acceptance===null
    && idx.source_decision.pending_source_owner_reviews===true);
  check("Future host/carrier/execution remain unbound",
    s.future_compact_authority===null&&s.future_current_execution===null
    && ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name",
      "root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"].every(k=>b[k]===null)
    && ["artifact_id","archive_record","source_commit","base_commit","run_id","job_id","attempt"].every(k=>b.compact_parent[k]===null));
  check("Author contract and API retain two full endpoints/16 arguments",
    idx.scope.arguments===16&&idx.scope.native_stages===6
    && eq(api.counts,s.counts)&&api.current_native_acceptance===null
    && contract.scope.full_arguments===16&&contract.scope.native_stages===6
    && api.targets.every((r,i)=>eq(r.full_statements,s.targets[i].full_statements)));
  const bodies={...Object.fromEntries(a.files.map(z=>[z.path,z])),
    "CompleteInverse.json":{body:invRaw,record:a.inverse_record},
    "CompleteInput.json":input.author_input,"VerifyRetry332.js":input.author_verifier,
    "AuthorChecks.json":input.author_checks,"CheckerOnlyHistory.json":input.author_checker_history,
    "AuthorReview.json":input.author_review};
  check("Every19 publication payload has exact complete bytes",
    idx.publication_files.length===19&&Object.keys(bodies).length===19
    && idx.publication_files.every(r=>{
      const rel=r.path.slice(idx.directory.length+1),entry=bodies[rel];
      return r.path.startsWith(idx.directory+"/")&&entry&&exact(entry.body,r.record);
    }));
  check("Publication paths unique and exclude activation",
    new Set(idx.publication_files.map(r=>r.path)).size===19
    && idx.publication_files_including_index===20
    && !idx.publication_files.some(r=>r.path.includes(".github/workflows/")));
  return {
    schema:"p196-n4-spatial-retry332-independent-checks-v1",
    status:"PASS_COMPONENT_SOURCE_DELTA_OWNER_SOURCE_REVIEW_PENDING",
    count:checks.length,checks,open_defects:[],
    selected:{controller:pin(f["fresh2.py"].record),scope:pin(f["scope.json"].record),binding:pin(f["run-binding.inactive.json"].record)},
    counts:s.counts,inverse_counts:inv.counts,
    debits:{module_n4:{wall_seconds:6,cpu_seconds:3},aggregate:{wall_seconds:25,cpu_seconds:25},aggregate_cpu_measured:false},
    author108_reproduction:"EXACT_ONCE_PREVIOUSLY_PERFORMED",author_reexecutions_by_this_verifier:0,
    old_suites_executed:0,selected_scalar_proof_reviews_executed:0,
    source_owner_reviews_pending:true,future_execution:null,
    actions:{provider:0,original_endpoint:0,python:0,lean:0,native:0,refs:0,source_changes:0},
    qualification:"Focused executable retry delta and historical cost-data correspondence. No mathematical scalar-proof re-review or native/host admission. Prior generic baseline authorship is disclosed."
  };
}
