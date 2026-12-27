function checkRemainingTwoAfter391Source(input,U) {
  const checks=[];
  const norm=r=>({bytes:r.bytes===undefined?r.size:r.bytes,git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256});
  const canonical=v=>Array.isArray(v)?v.map(canonical):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v);
  const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const check=(name,ok)=>{checks.push({name,status:ok?"PASS":"FAIL"});};
  function authenticated(role,o){check(role+" whole UTF8 identity",same(norm(U.rawIdentity(U.utf8Encode(o.body,16777216))),norm(o.record)));return o.body;}
  function json(role,o){return JSON.parse(authenticated(role,o));}
  const rows=Object.fromEntries(input.runtime.map(r=>[r.path,r])),olds=Object.fromEntries(input.before.map(r=>[r.path,r]));
  check("exact ten runtime paths",input.runtime.length===10&&Object.keys(rows).length===10);
  for(const r of input.runtime)authenticated("runtime "+r.path,r);
  for(const r of input.before)authenticated("before "+r.path,r);
  const s=JSON.parse(rows["scope.json"].body), old=JSON.parse(olds["scope.json"].body);
  const c=rows["critical_ancestry3_remaining2.py"].body,h=rows["helpers/accepted391_parent.py"].body;
  const b=JSON.parse(rows["run-binding.inactive.json"].body);
  const inv=json("complete inverse",input.inverse);
  const api=json("complete public API",input.api),ic=json("direct input contract",input.input_contract);
  const oc=json("native output contract",input.output_contract),recipe=json("input recipe",input.recipe);
  const root=json("genuine Root391 authority",input.root_authority),peer=json("genuine independent391 authority",input.peer);
  const draft=json("historical pending authority",input.root_draft);
  const repair=json("prior private repair inverse",input.repair_inverse);
  authenticated("prior repair index",input.repair_index);authenticated("prior repair review",input.repair_review);
  authenticated("literal accepted source",input.accepted_source);authenticated("literal accepted audit",input.accepted_audit);
  authenticated("pure controller builder",input.controller_builder);
  authenticated("byte utility",input.utility);
  check("source action zeros",["native_actions","actual_reader_calls","decoder_calls","fixture_calls","provider_original_calls","old_source_gate_calls"].every(k=>input[k]===0));
  check("new scope schema",s.schema==="p196-critical-ancestry3-remaining2-after391-spec-v1");
  check("final past authority bound only",s.status==="INACTIVE_SOURCE_ONLY_GENUINE391_FIRST_PREFIX_AUTHORITY_BOUND"&&s.parent391.state==="ROOT_AND_PEER_BOUND_ACTUAL391_ACCEPTED_FIRST_ONLY");
  check("new exact target subset",same(s.targets.map(t=>t.module),old.targets.slice(1).map(t=>t.module)));
  check("new exact4 full15",same(s.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[5,5,0],[5]])&&s.counts.explicit_arguments===15&&s.counts.new_full_endpoints===4);
  check("zero-argument numeric endpoint retained",s.targets[0].full_statements[2].explicit_arguments===0&&s.targets[0].full_statements[2].argument_names.length===0);
  for(let i=0;i<2;i++){
    const t=s.targets[i],o=old.targets[i+1],source=rows[t.source.path],audit=rows[t.audit.path];
    check("target"+i+" exact source record",same(norm(t.source),norm(source.record))&&same(norm(t),norm(source.record)));
    check("target"+i+" audit literal",same(norm(t.audit),norm(audit.record))&&audit.body===olds[t.audit.path].body);
    for(const key of ["module","imports","context_source","context_object","context_audit","endpoints","source_axiom_endpoints","source_print_names","source_axiom_query_status","audit_axiom_endpoints","full_statements","supplemental_statements","audit_examples","audit_example_arities","primary_explicit_arguments","supplemental_explicit_arguments","audit_explicit_arguments"])
      check("target"+i+" unchanged "+key,same(t[key],o[key]));
    check("target"+i+" exact source imports",same([...source.body.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),t.imports));
    check("target"+i+" exact audit import",same([...audit.body.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[t.module]));
    check("target"+i+" no proof holes",!/\b(?:sorry|admit|native_decide)\b/.test(source.body));
    check("target"+i+" source query names",same([...source.body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.source_print_names));
    check("target"+i+" audit queries",same([...audit.body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.audit_axiom_endpoints));
    for(const f of t.full_statements){
      check(f.endpoint+" full public header",source.body.split(f.public_header+" := by").length===2);
      check(f.endpoint+" exact full caller",audit.body.split(f.full_block).length===2&&audit.body.split(f.full_call).length===2);
      check(f.endpoint+" argument identity",f.explicit_arguments===f.argument_names.length&&f.arguments.length===f.explicit_arguments);
    }
  }
  check("only second source repaired",s.targets[0].git_blob==="e1d7e71578482e4251fc76b3af336f5c704f2ded"&&s.targets[1].git_blob===old.targets[2].git_blob);
  check("accepted first source/audit literal",same(norm(s.accepted_first.source),norm(input.accepted_source.record))&&same(norm(s.accepted_first.audit),norm(input.accepted_audit.record)));
  check("accepted first full6+6 unchanged",same(s.accepted_first.full_statements,old.targets[0].full_statements));
  check("accepted first actual object",s.accepted_first.object.git_blob==="596afec2d235f46a41f5f87beb8604f7ee561567"&&s.accepted_first.object.bytes===1447048);
  check("no accepted first in fresh loop",!s.targets.some(t=>t.module===s.accepted_first.module));
  check("strict1st dependency",same(s.targets[0].imports,[s.accepted_first.module]));
  check("strict2nd dependency",same(s.targets[1].imports,[s.targets[0].module]));
  check("same four-module closure",same(s.dependency_closure.nodes,old.dependency_closure.nodes)&&same(s.dependency_closure.edges,old.dependency_closure.edges));
  check("no infrastructure",same(s.infrastructure,[]));
  check("retained historical source provenance",same(s.source_control.original_proof_provenance,old.source_control));
  check("runtime literal",same(s.runtime,old.runtime));
  check("limits literal",same(s.limits,old.limits));
  check("standard axioms literal",same(s.allowed_axioms,old.allowed_axioms));
  check("native caps1200 literal",same(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200}));
  check("cumulative3/201/152",same(s.prior_native_costs,{attempts:3,wall_seconds:201,cpu_seconds:152}));
  check("old378 unchanged",same(s.retry_history,old.retry_history));
  check("old385 unchanged",same(s.retry_history385,old.retry_history385));
  check("new391 additive exact charge",same(s.retry_history391.previous_charge,old.prior_native_costs)&&same(s.retry_history391.current_charge,{attempts:1,wall_seconds:30,cpu_seconds:8})&&same(s.retry_history391.remaining_budget,{wall_seconds:999,cpu_seconds:1048}));
  check("no old native reruns",s.counts.accepted_dependency_compiles===0&&s.counts.accepted_dependency_replays===0&&s.counts.accepted_dependency_audits===0);
  check("strict context2/5->2/9->4/11",s.counts.retained_parent_objects===2&&s.counts.retained_parent_context_files===5&&s.counts.initial_context_objects===2&&s.counts.initial_context_files===9&&s.counts.final_context_objects===4&&s.counts.final_context_files===11);
  check("four new texts only",s.fixed_input_files.length===4&&same(s.fixed_input_files,s.targets.flatMap(t=>[t.source,t.audit])));
  check("exact initial path set",same([...s.dependency_closure.initial_context_paths].sort(),[...Object.keys(s.parent391.accepted_context),...s.targets.flatMap(t=>[t.context_source,t.context_audit])].sort()));
  check("root authority exact record",same(norm(s.parent391.root_admission_record),norm(input.root_authority.record)));
  check("peer authority exact record",same(norm(s.parent391.independent_review_record),norm(input.peer.record)));
  check("original391 failure remains",root.execution.terminal_conclusion==="failure"&&root.full_batch_admission===false&&peer.whole_component_admission===false);
  check("Root accepted only first full6+6",same(root.accepted_prefix,{module:s.accepted_first.module,full_endpoints:2,arguments:12,completed_stages:["01-compile","02-replay","03-audit"]}));
  for(const[name,authority]of [["root",root],["peer",peer]])for(const a of s.parent391[name+"_authority_assertions"]){
    let v=authority;for(const k of a.path)v=v[k];check(name+" fixed authority "+a.path.join("."),same(v,a.equals));
  }
  check("draft retained as pending history",draft.state==="DRAFT_PEER_PENDING_DO_NOT_ACTIVATE"&&draft.independent_review_record===null);
  check("parent terminal spelling literal",same(s.parent391.execution,root.execution)&&peer.execution.terminal_outcome==="FAILURE");
  check("exact first projection",same(s.parent391.accepted_context,root.accepted_context)&&Object.keys(root.accepted_context).length===5);
  check("copy-only physical391 identity",same(s.parent391.archive,root.artifact)&&s.parent391.archive.id===17990323326&&s.parent391.archive.bytes===2446947588);

  check("31 original native texts held",Object.keys(input.native_originals).length===31);
  check("two separate originals held",Object.keys(input.separate_originals).length===2);
  for(const[member,o]of Object.entries(input.native_originals)){
    authenticated("original391 native "+member,o);
    check("native record selected "+member,same(norm(o.record),norm(s.parent391.native_original_records[member]))&&same(norm(o.record),norm(root.native_original_records[member])));
  }
  for(const[member,o]of Object.entries(input.separate_originals)){
    authenticated("original391 separate "+member,o);
    check("separate record selected "+member,same(norm(o.record),norm(s.parent391.separate_original_records[member]))&&same(norm(o.record),norm(root.separate_original_records[member])));
  }
  const stage03=U.parseLosslessJSON(input.native_originals["stage-results/03-audit.json"].body).value;
  const stage04=U.parseLosslessJSON(input.native_originals["stage-results/04-compile.json"].body).value;
  const attempt=U.parseLosslessJSON(input.native_originals["attempt-result.json"].body).value;
  check("original stage03 raw body literal in authority",root.original_stage03_original.body===input.native_originals["stage-results/03-audit.json"].body);
  check("full original9 epoch retained",Object.keys(stage03.context_after).length===9&&stage03.status==="PASS");
  check("failed04 nulls retained",stage04.status==="FAILED"&&stage04.context_after===null&&stage04.process===null);
  for(const[path,rec]of Object.entries(s.parent391.accepted_context))check("accepted projection identity "+path,same(norm(stage03.context_after[path]),norm(rec)));
  check("exclude exactly four uncompiled texts",same(Object.keys(stage03.context_after).filter(k=>!s.parent391.accepted_context[k]).sort(),s.parent391.excluded_uncompiled_context_paths));
  const token=x=>typeof x==="object"&&x!==null?x.source:String(x);
  check("original wall decimal unchanged",token(attempt.native_costs.current_wall_seconds)===s.retry_history391.measured_cost_lexemes.wall_seconds);
  check("original CPU decimal unchanged",token(attempt.native_costs.current_measured_child_cpu_seconds)===s.retry_history391.measured_cost_lexemes.measured_child_cpu_seconds);
  function exactCeiling(x){const [i,f=""]=x.split(".");return Number(BigInt(i)+(/[1-9]/.test(f)?1n:0n));}
  check("exact prior integer ceilings",exactCeiling(token(attempt.native_costs.current_wall_seconds))===30&&exactCeiling(token(attempt.native_costs.current_measured_child_cpu_seconds))===8);
  check("exact prior addition",171+30===s.prior_native_costs.wall_seconds&&144+8===s.prior_native_costs.cpu_seconds);
  check("original attempt exactly first accepted",same(Object.keys(attempt.accepted_fresh_modules),[s.accepted_first.module]));
  check("accepted first original statement literal",same(attempt.accepted_fresh_modules[s.accepted_first.module].full_statements,s.accepted_first.full_statements));
  check("compiler-after absent not invented",!Object.hasOwn(input.native_originals,"compiler-after-native.json"));
  check("Root failure and prior counts selected",same(s.prior_native_costs,root.charged_prior_native_costs)&&same(s.prior_native_costs,peer.cumulative_conservative_debit));
  check("full ten-pair inverse",inv.pairs.length===10&&inv.counts.pairs===10);
  for(const pair of inv.pairs){
    authenticated("inverse before "+pair.path,pair.before);authenticated("inverse after "+pair.path,pair.after);
    check("inverse runtime selection "+pair.path,pair.after.body===rows[pair.path].body&&pair.before.body===olds[pair.path].body);
    let text=pair.before.body;
    for(const st of pair.stages)for(const pos of [...st.positions].sort((a,b)=>b-a)){
      check("forward positioned source "+pair.path,text.slice(pos,pos+st.old_text.length)===st.old_text);
      text=text.slice(0,pos)+st.new_text+text.slice(pos+st.old_text.length);
    }
    check("whole forward source "+pair.path,text===pair.after.body);
    for(const st of [...pair.stages].reverse())for(const pos of [...st.positions].sort((a,b)=>b-a)){
      check("inverse positioned source "+pair.path,text.slice(pos,pos+st.new_text.length)===st.new_text);
      text=text.slice(0,pos)+st.old_text+text.slice(pos+st.new_text.length);
    }
    check("whole inverse source "+pair.path,text===pair.before.body);
  }
  let constructed=inv.controller_positioned_derivation.before.body;
  for(const st of inv.controller_positioned_derivation.edits){
    check("controller derivation before "+st.label,same(norm(U.rawIdentity(U.utf8Encode(constructed,4194304))),norm(st.before_record)));
    for(const p of [...st.positions].sort((a,b)=>b-a)){
      check("controller position "+st.label,constructed.slice(p,p+st.old_text.length)===st.old_text);
      constructed=constructed.slice(0,p)+st.new_text+constructed.slice(p+st.old_text.length);
    }
    check("controller derivation after "+st.label,same(norm(U.rawIdentity(U.utf8Encode(constructed,4194304))),norm(st.after_record)));
  }
  check("complete controller intermediate",constructed===inv.controller_positioned_derivation.after.body);
  check("first builder failure preserved",input.controller_builder_attempt1.invocation.status==="SOURCE_BUILDER_ERROR_NO_NATIVE"&&input.controller_builder_attempt1.invocation.error.includes("expected 1 found 2"));
  check("second source builder passed",input.controller_builder_invocation.attempt===2&&input.controller_builder_invocation.status==="PASS_SOURCE_TRANSFORMATION_ONLY");
  check("source helper literal inheritance",rows["helpers/standalone_gate.py"].body===olds["helpers/standalone_gate.py"].body&&rows["helpers/export_stage_bytes.py"].body===olds["helpers/export_stage_bytes.py"].body);
  const block=(text,start,end)=>text.slice(text.indexOf(start),text.indexOf(end,text.indexOf(start)+start.length));
  for(const[start,end]of [["    def remaining(self):","    def export("],["    def export(","    def measured_costs("],["    def measured_costs(","    def prepare("],["    def observed_compiler(","    def run("]]){
    check("inherited strict method "+start,block(c,start,end)===block(olds["critical_ancestry3_remaining2.py"].body,start,end));
  }
  const needles=[
    'class Actual196AncestryRemainingTwo(g.StandaloneGate):','def __init__(self, spec, spec_raw, binding, binding_raw):',
    'def run(self):','def close_receipt(self, failure):','check_binding(binding, spec)',
    'require(set(binding) == set(BINDING_KEYS)', 'ROOT_BOUND_AUTHENTICATED_CURRENT391_ACCEPTED_PREFIX_FOR_REMAINING_TWO',
    'RESTORE_TWO_CURRENT391_OBJECTS_BUILD_TWO_NEW','binding["current_native_prior_attempts"] == 3',
    'parent_receipt = p391.authenticate_parent391(self, g)','len(initial) == 9 and len(self.objects) == 2',
    'len(self.accepted) == 2 and len(self.objects) == 4 and len(final) == 11','len(self.stage_records) == 6',
    'len(self.raw_exporter.completed) == 49','self.observed_compiler("before-native")','self.observed_compiler("after-native")',
    'observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")','observations["compile"] == observations["audit"]',
    '"continuation391_native_history": self.scope["retry_history391"]','"current_retry_native_history": self.scope["retry_history385"]',
    '"prior_native_history": self.scope["retry_history"]','"original391_stage03_context": self.original_parent_context',
    'FAILED_NO_FULL_REMAINING2_ACCEPTANCE','"partial_object_presence_is_not_acceptance": True',
    '"completed_prefix_requires_separate_root_and_peer_admission": failure is not None',
    '"retained_prefix_native_runs": 0','self.protected_unchanged(full=True)'
  ];
  for(const needle of needles)check("native source guard "+needle,c.includes(needle));
  const guards=[
    'len(actual_paths) == 41','parse_float=Decimal','wall.to_integral_value(rounding=ROUND_CEILING)',
    'cpu.to_integral_value(rounding=ROUND_CEILING)','len(full_epoch) == 9','len(accepted) == 5',
    'failed["process"] is None and failed["context_after"] is None','"compiler-after-native.json" not in native',
    'project(validation["native_original_records"]) == project(p["native_original_records"])',
    'project(validation["separate_original_records"]) == project(p["separate_original_records"])',
    'validation["original_stage03_context"] == full_epoch','validation["parent_execution"] == p["execution"]',
    'validation["historical_archive_extractions"] == 0','runtime_zip == identity(p["exact_runtime_zip_record"])',
    'process["command"][-2:] == ["-v", first["module"]]','gate.original_parent_context = full_epoch',
    'gate.parent_snapshot, gate.parent_objects = gate.context_snapshot(), dict(gate.objects)',
    'project(gate.parent_snapshot) == project(accepted)','accepted_first["full_statements"] == first["full_statements"]'
  ];
  for(const guard of guards)check("parent source guard "+guard,h.includes(guard));

  const specLiteral=JSON.parse(/^SPEC = (.+)$/m.exec(c)[1]);
  check("controller pins exact scope",same(norm(specLiteral),norm(rows["scope.json"].record)));
  const helperLiteral=JSON.parse(/^p391 = .*, (\{.+\})\)$/m.exec(c)[1]);
  check("controller pins exact parent helper",same(norm(helperLiteral),norm(rows["helpers/accepted391_parent.py"].record)));
  const bindingKeys=JSON.parse(/^BINDING_KEYS = (.+)$/m.exec(c)[1]);
  check("binding exact24 fields",bindingKeys.length===24&&same([...bindingKeys].sort(),Object.keys(b).sort()));
  const nulls=["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","host_input_validation_record"];
  check("current fourteen slots NULL",same(Object.keys(b).filter(k=>b[k]===null).sort(),[...nulls].sort()));
  check("inactive state cannot execute",b.state==="INACTIVE_SOURCE_ONLY_GENUINE391_ACCEPTED_PREFIX_BOUND_NO_CURRENT_EXECUTION"&&!b.state.startsWith("ROOT_BOUND"));
  check("inactive controller/scope identity",same(norm(b.controller_record),norm(rows["critical_ancestry3_remaining2.py"].record))&&same(norm(b.scope_record),norm(rows["scope.json"].record)));
  check("inactive past Root/peer literal",same(norm(b.root_parent_admission_record),norm(input.root_authority.record))&&same(norm(b.independent_parent_review_record),norm(input.peer.record)));
  check("inactive accepted reruns zero",b.accepted_dependency_native_runs===0&&b.provider_requests_by_component===0&&b.current_native_prior_attempts===3);
  check("current scope slots NULL",s.future_current_execution===null&&s.future_carrier_authority===null&&s.future_direct_input_validation===null);
  check("full source API exact",same(api.targets.map(x=>x.full_statements),s.targets.map(x=>x.full_statements))&&same(api.counts,s.counts));
  check("API exact class/constructor",api.class==="Actual196AncestryRemainingTwo"&&api.constructor==="(scope, scope_raw, binding, binding_raw)");
  check("input41 contract exact",ic.direct_files===41&&s.direct_input_paths.length===41&&same(ic.paths,s.direct_input_paths));
  check("four repository texts kept outside41",ic.repository_target_texts_not_duplicated_into_direct_input===true&&ic.new_repository_source_audits.length===4);
  check("only two old objects",Object.keys(ic.accepted_context).filter(p=>p.endsWith(".olean")).length===2);
  check("no old archive extraction",ic.historical_archive_extractions===0&&ic.accepted_module_native_reruns===0);
  check("schema/literal receipt status agreement",h.includes(ic.input_validation_schema)&&h.includes(ic.input_validation_status));
  for(const field of ic.input_validation_fields)check("declared receipt reader "+field,h.includes('validation["'+field+'"]'));
  check("current execution/materialization NULL",ic.current_execution===null&&ic.current_materialization===null&&recipe.current_activation===null);
  const members=[];for(const stage of s.output_contract.native_stage_prefixes){
    members.push("stage-inputs/"+stage+".json","stage-results/"+stage+".json");
    for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+stage+"/"+leaf);
  }
  for(const phase of ["before-native","after-native"]){
    members.push("compiler-"+phase+".json");
    for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/compiler-"+phase+"/"+leaf);
  }
  members.push(...s.output_contract.extra_native_members);
  check("native exact49 success originals",members.length===49&&new Set(members).size===49&&same(members.sort(),oc.success_raw_member_names));
  check("native exporter49 bound",s.exporter_limits.raw_export_max_files===49&&oc.success_native_raw_members===49);
  check("separate two originals outside49",oc.separate_host_originals.count===2&&oc.separate_host_originals.not_part_of_native49===true&&oc.separate_host_originals.members.every(m=>!members.includes(m)));
  check("separate exact two file names",same(oc.separate_host_originals.members,["receipts/current-component-binding.json","receipts/host-current391-input-validation.json"]));
  check("fresh01-06 numbering",same(oc.stage_names,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"]));
  check("success/failure schemas in producer",[oc.success_status,oc.failure_status,oc.acceptance_schema,oc.attempt_schema].every(x=>c.includes(x))&&h.includes(oc.parent_validation_schema));
  check("current success uninvoked",oc.actual_native_reader_invocations===0&&recipe.full_success_invocations===0);
  const failed=checks.filter(x=>x.status==="FAIL");
  return {schema:"p196-remaining2-after391-author-source-checks-v1",status:failed.length?"FAIL":"PASS",checks,check_count:checks.length,failed_checks:failed,selected:{controller:rows["critical_ancestry3_remaining2.py"].record,scope:rows["scope.json"].record,helper:rows["helpers/accepted391_parent.py"].record,inactive:rows["run-binding.inactive.json"].record},counts:s.counts,direct_input_files:41,native_originals:49,separate_host_originals:2,current_native_invocations:0,actual_reader_invocations:0,decoder_invocations:0,synthetic_fixture_invocations:0,old_source_gate_invocations:0,qualification:"Pure new source/data/inverse checks. No Python parse, Lean elaboration, native process or actual acceptance verifier was invoked."};
}
