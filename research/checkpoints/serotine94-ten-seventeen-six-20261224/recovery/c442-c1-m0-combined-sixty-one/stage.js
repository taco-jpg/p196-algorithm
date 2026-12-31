function validateOriginalCombinedSixtyOne228(input,U) {
  const {source,run_id,attempt,targets,plan,raw,pins,archive_id}=input;
  const checks=[];function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
  function json(name){check("actual output "+name,typeof raw[name]==="string");return JSON.parse(raw[name]);}
  function actualPin(name){const p=pins[name];check("actual pin "+name,!!p&&U.git(raw[name])===p.blob&&U.bytes(raw[name])===p.bytes&&U.sha256(raw[name])===p.sha256);return p;}
  const scheduler=json("dependency-scheduler.json"),index=json("FILE_INDEX.json"),post=json("import-postcheck.json");
  for(const value of [scheduler,index])check("original source/run/attempt",value.source_commit===source&&value.run_id===String(run_id)&&value.attempt===String(attempt));
  check("original import postcheck",post.status==="passed"&&post.selected_original_count===228&&post.accepted_dependency_rebuilds===0&&post.accepted_dependency_replays===0);
  check("scheduler integrity",scheduler.global_integrity_confirmed===true);
  check("exact target order",U.eq(scheduler.requested_targets,targets.map(t=>t.module)));
  const intake=json("selected-dependency-intake.json");
  check("complete literal original228 intake",U.eq(intake.module_members,plan.accepted_members)&&U.eq(intake.selected_modules,plan.accepted_order));
  const expectedPending=Object.fromEntries(targets.map(t=>[t.module,t.imports.filter(m=>targets.some(r=>r.module===m))]));
  check("exact pending import map",U.eq(scheduler.declared_pending_imports,expectedPending));
  check("no accepted provider proof processes",scheduler.accepted_dependency_rebuilds===0&&scheduler.accepted_dependency_replays===0);
  const original_checks=[];
  for(const r of plan.accepted_members)for(const kind of ["source","object"]){
    const expected=r[kind];
    const member=(kind==="source"?"target-work/sources/":kind==="object"?"target-work/objects/":"original-trace-evidence/")+r.module.replaceAll(".","/")+(kind==="source"?".lean":kind==="object"?".olean":".trace");
    const actual=index.files[member],pass=!!actual&&["bytes","sha256","blob"].every(k=>!Object.hasOwn(expected,k)||actual[k]===expected[k]);
    original_checks.push({module:r.module,kind,member,expected,actual,pass});check("original "+r.module+" "+kind,pass);
  }
  check("456 original source-object identities",original_checks.length===456);
  check("228 literal historical trace presence fields",plan.accepted_members.length===228&&plan.accepted_members.every(r=>typeof r.trace_field_present==="boolean"&&(r.trace_field_present?r.trace_field_value===null:!Object.hasOwn(r,"trace_field_value"))));
  check("174 historical null traces and54 absent fields",plan.accepted_members.filter(r=>r.trace_field_present).length===174&&plan.accepted_members.filter(r=>!r.trace_field_present).length===54);
  check("65 source-node null traces and163 absent fields",plan.accepted_members.filter(r=>r.source_node_trace_field_present).length===65&&plan.accepted_members.filter(r=>!r.source_node_trace_field_present).length===163&&plan.accepted_members.every(r=>r.source_node_trace_field_present?r.source_node_trace_field_value===null:!Object.hasOwn(r,"source_node_trace_field_value")));
  check("no synthetic original trace member",!Object.keys(index.files).some(p=>p.endsWith(".trace")));
  check("actual exact closure counts including U18 project providers",Object.keys(intake.imports).length===289&&Object.values(intake.imports).reduce((n,x)=>n+x.filter(d=>Object.hasOwn(intake.imports,d)).length,0)===495&&Object.values(intake.imports).reduce((n,x)=>n+x.filter(d=>!Object.hasOwn(intake.imports,d)).length,0)===95);
  check("actual original trace qualification intake",intake.source_object_members===456&&intake.retained_trace_members===0&&intake.historical_trace_null===174&&intake.historical_trace_absent===54);
  check("actual complete source closure",U.eq(intake.imports,input.expected_imports));
  const source_checks=[],outcomes=[],accepted=[];
  const states=Object.fromEntries(scheduler.target_states.map(r=>[r.module,r]));
  for(const t of targets){
    const sm="target-work/sources/"+t.module.replaceAll(".","/")+".lean",om="target-work/objects/"+t.module.replaceAll(".","/")+".olean",actualSource=index.files[sm];
    const pass=!!actualSource&&["blob","bytes","sha256"].every(k=>actualSource[k]===t.source[k]);
    source_checks.push({module:t.module,source:t.source,actual:actualSource,member:sm,pass});check(t.name+" actual source",pass);
    const state=states[t.module]||{module:t.module,status:"NO_RECORDED_TARGET_STATE"};
    check(t.name+" valid target state",["ACCEPTED","FAILED","SKIPPED_PENDING_DEPENDENCY","ATTEMPTING","UNRUN_GLOBAL_INTEGRITY","NO_RECORDED_TARGET_STATE"].includes(state.status));
    const outcome={module:t.module,source:t.source,status:state.status,state,stages:{},acceptance:null};
    for(const prefix of ["compile-","official-replay-","imported-type-audit-"]){
      const name=prefix+t.name+".json";
      if(typeof raw[name]==="string"){
        const stage={receipt:actualPin(name),record:json(name),log:typeof raw[prefix+t.name+".log"]==="string"?actualPin(prefix+t.name+".log"):null};
        outcome.stages[prefix]=stage;
        check(t.name+" "+prefix+" original resource limits",stage.record.wall_seconds_limit===1200&&stage.record.address_space_bytes===8589934592&&stage.record.stack_bytes===67108864);
        check(t.name+" "+prefix+" exact actual log",!!stage.log&&stage.log.bytes===stage.record.log_bytes&&stage.log.sha256===stage.record.log_sha256);
      }
    }
    if(state.status==="ACCEPTED"){
      const filename="acceptance-"+t.name+".json",a=json(filename),ap=actualPin(filename),object=index.files[om];
      check(t.name+" exact acceptance",a.status==="passed"&&a.module===t.module&&a.source_commit===source&&a.run_id===String(run_id)&&a.attempt===String(attempt));
      check(t.name+" source audit endpoints bound",U.eq(a.source,t.source)&&U.eq(a.imported_audit_source,t.audit)&&U.eq(a.endpoints,t.endpoints));
      check(t.name+" actual original intake binding",a.original_dependency_intake_sha256===U.sha256(raw["selected-dependency-intake.json"]));
      check(t.name+" same object",a.same_object_preserved===true&&!!object&&a.object.bytes===object.bytes&&a.object.sha256===object.sha256);
      check(t.name+" no original proof replay",a.accepted_dependency_rebuilds===0&&a.accepted_dependency_replays===0);
      check(t.name+" all pending imports already accepted",expectedPending[t.module].every(m=>accepted.some(r=>r.module===m)));
      check(t.name+" exact original stage receipt bindings",Object.entries(a.actual_stage_receipts).every(([name,p])=>typeof raw[name]==="string"&&U.bytes(raw[name])===p.bytes&&U.sha256(raw[name])===p.sha256));
      for(const prefix of ["compile-","official-replay-","imported-type-audit-"]){
        const s=outcome.stages[prefix];check(t.name+" "+prefix+" passed",!!s&&s.record.status==="passed"&&s.record.returncode===0&&!s.record.timeout);
        check(t.name+" "+prefix+" caps",s.record.wall_seconds_limit===1200&&s.record.address_space_bytes===8589934592&&s.record.stack_bytes===67108864);
        check(t.name+" "+prefix+" actual log",!!s.log&&s.log.bytes===s.record.log_bytes&&s.log.sha256===s.record.log_sha256);
      }
      check(t.name+" exact axiom subjects",U.eq(Object.keys(a.observed_axioms).sort(),[...t.endpoints].sort()));
      check(t.name+" standard logical axioms",Object.values(a.observed_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
      check(t.name+" exact checker",a.official_checker.source_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&a.official_checker.executable_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&a.official_checker.toolchain==="leanprover/lean4:v4.19.0");
      check(t.name+" original null trace",a.target_lake_trace===null);
      accepted.push({module:t.module,imports:t.imports,source:{archive_id,member:sm,...actualSource},object:{archive_id,member:om,...object},trace:null,acceptance:ap,endpoints:t.endpoints,full_explicit_inputs:t.full_explicit_inputs,imported_audit:t.audit,observed_axioms:a.observed_axioms,official_checker:a.official_checker,actual_stage_receipts:a.actual_stage_receipts,verification_scope:"TARGET_ONLY",canonical_active_integration:a.canonical_active_integration});
      outcome.acceptance={pin:ap,record:a};
    }else if(state.status==="SKIPPED_PENDING_DEPENDENCY"){
      const name="skip-"+t.name+".json",s=json(name);outcome.skip={pin:actualPin(name),record:s};check(t.name+" zero invocation skip",s.module===t.module&&s.proof_stage_invocations===0&&s.object_presence_used_for_eligibility===false);check(t.name+" skipped object absent",!Object.hasOwn(index.files,om));
      check(t.name+" exact incomplete pending supplier",s.missing_complete_acceptance.length>0&&s.missing_complete_acceptance.every(m=>expectedPending[t.module].includes(m)&&!accepted.some(r=>r.module===m)));
    }else if(state.status==="FAILED"){
      check(t.name+" failure has no complete acceptance",state.complete_acceptance_available_for_import===false);
      check(t.name+" failed target object quarantined",!Object.hasOwn(index.files,om));
      outcome.failure_stage_receipts=Object.values(outcome.stages).filter(s=>s.record.status!=="passed");
      const fName="failure-"+t.name+".json",failure=json(fName);outcome.failure={pin:actualPin(fName),record:failure};
      check(t.name+" exact original failed state",U.eq(failure,state)&&typeof failure.exception==="string"&&typeof failure.traceback==="string");
      check(t.name+" failed outputs quarantine complete",failure.quarantine_status==="COMPLETE");
      check(t.name+" failed stage artifacts bound",Object.entries(failure.stage_artifacts).every(([name,p])=>typeof raw[name]==="string"&&U.bytes(raw[name])===p.bytes&&U.sha256(raw[name])===p.sha256));
    }
    outcomes.push(outcome);
  }
  check("accepted scheduler order",U.eq(scheduler.accepted_modules,accepted.map(r=>r.module)));
  check("accepted endpoint sum",scheduler.accepted_endpoint_count===accepted.reduce((n,r)=>n+r.endpoints.length,0));
  check("accepted full-input sum",scheduler.accepted_full_explicit_inputs===accepted.reduce((n,r)=>n+r.full_explicit_inputs,0));
  check("exact sixty-one requested targets",targets.length===61&&outcomes.length===61);
  check("178 endpoints and1190 explicit inputs",targets.reduce((n,t)=>n+t.endpoints.length,0)===178&&targets.reduce((n,t)=>n+t.full_explicit_inputs,0)===1190);
  check("313 audit elaborations including225 examples and88 checks",targets.reduce((n,t)=>n+t.audit_queries,0)===313&&targets.reduce((n,t)=>n+t.audit_examples,0)===225&&targets.reduce((n,t)=>n+t.audit_check_directives,0)===88);
  if(typeof raw["acceptance.json"]==="string"){
    const aggregate=json("acceptance.json");
    check("aggregate exists only with all sixty-one accepted",accepted.length===61&&outcomes.every(o=>o.status==="ACCEPTED"));
    check("aggregate exact same module acceptances",U.eq(aggregate.modules,outcomes.map(o=>o.acceptance.record)));
    check("aggregate exact full scope",aggregate.status==="passed"&&aggregate.verification_scope==="TARGET_ONLY"&&aggregate.endpoint_count===178&&aggregate.theorem_endpoints===178&&aggregate.full_explicit_audit_arguments===1190&&aggregate.explicit_imported_type_audits===178&&aggregate.explicit_imported_type_examples===178);
    check("aggregate exactly183 new stages",aggregate.fresh_target_compilations===61&&aggregate.fresh_target_official_replays===61&&aggregate.fresh_target_imported_audit_processes===61&&aggregate.accepted_dependency_rebuilds===0&&aggregate.accepted_dependency_replays===0);
    check("canonical and global theorem boundaries",aggregate.canonical_verifier_invoked===false&&aggregate.canonical_active_integration==="BLOCKED_SEPARATE_GATE_REQUIRED"&&aggregate.p196==="UNRESOLVED");
  }else if(typeof raw["batch-incomplete.json"]==="string"){
    const batch=json("batch-incomplete.json");
    check("incomplete batch preserves individual complete acceptances",batch.status==="failed"&&batch.individual_complete_acceptances_preserved===true&&batch.partial_objects_eligible===false);
    check("incomplete batch exact original selection",U.eq(batch.requested_targets,targets.map(t=>t.module)));
    check("incomplete batch exact outcome lists",U.eq(batch.accepted_modules,scheduler.accepted_modules)&&U.eq(batch.failed_modules,scheduler.failed_modules)&&U.eq(batch.skipped_modules,scheduler.skipped_modules));
  }
  for(const outcome of outcomes.filter(o=>o.status==="ACCEPTED")){
    const target=targets.find(t=>t.module===outcome.module),auditLog=raw["imported-type-audit-"+target.name+".log"];
    const axiomEntries=[...auditLog.matchAll(/^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\r?$/gm)].map(m=>[m[1],m[2]===undefined?[]:m[2].split(",").map(s=>s.trim()).filter(Boolean)]);
    check(target.name+" exact axiom query count",axiomEntries.length===target.endpoints.length&&new Set(axiomEntries.map(x=>x[0])).size===axiomEntries.length);
    const axioms=Object.fromEntries(axiomEntries);
    check(target.name+" actual axiom output equals acceptance",U.eq(axioms,outcome.acceptance.record.observed_axioms));
    const auditSourceMember="target-work/audits/Audit_"+target.name+".lean",auditObjectMember="target-work/audits/Audit_"+target.name+".olean";
    const actualAuditSource=index.files[auditSourceMember],actualAuditObject=index.files[auditObjectMember];
    check(target.name+" actual full audit source exact",!!actualAuditSource&&["blob","bytes","sha256"].every(k=>actualAuditSource[k]===target.audit[k]));
    check(target.name+" actual audit process consumed this file",outcome.stages["imported-type-audit-"].record.command.some(arg=>arg.endsWith("/"+auditSourceMember)));
    check(target.name+" actual elaborated audit object exact",!!actualAuditObject&&actualAuditObject.bytes===outcome.acceptance.record.audit_object.bytes&&actualAuditObject.sha256===outcome.acceptance.record.audit_object.sha256);
  }
  check("no invented target states",scheduler.target_states.every(s=>targets.some(t=>t.module===s.module))&&new Set(scheduler.target_states.map(s=>s.module)).size===scheduler.target_states.length);
  check("attempt order is unique selected order",U.eq(scheduler.attempt_order,targets.filter(t=>scheduler.attempt_order.includes(t.module)).map(t=>t.module)));
  check("only eligible targets attempted",scheduler.attempt_order.every(m=>expectedPending[m].every(d=>accepted.some(a=>a.module===d))));
  check("actual failed module list",U.eq(scheduler.failed_modules,outcomes.filter(o=>o.status==="FAILED").map(o=>o.module)));
  check("actual skipped module list",U.eq(scheduler.skipped_modules,outcomes.filter(o=>o.status==="SKIPPED_PENDING_DEPENDENCY").map(o=>o.module)));
  for(const outcome of outcomes)for(const [prefix,stage] of Object.entries(outcome.stages)){
    check(outcome.module+" "+prefix+" single core",U.eq(stage.record.cpu_affinity,[0]));
    if(prefix!=="official-replay-")check(outcome.module+" "+prefix+" strict compiler flags",["-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"].every(x=>stage.record.command.includes(x)));
  }
  for(const t of targets)for(const kind of ["source","audit"]){
    const member="actual-controls/"+t.name+(kind==="audit"?"Audit":"")+".lean",p=t[kind],v=index.files[member];
    check(t.name+" actual control "+kind,!!v&&["blob","bytes","sha256"].every(k=>p[k]===v[k]));
  }
  return {checks,original_checks,source_checks,outcomes,accepted_members:accepted,scheduler,index_pin:actualPin("FILE_INDEX.json"),original_postcheck:post,accepted_endpoint_count:scheduler.accepted_endpoint_count,accepted_full_explicit_inputs:scheduler.accepted_full_explicit_inputs,p196:"UNRESOLVED"};
}

