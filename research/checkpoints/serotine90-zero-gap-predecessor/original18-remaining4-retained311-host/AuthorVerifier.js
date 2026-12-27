function verifyRemainingFourRetained311Source(input) {
  const checks = [];
  function check(name, condition) { checks.push({name, passed: Boolean(condition)}); if (!condition) throw new Error(name); }
  const utility = input.byte_utility;
  const U = new Function(utility.body + ";return P196RawDataBytes;")();
  const identity = text => U.rawIdentity(U.utf8Encode(text, U.LIMITS.logical_record_bytes));
  check("exact supplied byte utility", identity(utility.body).computed_git_blob ===
    "61094a018a439ca09337395e61977ffd1612c009");
  const canonical = value => {
    if (Array.isArray(value)) return "[" + value.map(canonical).join(",") + "]";
    if (value && typeof value === "object") return "{" + Object.keys(value).sort().map(k =>
      JSON.stringify(k) + ":" + canonical(value[k])).join(",") + "}";
    return JSON.stringify(value);
  };
  const equal = (a,b) => canonical(a) === canonical(b);
  const byteView = r => ({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob || r.computed_git_blob});
  const files = {};
  let stages = 0, positions = 0;
  for (const row of input.inverse.files) {
    check(row.name + ": complete before bytes", equal(identity(row.before), row.before_identity));
    check(row.name + ": complete after bytes", equal(identity(row.after), row.after_identity));
    let current = row.before;
    for (const stage of row.stages) {
      check(row.name + ": stage " + stages + " before", equal(identity(current), stage.before));
      for (const at of [...stage.positions].reverse()) {
        check(row.name + ": positioned forward " + positions, current.slice(at,at+stage.old.length) === stage.old);
        current = current.slice(0,at) + stage.new + current.slice(at+stage.old.length);
        positions++;
      }
      check(row.name + ": stage " + stages + " after", equal(identity(current), stage.after));
      stages++;
    }
    check(row.name + ": full forward reconstruction", current === row.after);
    for (const stage of [...row.stages].reverse()) {
      const offsets = stage.positions.map((p,i) => p+i*(stage.new.length-stage.old.length));
      for (const at of offsets.reverse()) {
        if (current.slice(at,at+stage.new.length) !== stage.new) throw Error("Inverse span " + row.name);
        current = current.slice(0,at) + stage.old + current.slice(at+stage.new.length);
      }
    }
    check(row.name + ": full inverse reconstruction", current === row.before);
    files[row.name] = row;
  }
  check("whole inverse exact9/93/104", input.inverse.files.length === 9 && stages === 93 && positions === 104);
  const spec = JSON.parse(files["host-spec.json"].after);
  const cont = JSON.parse(files["continuation-spec.json"].after);
  const scope = JSON.parse(files["selected/effective-scope.json"].after);
  const baseline = JSON.parse(files["selected/effective-scope.json"].before);
  const activation = JSON.parse(files["run-activation.json"].after);
  const host = files["remaining4_host.py"].after, control = files["continuation_control.py"].after;
  const workflow = files["workflow.inactive.yml"].after;
  check("bound actual311 descriptor shared exactly", equal(spec.parent,spec.original311) &&
    equal(cont.original311,spec.original311));
  check("source scope4/full5/69/12", equal(cont.continuation.fresh_counts,
    {modules:4,full_endpoints:5,explicit_arguments:69,compile_stages:4,
      same_object_replay_stages:4,full_audit_files:4,native_stages:12}));
  check("exact stage15--26", equal(cont.continuation.stage_numbers,{first:15,last:26}));
  check("21 retained objects and25 final", cont.continuation.context_objects.before === 21 &&
    cont.continuation.context_objects.after === 25 && spec.counts.retained_objects === 21 &&
    spec.counts.final_objects === 25);
  const selected = spec.source_decision.selected_source;
  const effective = JSON.parse(JSON.stringify(baseline));
  for(const r of [effective.targets[2],...effective.source_nodes.filter(n=>n.module===effective.targets[2].module)])
    for(const k of ["bytes","sha256","git_blob"]) r[k] = selected[k];
  check("only two source identity records overlay", equal(scope,effective));
  check("selected829 exact complete source", equal(byteView(identity(
    files["selected/ZeroGapTwoElevenThreeSevenSevenImpossible.lean"].after)),byteView(selected)) &&
    selected.git_blob === "829795348d9a806c05d88c48f8745f137b978ae3");
  check("all full types and audit descriptors preserved", equal(scope.targets.map(r=>r.full_statements),
    baseline.targets.map(r=>r.full_statements)) && equal(scope.targets.map(r=>r.audit),baseline.targets.map(r=>r.audit)));
  const rows = scope.targets.slice(2);
  check("full remaining caller inventory", rows.length === 4 &&
    rows.reduce((n,r)=>n+r.full_statements.length,0) === 5 &&
    rows.flatMap(r=>r.full_statements).reduce((n,x)=>n+x.explicit_arguments,0) === 69);
  check("exact remaining order and full interfaces", equal(cont.continuation.remaining_modules,
    rows.map(r=>({module:r.module,source:{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},
      audit:r.audit,full_statements:r.full_statements}))));

  check("historical302 specification remains exact", equal(cont.original302,input.original_host_spec.original302) &&
    equal(spec.original302,input.original_host_spec.original302));
  check("native resource limits remain literal", equal(scope.limits,baseline.limits) &&
    equal(spec.native_limits,baseline.limits) && equal(cont.limits,input.original_continuation_spec.limits));
  check("same R95 runtime and all15 admitted dependencies", equal(scope.runtime,baseline.runtime) &&
    equal(scope.accepted_dependencies,baseline.accepted_dependencies) &&
    scope.accepted_dependencies.length===15 && equal(scope.infrastructure,baseline.infrastructure));
  const mustPin=(name,text,pin)=>check(name,identity(text).computed_git_blob===pin);
  mustPin("unchanged native engine",input.helpers.standalone.body,"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  mustPin("unchanged historical prefix validator",input.helpers.prefix_continuation.body,"763c26271ed1c3f74076f64bde44edc037fd2bd5");
  mustPin("unchanged R95 extractor",input.helpers.runtime_helper.body,"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c");
  mustPin("unchanged complete native raw exporter",files["export_stage_bytes.py"].after,
    "690777b2d99c3ea6284581dbe5f4f1c423d58e91");
  check("controller and host spec pins",control.includes('SPEC_GIT = "'+
    files["continuation-spec.json"].after_identity.computed_git_blob+'"') &&
    host.includes('SPEC_GIT = "'+files["host-spec.json"].after_identity.computed_git_blob+'"'));
  check("host exact control and scope joins",spec.frozen.continuation.computed_git_blob===
    files["continuation_control.py"].after_identity.computed_git_blob &&
    spec.frozen.continuation_spec.computed_git_blob===files["continuation-spec.json"].after_identity.computed_git_blob &&
    spec.effective_scope.computed_git_blob===files["selected/effective-scope.json"].after_identity.computed_git_blob);
  const rawCounts = host.match(/require\(spec\["counts"\] == (\{[\s\S]*?\}),\n\s*"Wrong fixed remaining-four scope"/);
  check("actual host count predicate has exact fields",rawCounts!==null && equal(JSON.parse(rawCounts[1]),spec.counts));
  check("only original311 acquisition is eligible",spec.parent.artifact.id===17947136707 &&
    spec.parent.artifact.bytes===3980454274 &&
    spec.parent.artifact.sha256==="b81d4edda10d6c8afed732d75318a6bdfb7ac5aa0f724c75650a8c661cca2375" &&
    [17944593854,17942371062,17936872470,17933437945,17786433755].every(x=>spec.forbidden_new_artifact_ids.includes(x)));
  check("complete407 binding and historical306 carried",spec.parent.payload_files===406 &&
    spec.parent.regular_files===407 && spec.parent.binding.computed_git_blob===
    "d4031a356216d3a3c07db47a92c4460370aee239" &&
    spec.parent.retained_original306_member==="original/diagnostic-parent.zip" &&
    equal(spec.parent.historical306_artifact,input.original_host_spec.parent.artifact));
  check("historical295 never represented as new read",spec.parent.historical_295_payload_read_again===false &&
    host.includes('"historical295_payload_read_again": False') &&
    control.includes('"historical_nested295_record_is_not_a_new_payload_read": True'));
  check("outer member and static byte guards remain",host.includes('set(members) == set(binding["files"]) | {p["binding"]["member"]}') &&
    host.includes('self.stream_member(archive, info, expected, destination)') &&
    host.includes('fingerprint(path.lstat()) == whole_before'));
  check("no physical duplicate of retained306",host.includes(
    'destination = None\n                elif name == p["retained_runtime_member"]:'));
  check("prefix validator exact delegation",control.includes("prefix_module.validate_materialized_original(") &&
    control.includes('authority["token"] is prefix_module.LIVE'));
  check("four-only stage selection",control.includes('rows = self.scope["targets"][2:]') &&
    control.includes('number = 14') && control.includes('number == 26 and len(self.stage_records) == 12') &&
    control.includes('len(self.fresh_accepted) == 4 and len(self.accepted) == 6'));
  check("retained21 installed and guarded without stages12--14",control.includes(
    'len(self.objects) == 21 and len(self.accepted) == 2') &&
    control.includes('self.objects[m] == rec for m, rec in self.retained_objects.items()'));
  check("final CPU and wall deadline guard retained",control.includes(
    'self.remaining()\n            self.status = "FOUR_REMAINING_MODULES_FIVE_FULL_ENDPOINTS_ACCEPTED_WITH_RETAINED311_PREFIX"'));
  const parentBlock = control.slice(control.indexOf("def validate_retained311("),control.indexOf("def make_continuation_class("));
  for(const key of new Set([...parentBlock.matchAll(/p\["([^"]+)"\]/g)].map(m=>m[1])))
    check("actual311 direct field exists: "+key,Object.hasOwn(cont.original311,key));
  const authBlock = host.slice(host.indexOf("    def authenticate_parent_and_original("),host.indexOf("    def materialize_runtime("));
  for(const key of new Set([...authBlock.matchAll(/p\["([^"]+)"\]/g)].map(m=>m[1])))
    check("host original311 direct field exists: "+key,Object.hasOwn(spec.original311,key));
  for(const key of new Set([...authBlock.matchAll(/original\["([^"]+)"\]/g)].map(m=>m[1])))
    check("host historical302 field exists: "+key,Object.hasOwn(spec.original302,key));
  check("inactive exact2 activation",activation.state==="INACTIVE_SOURCE_ONLY" &&
    activation.base_commit===null && activation.root_host_review===null &&
    activation.fresh_carrier_clearance===null && spec.workflow.activation_paths===2 &&
    Object.values(spec.future).every(v=>v===null));
  check("workflow source and pin bindings",workflow.includes(spec.workflow.active_path) &&
    workflow.includes(spec.branch) && workflow.includes(files["remaining4_host.py"].after_identity.computed_git_blob) &&
    workflow.includes(files["host-spec.json"].after_identity.computed_git_blob) &&
    activation.workflow_git_blob===files["workflow.inactive.yml"].after_identity.computed_git_blob &&
    activation.controller_git_blob===files["remaining4_host.py"].after_identity.computed_git_blob);

  mustPin("complete saved31 byte recovery",input.actual311.recovery_body,
    "3cfee2ea679d5a1cbd70be1c058aa9271c041a07");
  mustPin("final Root partial admission",input.actual311.root_admission_body,
    "71548e7da701beb3bd17bc43ed9b44ceedb27fab");
  const recovered=JSON.parse(input.actual311.recovery_body), raw={};
  for(const f of recovered.files){
    const bytes=U.decodeCanonicalBase64(f.base64,U.LIMITS.logical_record_bytes);
    check("genuine311 raw bytes: "+f.member,equal(U.rawIdentity(bytes),f.record));
    const body=U.utf8Decode(bytes);
    raw[f.member]={body,record:f.record,value:f.member.endsWith(".json")?
      U.parseLosslessJSON(body).value:null};
    check("selected exact raw member: "+f.member,
      equal(byteView(f.record),byteView(spec.original311.raw_export_members["child/evidence/"+f.member])));
  }
  check("raw scope31, no current full acceptance",recovered.file_count===31 &&
    recovered.continuation_acceptance_exported===false && Object.keys(raw).length===31);
  const a=raw["attempt-result.json"].value, m=scope.targets[1].module;
  check("failed311 retains exactly its completed donor",a.status==="FAILED_NO_NEW_FULL_ACCEPTANCE" &&
    a.last_started_stage==="15-compile" && equal(a.fresh_accepted_modules,[m]) &&
    a.current_stage_records.length===4 && a.canonical_ledger_written===false);
  let previous=null;
  for(const [index,name]of ["12-compile","13-replay","14-audit"].entries()){
    const n=raw["stage-results/"+name+".json"].value;
    const process=raw["stages/"+name+"/process-result.json"].value;
    const inp=raw["stage-inputs/"+name+".json"].value;
    const first=raw["stages/"+name+"/started.json"].value;
    check(name+": exact native/procedure joins",n.status==="PASS" && n.module===m &&
      n.classification==="NEW_SOURCE" && n.error===null && equal(n.process,process));
    check(name+": zero-exit bounded success",process.returncode===0 && process.status==="PASS" &&
      process.timed_out===false && process.interrupted_signal===null &&
      process.stream_limit_exceeded===false && process.raw_streams_complete===true &&
      process.residual_group_after_leader_exit===false && process.cleanup_error===null &&
      process.failure===null && process.warning_seen===false);
    check(name+": exact stage spec pin",equal(byteView(raw["stage-results/"+name+".json"].record),
      byteView(spec.original311.successful_stages[index].record)));
    check(name+": source and context input joins",equal(inp.context_before,n.context_before) &&
      equal(inp.source,n.context_before[scope.targets[1].context_source]) &&
      equal(inp.direct_dependency_objects,n.direct_dependency_objects));
    check(name+": started record joins",Object.entries(first).every(([k,v])=>
      ["schema","status"].includes(k)||equal(process[k],v)));
    check(name+": retains canonical null/ledger false",n.canonical_replay_key===null &&
      n.ledger_written===false && n.trace_synthesized===false);
    if(previous)check(name+": exact lossless same-object epoch",equal(previous,n.context_before));
    if(index===0){
      const path=scope.targets[1].context_object;
      check("compile adds exactly d4 to20 objects",Object.keys(n.context_before).length===55 &&
        Object.keys(n.context_after).length===56 && !Object.hasOwn(n.context_before,path) &&
        Object.entries(n.context_before).every(([k,v])=>equal(v,n.context_after[k])) &&
        Object.keys(n.context_before).filter(x=>x.endsWith(".olean")).length===20);
    }else check(name+": unchanged context",equal(n.context_before,n.context_after));
    for(const stream of ["stdout","stderr"])
      check(name+": authentic "+stream,equal(byteView(process[stream]),
        byteView(raw["stages/"+name+"/"+stream+".bin"].record)));
    previous=n.context_after;
  }
  check("physical21 object authority",Object.keys(previous).filter(x=>x.endsWith(".olean")).length===21 &&
    equal(byteView(previous[scope.targets[1].context_object]),byteView(spec.original311.accepted_donor_object)));
  check("failed15 cannot count as acceptance",raw["stage-results/15-compile.json"].value.context_after===null &&
    raw["stage-results/15-compile.json"].value.process===null &&
    equal(raw["stage-results/15-compile.json"].value.context_before,previous) &&
    !Object.hasOwn(a.present_output_objects,scope.targets[2].module));
  check("scope has no fabricated product key",scope.ledger_written===false &&
    scope.trace_synthesized===false && spec.counts.ledger_entries_added===0);
  check("all future authority remains unbound",activation.base_commit===null &&
    spec.future.source_commit===null && spec.future.run_id===null && spec.future.job_id===null);
  return {schema:"p196-original18-retained311-remaining4-author-source-checks-v1",
    status:"PASS_SOURCE_ONLY",checks_passed:checks.length,checks,
    scope:{new_modules:4,full_endpoints:5,explicit_arguments:69,native_stages:12,
      first_stage:15,last_stage:26,retained_objects:21,final_objects:25},
    inverse:{files:9,stages,positions},local_python_or_ast_execution:false,
    native_execution:false,provider_requests:0,ref_mutations:0,
    qualification:"Exact source/inverse/schema checks only. Actual runtime and original311 intake remain Root-owned."};
}
