function verifyFailed326SixHostFocusedPeer(input) {
  const U = Function(input.utility.raw + "\nreturn P196RawDataBytes;")();
  const checks = [];
  function stable(x) { return x === null || typeof x !== "object" ? JSON.stringify(x) : Array.isArray(x) ? "[" + x.map(stable).join(",") + "]" : "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + stable(x[k])).join(",") + "}"; }
  const eq = (a,b) => stable(a) === stable(b);
  const id = raw => U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));
  const byte = r => ({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob || r.git_blob});
  function check(name, ok) { checks.push({name,pass:!!ok}); if (!ok) throw Error(name); }
  for (const key of ["author_input","author_verifier","author_checks","utility"]) check("exact.complete." + key,eq(id(input[key].raw),input[key].identity));
  for (const key of ["host","spec"]) check("exact.producer." + key,eq(id(input.original_producer[key].raw),input.original_producer[key].identity));
  check("fixed.author-input",input.author_input.identity.computed_git_blob === "bb5ed1cb7f1032e8faa2e1549a00e1b6c8c87246");
  check("fixed.author-verifier",input.author_verifier.identity.computed_git_blob === "199e7be935f1c0b307dc4da01b8047d964548c24");
  check("fixed.author-checks",input.author_checks.identity.computed_git_blob === "c4e34d1fb2f8a69f3558841a8004183bf01fb74a");
  check("fixed.byte-utility",input.utility.identity.computed_git_blob === "1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const a=JSON.parse(input.author_input.raw),inv=a.inverse;
  const selected={
    "original18_six_host.py":"4793aa8e147f75d63b7482d3f286cd6b5a984862",
    "host-spec.json":"e33d6bedacdbcfa7879518eda136bc24ac4f6468",
    "workflow.inactive.yml":"368e45aa26d39c705b2d94b28c1aa9637629e758",
    "run-activation.json":"939d79c8481bccdee15944cf78b9d02138a1056b"};
  const files={};
  check("inverse.complete-four-fifteen",inv.files.length===4 && inv.stage_count===15 && inv.position_count===15 && inv.files.reduce((n,r)=>n+r.stages.length,0)===15);
  for (const row of inv.files) {
    const name=row.path.slice(row.path.lastIndexOf("/")+1); files[name]=row;
    check("inverse.full-identities."+name,eq(id(row.before),row.before_record)&&eq(id(row.after),row.after_record)&&row.after_record.computed_git_blob===selected[name]);
    let s=row.before,ok=true;
    for(const x of row.stages){ok=ok&&s.slice(x.offset_utf16,x.offset_utf16+x.before.length)===x.before;s=s.slice(0,x.offset_utf16)+x.after+s.slice(x.offset_utf16+x.before.length);}
    ok=ok&&s===row.after;
    for(const x of [...row.stages].reverse()){ok=ok&&s.slice(x.offset_utf16,x.offset_utf16+x.after.length)===x.after;s=s.slice(0,x.offset_utf16)+x.before+s.slice(x.offset_utf16+x.after.length);}
    check("inverse.complete-both-directions."+name,ok&&s===row.before);
  }
  const host=files["original18_six_host.py"].after,oldHost=files["original18_six_host.py"].before;
  const spec=JSON.parse(files["host-spec.json"].after),oldSpec=JSON.parse(files["host-spec.json"].before),p=spec.parent;
  const activation=JSON.parse(files["run-activation.json"].after),workflow=files["workflow.inactive.yml"].after;
  function def(source,name,indent) {
    const marker=" ".repeat(indent)+"def "+name+"(";
    const lines=source.split("\n"),start=lines.findIndex(x=>x.startsWith(marker));
    if(start<0)throw Error("Missing function "+name);
    let end=start+1;
    while(end<lines.length){const line=lines[end],m=line.match(/^(\s*)(?:def |class )/);if(m&&m[1].length<=indent)break;end++;}
    return lines.slice(start,end).join("\n");
  }
  for(const [name,indent] of [["verified_module",0],["load_spec",0],["source_preflight",0],["__init__",4],["event",4],["actual_component_binding",4],["execute_component",4],["run",4],["close",4],["collect",0],["main",0]])
    check("unchanged.body."+name,def(host,name,indent)===def(oldHost,name,indent));
  for(const key of ["component","source_files","compact_parent","counts","paths","transport","limits","native_limits","preparation_limits"])
    check("unchanged.contract."+key,eq(spec[key],oldSpec[key]));
  check("native.six-only",eq(spec.component.unchanged_scope,{new_modules:6,full_endpoints:8,explicit_arguments:114,native_stages:18})&&spec.component.controller.computed_git_blob==="95e39b33cff2fd07476650c91f3816828db2c967");
  check("native.retained-plus-three",spec.counts.base_parent_objects===25&&spec.counts.base_parent_context_files===60&&spec.counts.parent_objects===28&&spec.counts.parent_context_files===71&&spec.counts.initial_context_files===83&&spec.counts.final_objects===34&&spec.counts.final_context_files===89);
  check("activation.inert",activation.state==="INACTIVE_SOURCE_ONLY"&&activation.base_commit===null&&activation.root_host_review===null&&activation.fresh_carrier_clearance===null&&Object.values(spec.future).every(x=>x===null));
  check("activation.pin-chain",host.includes('SPEC_GIT = "'+selected["host-spec.json"]+'"')&&workflow.includes(selected["original18_six_host.py"])&&workflow.includes(selected["host-spec.json"])&&activation.controller_git_blob===selected["original18_six_host.py"]&&activation.spec_git_blob===selected["host-spec.json"]&&activation.workflow_git_blob===selected["workflow.inactive.yml"]&&activation.parent_artifact_id===17954721593);
  const producer=JSON.parse(input.original_producer.spec.raw),producerHost=input.original_producer.host.raw;
  const expectedSource={...Object.fromEntries(producer.source_files.map(x=>[x.path,byte(x)])),
    [producer.workflow.controller_path]:input.original_producer.host.identity,
    [producer.workflow.spec_path]:input.original_producer.spec.identity,
    [producer.workflow.inactive_path]:{bytes:3006,computed_git_blob:"1aafd5006beb6dd69d8cb3678bb8a41cb7dc910d",sha256:"2599cefef121748bbec683a9e6a031789f57e54ec2b5a72e85d16ef8a5466427"}};
  check("producer.complete-fourteen-source-correspondence",Object.keys(expectedSource).length===14&&eq(p.reviewed_source_records,expectedSource));
  const oldActivation=JSON.parse(a.actual.activation.body),terminal=JSON.parse(a.actual.terminal.body),custody=JSON.parse(a.actual.root_custody.body);
  check("parent.terminal-failure",terminal.run.status==="completed"&&terminal.run.conclusion==="failure"&&terminal.run.id===p.run_id&&terminal.run.head_sha===p.source_commit&&terminal.jobs.jobs[0].id===p.job_id&&terminal.run.run_attempt===p.attempt);
  check("parent.real-carrier",eq(p.artifact,{id:custody.artifact.id,bytes:custody.artifact.size_in_bytes,sha256:custody.artifact.digest.slice(7)})&&eq(byte(p.binding),custody.console.binding_record)&&p.payload_files===364&&p.regular_files===365);
  check("parent.original-controls",p.base_commit===oldActivation.base_commit&&p.root_host_review===oldActivation.root_host_review&&p.fresh_carrier_clearance===oldActivation.fresh_carrier_clearance&&["82","295","356"].every(k=>p.owner_reviews[k]===oldActivation["owner_review_"+k]));
  check("parent.exact-upload-observation",p.upload_prefix==="p196-n4-spatial-retained323-evidence/"&&p.upload_root_observation.least_common_ancestor_line===custody.upload_root_line&&a.actual.log.body.includes(p.upload_root_observation.output_path_line)&&a.actual.log.body.includes(p.upload_root_observation.file_count_line));
  check("parent.no-acceptance-label",p.status==="ROOT_SELECTED_FAILED326_COMPLETE_CUSTODY_NO_NATIVE_ACCEPTANCE"&&p.native326_admission===null&&p.independent326_review===null&&p.native326_outputs_installed===0);
  const raw={};
  for(const row of a.decoded_raw_originals){const data=U.decodeCanonicalBase64(row.base64,U.LIMITS.logical_record_bytes),rec=U.rawIdentity(data),body=U.utf8Decode(data,U.LIMITS.logical_record_bytes);check("raw.pin."+row.member,eq(rec,byte(row.record))&&eq(rec,byte(p.observed_raw_records["child/evidence/"+row.member])));raw[row.member]={body,record:rec,obj:row.member.endsWith(".json")?U.parseLosslessJSON(body).value:null};}
  check("raw.only-fourteen",Object.keys(raw).length===14&&Object.keys(p.observed_raw_records).length===14);
  const values={attempt:raw["attempt-result.json"].obj,failed_stage:raw["stage-results/01-compile.json"].obj,stage_input:raw["stage-inputs/01-compile.json"].obj,process:raw["stages/01-compile/process-result.json"].obj,auxiliary:raw["n4-ilean-original.json"].obj,restored:raw["compact25-validation.json"].obj,compiler:raw["compiler-before-native.json"].obj};
  const start=host.indexOf('            attempt = original_json("child/evidence/attempt-result.json")'),end=host.indexOf('        require(h.fingerprint(path.lstat()) == before,',start),block=host.slice(start,end);
  for(const [name,obj]of Object.entries(values)){const keys=[...block.matchAll(new RegExp("\\b"+name+"\\[\\x22([^\\x22]+)\\x22\\]","g"))].map(m=>m[1]);check("new-guard.actual-keys."+name,keys.length>0&&keys.every(k=>Object.prototype.hasOwnProperty.call(obj,k)));}
  const v=values;
  check("failure.actual-status-and-errors",v.attempt.status===p.original_host_result_status&&eq(v.attempt.failure,p.observed_native_failure)&&a.actual.log.body.includes("N4_SPATIAL323_HOST_FAILURE "+JSON.stringify(p.observed_host_failure).replace(/:/g,": ").replace(/,/g,", ")));
  check("failure.only-compile",v.attempt.last_started_stage==="01-compile"&&v.attempt.completed_stage_records.length===1&&v.attempt.completed_stage_records[0].module===p.failed_native.module&&v.attempt.completed_stage_records[0].status==="FAILED"&&eq(v.attempt.accepted_fresh_modules,{})&&eq(v.attempt.present_fresh_objects,{}));
  check("failure.null-post-state",v.failed_stage.process===null&&v.failed_stage.context_after===null&&v.failed_stage.observed_axioms===null&&p.failed_native.context_after===null&&p.failed_native.embedded_stage_process===null);
  check("failure.actual-process",v.process.schema==="p196-original18-owned-stage-result-v1"&&v.process.status==="FAILED"&&v.process.returncode===1&&v.process.elapsed_seconds.source==="0.6584205209999254"&&v.process.timed_out===false&&v.process.warning_seen===false&&v.process.cleanup_error===null&&v.process.raw_streams_complete===true);
  check("failure.command-join",eq(v.process.command,v.failed_stage.command)&&eq(v.process.command,v.auxiliary.command)&&v.stage_input.source.git_blob===p.failed_native.source);
  check("failure.pre-context-only",Object.keys(v.failed_stage.context_before).length===64&&eq(v.failed_stage.context_before,v.stage_input.context_before)&&Object.entries(v.restored.parent_context_epoch).every(([k,r])=>eq(v.failed_stage.context_before[k],r)));
  check("failure.restored25-distinct",v.restored.retained_objects===25&&v.restored.retained_context_files===60&&eq(v.restored.native_parent,a.component_parent_contract)&&v.restored.accepted_object_recompilations===0&&v.restored.accepted_object_replays===0);
  check("failure.compiler-before",v.compiler.schema==="p196-original18-exact-compiler-observation-v1"&&v.compiler.status==="EXACT_VERSION_PASSED"&&v.compiler.process.status==="PASS"&&v.compiler.process.returncode===0&&v.compiler.process.source_commit===p.source_commit);
  check("failure.partial-sidecar",v.auxiliary.status==="FAILED_OR_PARTIAL_COMPILER_OUTPUT"&&v.auxiliary.record.bytes===20451&&v.auxiliary.record.git_blob==="9d2563913b75146a9d493dbba100bfb59bf0da85"&&v.auxiliary.part_of_strict_context===false&&v.auxiliary.separate_mathematical_credit===0);
  check("boundary.complete-member-hashes",host.includes('set(members) == set(binding["files"]) | {p["binding"]["member"]}')&&host.includes('records[member] = self.stream_member(archive, info, expected, destination)')&&host.includes('len(records) == p["regular_files"]'));
  check("boundary.only-compact-materialized",host.includes('destination = nested\n                elif member == p["retained_current323_member"]:')&&host.includes('destination = None\n                else:')&&host.includes('new_component_native_parent": self.scope["admitted_parent"]'));
  check("boundary.failed-success-absent",host.includes('binding["observed_fresh2_acceptance"] is None')&&host.includes('"child/evidence/fresh2-acceptance.json" not in members')&&host.includes('module.replace(".", "/") + ".olean" not in members'));
  check("boundary.partial-sidecar-authenticated-not-installed",host.includes('records[p["N4_auxiliary_ilean"]["path"]]')&&host.includes('"N4_partial_ilean_installed": False')&&host.includes('"original326_native_accepted_modules": 0')&&host.includes('"original326_post_failed_stage_context_claim": None'));
  check("boundary.no-old-endpoint",spec.forbidden_artifact_ids.includes(17953300472)&&spec.forbidden_artifact_ids.includes(17951617177)&&spec.counts.historical_current323_archive_requests===0&&spec.counts.historical_compact320_archive_requests===0);
  check("producer.failure-constructor-compatible",producerHost.includes('"status": self.status if failure is None else "FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE"')&&producerHost.includes('"job_id": self.job_id, "failure": failure, "native_failure": self.native_failure')&&producerHost.includes('"observed_fresh2_acceptance": files.get("child/evidence/fresh2-acceptance.json")'));
  check("source-preflight-before-intake",host.indexOf("    require_bound_parent(spec)",host.indexOf("def source_preflight"))<host.indexOf("    source = h.current_environment(spec)",host.indexOf("def source_preflight"))&&def(host,"source_preflight",0).includes('activation["state"] == "ROOT_BOUND_ONE_CURRENT326_FOR_ORIGINAL18_SIX"'));
  return {schema:"p196-failed326-six-host-focused-independent-checks-v1",status:"PASS_FOCUSED_SOURCE_AND_ACTUAL_FAILURE_INTERFACE",passed:checks.length,failed:0,checks,qualification:{native_controller_execution:false,archive_or_provider_request:false,ref_mutation:false,failed_current_native_credit:0,partial_ilean_is_acceptance:false,post_failed_stage_context_verified:false,future_activation_unbound:true,scope:"Four-file failed-parent delta and its actual producer/record interfaces; unchanged component and earlier suites are not re-executed."}};
}
