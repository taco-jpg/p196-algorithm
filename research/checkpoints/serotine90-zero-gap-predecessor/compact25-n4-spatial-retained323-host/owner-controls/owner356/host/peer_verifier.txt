"use strict";
function verifyRetained323N4SpatialHostIndependent(input, U) {
  const out = [];
  const norm = x => x === null || typeof x !== "object" ? x :
    Array.isArray(x) ? x.map(norm) : Object.fromEntries(Object.keys(x).sort().map(k => [k,norm(x[k])]));
  const eq = (x,y) => JSON.stringify(norm(x)) === JSON.stringify(norm(y));
  const C = (name,ok) => { if (!ok) throw Error(name); out.push({name,status:"PASS"}); };
  const hash = s => U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const pin = r => ({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const has = (s,parts) => parts.every(p=>s.includes(p));
  C("Whole source input identity",eq(hash(input.author_input.raw),input.author_input.identity) &&
    input.author_input.identity.computed_git_blob==="11e1c3886ccfaa53ab2c3935f730b822d2df5a4d");
  C("Exact byte utility",eq(hash(input.utility_source),input.utility_record) &&
    input.utility_record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const a=JSON.parse(input.author_input.raw),files=a.inverse.files;
  const byPath=Object.fromEntries(files.map(f=>[f.path,f]));
  const byGit=Object.fromEntries(files.map(f=>[f.after_record.computed_git_blob,f]));
  C("Fifteen unique complete pairs",files.length===15&&Object.keys(byPath).length===15);
  let stages=0,positions=0;
  for(const f of files) {
    C("Whole file identities: "+f.path,eq(hash(f.before),pin(f.before_record))&&eq(hash(f.after),pin(f.after_record)));
    let s=f.before;
    for(const t of f.stages) {
      if(!t.positions.every((p,i)=>Number.isSafeInteger(p)&&p>=0&&(i===0||p>t.positions[i-1])))throw Error("position order");
      for(const p of [...t.positions].reverse()) {
        if(s.slice(p,p+t.before_fragment.length)!==t.before_fragment)throw Error("forward span");
        s=s.slice(0,p)+t.after_fragment+s.slice(p+t.before_fragment.length);
      }
      stages++;positions+=t.positions.length;
    }
    if(s!==f.after)throw Error("whole forward");
    for(const t of [...f.stages].reverse())for(const p of t.positions.map((p,i)=>p+i*(t.after_fragment.length-t.before_fragment.length)).reverse()) {
      if(s.slice(p,p+t.after_fragment.length)!==t.after_fragment)throw Error("inverse span");
      s=s.slice(0,p)+t.before_fragment+s.slice(p+t.after_fragment.length);
    }
    C("Whole forward and inverse: "+f.path,s===f.before);
  }
  C("Exact47 stages66 positions,11 literal copies",stages===47&&positions===66&&files.filter(f=>f.before===f.after).length===11);
  const selected={host:"c6eccdd8decc1b2a3e8d41ef61f04f34bd20a0f2",spec:"7ad6364b0d2eaea098adf7eaaa6342049f3269a1",
    workflow:"1aafd5006beb6dd69d8cb3678bb8a41cb7dc910d",activation:"26000b20b4f7cd51563f0ba388680c186e8af775",
    component:"89d0c96efd1e209c5730eb9c564379dda5c1ba97",scope:"6ee47fc6b84f1a0c56f1e8ae58479d2b570e7ab3",
    binding:"973283f4606bcb7d4e2788973b01876f6d3e08b3",transport:"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"};
  C("All selected immutable bodies",Object.values(selected).every(k=>byGit[k]));
  const h=byGit[selected.host].after,s=JSON.parse(byGit[selected.spec].after),p=s.parent;
  const w=byGit[selected.workflow].after,act=JSON.parse(byGit[selected.activation].after);
  const c=byGit[selected.component].after,scope=JSON.parse(byGit[selected.scope].after);
  const b=JSON.parse(byGit[selected.binding].after),tr=byGit[selected.transport].after;
  C("Current11 sources exactly pinned",s.source_files.length===11&&s.source_files.every(r=>byPath[r.path]&&eq(hash(byPath[r.path].after),pin(r))));
  C("Host and component identities propagated",h.includes('SPEC_GIT = "'+selected.spec+'"')&&
    eq(pin(s.component.controller),hash(c))&&eq(pin(s.component.spec),hash(byGit[selected.scope].after))&&
    eq(pin(s.component.binding_template),hash(byGit[selected.binding].after))&&act.controller_git_blob===selected.host&&
    act.spec_git_blob===selected.spec&&act.workflow_git_blob===selected.workflow&&has(w,[selected.host,selected.spec]));

  C("Activation and all owner reviews remainNULL",act.state==="INACTIVE_SOURCE_ONLY"&&
    ["base_commit","root_host_review","fresh_carrier_clearance","owner_review_82","owner_review_295","owner_review_356"].every(k=>act[k]===null)&&
    Object.values(s.future).every(v=>v===null));
  C("Owner reviews and clean two-path gate",has(h,[
    '"owner_review_82", "owner_review_295", "owner_review_356"','re.fullmatch("[0-9a-f]{40}", activation[field])',
    '== [source["source_commit"], activation["base_commit"]]','len(delta) == 5',
    '{w["active_path"]: "A", w["activation_path"]: "M"}','active == inactive and active_record == inactive_record',
    '"Clean base lacks the exact inactive activation"']));
  C("Direct scalar spec keys exist",[...h.matchAll(/\b(?:self\.)?spec\["([^"]+)"\]/g)].every(m=>m[1] in s)&&
    [...h.matchAll(/\bp\["([^"]+)"\]/g)].every(m=>m[1] in p));
  C("Nine exact inherited method bodies",a.inherited_methods.length===9&&
    eq(a.inherited_methods.map(m=>m.name),s.reused_transport_methods)&&a.inherited_methods.every(m=>tr.includes(m.body)));
  C("Four exact inherited top-level helpers",a.inherited_top_functions.length===4&&a.inherited_top_functions.every(m=>tr.includes(m.body)));
  const producer=a.original323_producer;
  for(const k of ["host_controller","host_spec","native_component","native_component_scope"])
    C("Exact actual323 producer: "+k,eq(hash(producer[k].body),pin(producer[k].record)));
  const old=producer.host_controller.body,os=JSON.parse(producer.host_spec.body),oc=JSON.parse(producer.native_component_scope.body);
  C("Original producer selection",pin(producer.host_controller.record).computed_git_blob==="46da8a3302d7983133bea3f07e028e78d926bd56"&&
    pin(producer.host_spec.record).computed_git_blob==="f3a9bc9ec15c077a54b961cb7905ebfe6447adb2"&&
    pin(producer.native_component.record).computed_git_blob==="b4e2995be267cdf4e78021758f8340a33b4337f2");
  C("Existing actual323 review exact, not rerun",eq(hash(input.actual323_review.raw),input.actual323_review.identity)&&
    input.actual323_review.identity.computed_git_blob==="630bdb1f47d56082df657eb2a9548b2a8a9fa0cb"&&
    producer.independent_actual_index==="4e911ff50c1c0bad254a839e886b08fceabdae9c"&&producer.review_reexecuted===false);
  const prior=JSON.parse(input.actual323_review.raw);
  C("Exact current323 run/source/job",["source_commit","base_commit","run_id","job_id","attempt"].every(k=>p[k]===prior.original_execution[k]));
  C("Current primary artifact and complete binding tuple",eq(p.artifact,{id:17953300472,bytes:1305798291,
    sha256:"f7485a1328bc9607183d47e614e1eab7ea94b0a7de0fd6d51ff271f972f1888c"})&&eq(pin(p.binding),pin(prior.current_custody.binding)));
  C("Binding body remains archive-only",prior.current_custody.binding.body_held===false&&
    p.binding_body_availability.includes("ARTIFACT_ONLY")&&p.native323_admission===null);
  C("Original collector summary exact",eq(hash(input.actual323_collector_summary.raw),input.actual323_collector_summary.identity)&&
    input.actual323_collector_summary.identity.computed_git_blob==="b1ae2ad173fb4a0d38f4b7ca77673608a61e659c");
  const cs=JSON.parse(input.actual323_collector_summary.raw);
  C("461payloads plus binding give462 members",cs.files===461&&p.payload_files===461&&p.regular_files===462&&
    eq(pin(cs.binding_record),pin(p.binding))&&cs.custody_errors===0&&cs.unverified_files===0);
  C("Actual323 request and complete-custody observations",eq(cs.request_counts,{current_job_metadata_requests:1,
    parent_archive_endpoint_requests:1,parent_storage_transfers:1})&&cs.whole_compact_verified===true&&eq(cs.fallback_upload_paths,[]));
  const sourceMap={};
  sourceMap[os.workflow.controller_path]=hash(producer.host_controller.body);
  sourceMap[os.workflow.spec_path]=hash(producer.host_spec.body);
  sourceMap[os.workflow.inactive_path]=hash(byGit[selected.workflow].before);
  for(const r of os.source_files)sourceMap[r.path]=pin(r);
  C("All14 original source records match exactly",Object.keys(sourceMap).length===14&&eq(sourceMap,p.reviewed_source_records)&&
    !(os.workflow.activation_path in sourceMap)&&eq(p.workflow,os.workflow)&&eq(p.native_scope,os.component.unchanged_scope));
  C("Actual producer source constructor",has(old,[
    'records = {w["controller_path"]: own, w["spec_path"]: identity(raw), w["inactive_path"]: inactive_record}',
    'records[row["path"]] = actual','source_records=records, changed_paths=changed, activation_record=arec']));
  C("Fixed upload-root observation",p.upload_prefix==="p196-compact25-fresh2-host-evidence/"&&
    p.upload_root_observation.exact_line==="2026-12-27T03:43:06.6196462Z The least common ancestor is /home/runner/work/_temp. This will be the root directory of the artifact"&&
    p.upload_root_observation.archive_request_in_this_lane===false);

  const auth=h.slice(h.indexOf("    def authenticate_current323("),h.indexOf("    def actual_component_binding("));
  C("Whole current ZIP and all members precede native component",has(auth,[
    'set(members) == set(binding["files"]) | {p["binding"]["member"]}',
    'self.stream_member(archive, info, expected, destination)','len(records) == p["regular_files"]',
    'h.fingerprint(path.lstat()) == before','self.current323_authenticated = True'])&&
    has(h,['self.current_job(token)','self.acquire(token)','self.authenticate_current323(path)','self.execute_component()']));
  C("Binding exact file schema and custody guards",has(auth,[
    'set(expected) == {"bytes", "sha256", "computed_git_blob"}',
    'binding["copied_files"] == p["payload_files"] == len(binding["files"])',
    'binding["custody_errors"] == []','binding["unverified_diagnostic_files"] == {}',
    'binding["request_counts_known"] is True','binding["request_counts"] == counts',
    'binding["relocated_once"] == {"input": True, "child": True}','binding["fallback_upload_paths"] == []']));
  const fields=[...auth.matchAll(/\bbinding\["([^"]+)"\]/g)].map(m=>m[1]);
  C("All consumed collector fields exist in literal producer",fields.every(k=>old.includes('"'+k+'":')));
  C("Four original pointer joins",has(auth,[
    '("observed_parent_validation", "child/evidence/compact25-validation.json")',
    '("observed_fresh2_acceptance", "child/evidence/fresh2-acceptance.json")',
    '("observed_attempt", "child/evidence/attempt-result.json")',
    '("exact_runtime_zip_retained", "input/runtime-cache/exact-r95.zip")',
    'binding[field] == binding["files"][member]']));
  C("Current source/job/result paths",eq([p.source_gate_member,p.current_job_member,p.current_jobs_metadata_member,p.host_result_member],
    ["receipts/source-preflight.json","receipts/current-job-binding.json","metadata/current-jobs.original.json","receipts/host-result.json"]));
  C("Current-job schema, numeric IDs and complete raw pin projection",has(tr,[
    '"schema": "p196-original18-retained314-remaining4-current-job-binding-v1"',
    '"job_id": self.job_id, "raw_metadata_record": rec'])&&has(auth,[
    'job_binding["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"',
    'projected(job_binding["raw_metadata_record"])','projected(records[p["current_jobs_metadata_member"]])',
    'jobs["total_count"] == 1 and len(jobs["jobs"]) == 1','job["status"] == "in_progress"']));
  C("Original host success shape matches producer",p.original_host_result_schema==="p196-compact25-two-fresh-host-result-v1"&&
    p.original_host_success_status==="TWO_NEW_MODULES_TWO_FULL_ENDPOINTS63_ACCEPTED"&&
    [...auth.matchAll(/result\["([^"]+)"\]/g)].every(m=>old.includes('"'+m[1]+'":'))&&has(auth,[
    'result["failure"] is None and result["native_failure"] is None',
    'projected(result["whole_compact_record"])','projected(records[p["retained_compact_member"]])']));
  C("Only fixed local compact320 extraction",p.retained_compact_member==="original/compact320.zip"&&
    s.paths.compact_archive==="retained/compact320.zip"&&has(auth,[
    'if member == p["retained_compact_member"]:',"destination = nested","destination = None",
    'expected["bytes"] == compact["artifact"]["bytes"]','expected["sha256"] == compact["artifact"]["sha256"]']));
  C("No old320 endpoint request",s.forbidden_artifact_ids.includes(17951617177)&&
    !s.forbidden_artifact_ids.includes(17953300472)&&s.counts.historical_compact320_archive_requests===0&&
    s.counts.historical_archive_requests===0&&tr.includes('str(self.spec["parent"]["artifact"]["id"]) + "/zip"')&&
    !h.includes("/actions/artifacts/17951617177"));
  C("One endpoint and credential-free storage transfer",has(tr,[
    'self.counts["parent_archive_endpoint_requests"] == 0','self.counts["parent_archive_endpoint_requests"] = 1',
    'self.counts["parent_storage_transfers"] = 1',
    'urllib.request.Request(location, headers={"User-Agent": "p196-original18-remaining5"})',
    'total == art["bytes"] and digest.hexdigest() == art["sha256"]']));
  C("Inherited ZIP path/type/CRC/hash/expansion checks",has(tr,[
    "info.orig_filename == info.filename","name not in names","not info.flag_bits & 1",
    'kind in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG))',
    'not (set(members) & directories)','with archive.open(info, "r") as source:',
    'count <= info.file_size','expected_record(rec, projected(expected), info.filename)',
    'not outside and len(physical) == regular_files','logical not in members']));
  C("Current323 custody is not relabelled dependency authority",s.paths.archive==="original/current323.zip"&&
    s.custody_semantics.current_carrier===s.paths.archive&&s.custody_semantics.historical_compact_view===s.paths.compact_archive&&
    s.custody_semantics.component_whole_current_carrier_field.includes("exact320")&&has(auth,[
    '"current323_native_outputs_installed": 0','"current323_native_acceptance_recomputed": False',
    '"whole323_retained_without_relabeling": True']));

  C("Component bound only after complete current authentication",eq(b.parent,scope.admitted_parent)&&
    b.state==="INACTIVE_SOURCE_ONLY_OWNER_REVIEW_AND_EXECUTION_UNBOUND"&&has(h,[
    'self.current323_authenticated and self.compact_record is not None','binding[name] is None','compact[name] is None',
    'self.component.check_binding(binding, self.scope)','job_name=self.spec["workflow"]["job_key"]'])&&
    c.includes('os.environ.get("GITHUB_JOB") == binding["job_name"]'));
  C("Historical selection remains fixed-member authenticated",s.compact_parent.artifact.id===17951617177&&
    s.compact_parent.selected_files===211&&s.compact_parent.regular_files===212&&
    s.compact_parent.selection_record===null&&
    s.compact_parent.selection_identity_mode==="FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP"&&
    s.compact_parent.primary_binding_record.git_blob==="033691bdcc963099ab0754ec3067e1ce2d5011cc");
  C("Exact physical component roots and historical archive",scope.paths.input_directory===s.paths.materialized_input_directory&&
    scope.paths.runtime_directory===s.paths.runtime_directory&&has(h,[
    'prepared.root == self.tmp / self.spec["paths"]["materialized_input_directory"]',
    'prepared.runtime == self.tmp / self.spec["paths"]["runtime_directory"]',
    'prepared.archive == self.out / self.spec["paths"]["compact_archive"]',
    'whole_current_carrier_custody=str(prepared.archive)'])&&
    c.includes('self.archive = Path(binding["whole_compact_carrier_custody"])'));
  C("Original317 admitted25/full60/R95 boundary unchanged",eq(scope.admitted_parent,oc.admitted_parent)&&
    eq(scope.parent_context,oc.parent_context)&&eq(scope.parent_contract,oc.parent_contract)&&eq(scope.runtime,oc.runtime));
  C("Exactly two fresh modules full7/full9 and final27/66",scope.targets.length===2&&
    scope.counts.explicit_arguments===16&&scope.counts.native_stages===6&&
    scope.counts.retained_parent_objects===25&&scope.counts.retained_parent_context_files===60&&
    scope.counts.initial_context_files===64&&scope.counts.final_context_objects===27&&scope.counts.final_context_files===66&&
    eq(s.component.unchanged_scope,{new_modules:2,full_endpoints:2,explicit_arguments:16,native_stages:6}));
  C("Exact owner-selected sources and Foundation-only direct imports",
    eq(scope.targets.map(r=>r.git_blob),["673f66619f52acd35fedf116da3c52bd00d17335","07931447f45f57d19d32a7da3333c0e3693cab30"])&&
    scope.targets.every(r=>eq(r.imports,["P196.Foundations.LychrelDigitSums"])));
  C("Exact cumulative module and stage resource handoff",eq(scope.limits,s.native_limits)&&eq(scope.preparation_limits,s.preparation_limits)&&
    scope.targets.every(r=>eq(r.module_limits,{native_wall_seconds:1190,native_cpu_seconds:1190,cleanup_wall_seconds:3})&&
      eq(r.stage_limits,{wall_seconds:1200,cpu_seconds:1200})));
  C("Protected current sources and original root binding",has(h,[
    'expected_record(current, expected, "pre-native source " + relative)',
    'gate.protected_inputs[str(path)] = protected',
    'gate.protected_inputs[str(binding_path)] = self.g.file_record(binding_path, len(original_binding_raw))',
    'gate.close_receipt(failure)']));
  C("Real N4 auxiliary compiler output outside strict context",eq(scope.targets[0].auxiliary_ilean,{
    evidence_path:"auxiliary-products/ZeroGapOneSixHighThirdFourthBound.ilean",maximum_bytes:536870912,
    required_after_compile:true,part_of_strict_context:false})&&scope.targets[1].auxiliary_ilean===null&&has(c,[
    'command[-1:-1] = ["-i", str(path)]','record["bytes"] > 0',
    'g.write_json(self.evidence / "n4-ilean-original.json", receipt)','"Foundation_ilean_created": False']));
  C("Collector exact N4 auxiliary and receipt paths",s.component.N4_auxiliary_ilean.path===
    "child/evidence/auxiliary-products/ZeroGapOneSixHighThirdFourthBound.ilean"&&
    s.component.N4_auxiliary_ilean.receipt==="child/evidence/n4-ilean-original.json"&&has(h,[
    '"observed_N4_ilean": files.get(spec["component"]["N4_auxiliary_ilean"]["path"])',
    '"observed_N4_ilean_receipt": files.get(spec["component"]["N4_auxiliary_ilean"]["receipt"])',
    '("child", "child_work_directory", "child_directory")']));
  const col=h.slice(h.indexOf("def collect("),h.indexOf("def main("));
  C("Small original request counter precedes large hashing",col.indexOf("events = sorted")<
    col.indexOf("for directory, dirs, names in os.walk")&&has(col,[
    '"request_counts_known": counts is not None','"UNVERIFIED_DIAGNOSTIC_BYTES"',
    '"retained_in_output": True','"native_acceptance_claimed_by_collector": False']));
  C("Complete or partial custody retained with fallback",has(col,[
    "os.rename(path, target)",'fallback.append(str(path))','os.walk(out, followlinks=False)',
    '"PARTIAL_OUTPUT_INVENTORY"','"whole_current323_verified": verified','"retained_compact320_verified": compact_verified'])&&
    s.limits.collection_wall_seconds===300&&s.limits.collection_file_limit===4096&&s.limits.collection_total_bytes===4294967296);
  C("Workflow read-only and bounded native resources",has(w,[
    "contents: read","actions: read","cancel-in-progress: false","timeout-minutes: 60",
    'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"',
    "persist-credentials: false","ulimit -v 8388608"])&&!w.includes("contents: write")&&!w.includes("actions: write"));
  C("Workflow exact sparse/preflight/output paths",has(w,[
    "/"+s.component.directory+"/","/"+s.workflow.packet_directory+"/",s.workflow.controller_path+" preflight",
    s.workflow.controller_path+" run",s.workflow.controller_path+" collect",
    "$"+"{{ runner.temp }}/"+s.paths.output_directory,"$"+"{{ runner.temp }}/"+s.paths.child_work_directory,
    "$"+"{{ runner.temp }}/"+s.paths.materialized_input_directory,"include-hidden-files: true",
    "compression-level: 0","if-no-files-found: error"])&&(w.match(/if: always\(\)/g)||[]).length===2);
  C("No repeated component/native/provider/reference work",input.component_author_review_rerun===false&&
    input.inherited_actual_review_rerun===false&&input.host_or_python_execution===false&&
    input.provider_requests===0&&input.native_processes===0&&input.reference_changes===0);
  return {schema:"p196-current323-n4-spatial-independent-host-checks-v1",
    status:"PASS_SOURCE_AND_PRODUCER_CONSUMER_INTERFACES",check_count:out.length,failed_count:0,checks:out,
    selected,inverse:{files:15,stages,positions},scope:{new_modules:2,full_endpoints:2,explicit_arguments:16,native_stages:6,
    retained_objects:25,retained_context_files:60,final_objects:27,final_context_files:66},
    current323_binding_body_unheld:true,owner_reviews_and_root_activation_still_required:true,
    python_execution:false,native_execution:false,provider_requests:0,reference_changes:0};
}
