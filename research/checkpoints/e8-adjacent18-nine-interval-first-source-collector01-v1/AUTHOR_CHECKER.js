"use strict";
function reviewFrozenNineCollector(d, pin) {
  const checks=[];
  const canonical=x=>Array.isArray(x)?x.map(canonical):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x);
  const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  function check(id,ok,detail) { checks.push({id,status:ok?"PASS":"FAIL",detail}); }
  function apply(input,positions,before,after) {
    let out=input;
    for(const at of [...positions].sort((a,b)=>b-a)){
      if(out.slice(at,at+before.length)!==before)throw Error("inverse exact span "+at);
      out=out.slice(0,at)+after+out.slice(at+before.length);
    }
    return out;
  }
  for(const kind of ["source","workflow"]){
    const inv=d.inverse.value[kind],old=d["baseline_"+kind],now=d[kind];
    check(kind+".baseline_pin",same(pin(old.text),inv.baseline),inv.baseline);
    check(kind+".current_pin",same(pin(now.text),inv.current),inv.current);
    let current=old.text;
    for(const g of inv.groups){
      check(kind+"."+g.id+".before",same(pin(current),g.before_stage),g.before_stage);
      current=apply(current,g.before_offsets_utf16,g.before,g.after);
      check(kind+"."+g.id+".after",same(pin(current),g.after_stage),g.after_stage);
      check(kind+"."+g.id+".count",g.count===g.before_offsets_utf16.length&&g.count===g.after_offsets_utf16.length,g.count);
    }
    check(kind+".forward_whole",current===now.text,now.pin);
    for(const g of [...inv.groups].reverse())current=apply(current,g.after_offsets_utf16,g.after,g.before);
    check(kind+".reverse_whole",current===old.text,old.pin);
  }
  check("source.groups",d.inverse.value.source.groups.length===11,11);
  check("workflow.groups",d.inverse.value.workflow.groups.length===8,8);
  check("generic.count",d.api.value.generic_declarations.length===8,8);
  for(const g of d.api.value.generic_declarations){
    check("generic."+g.name+".baseline",d.baseline_source.text.slice(g.baseline_start_utf16,g.baseline_end_utf16)===g.source,pin(g.source));
    check("generic."+g.name+".current",d.source.text.slice(g.start_utf16,g.end_utf16)===g.source,pin(g.source));
  }
  for(const s of d.api.value.spans){
    const current=d.source.text.slice(s.start_utf16,s.end_utf16);
    check("api."+s.id+".full_span",current===s.source&&same(pin(current),{git_blob:s.git_blob,sha256:s.sha256,bytes:s.bytes}),{start:s.start_utf16,end:s.end_utf16,sha256:s.sha256});
    let old=d.baseline_source.text.slice(s.baseline_start_utf16,s.baseline_end_utf16);
    for(const g of d.inverse.value.source.groups)old=old.split(g.before).join(g.after);
    check("api."+s.id+".identity_derivation",old===current,s.changed_identity_groups);
  }
  check("api.main.three_literals",d.api.value.main_identity_only.changes===3&&d.api.value.main_identity_only.regions.length===3,d.api.value.main_identity_only.regions.map(x=>x.id));
  let main=d.source.text.slice(d.source.text.indexOf("def main():"));
  for(const g of [...d.api.value.main_identity_only.regions].reverse())main=main.split(g.after).join(g.before);
  check("api.main.exact_restoration",main===d.baseline_source.text.slice(d.baseline_source.text.indexOf("def main():")),pin(main));
  const sourceGuards=[
    ['repository','assert os.environ["GITHUB_REPOSITORY"] == REPO'],
    ['push','assert os.environ["GITHUB_EVENT_NAME"] == "push"'],
    ['preserve_job','assert os.environ["GITHUB_JOB"] == "preserve"'],
    ['attempt','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],
    ['once','assert prior["total_count"] == len(prior["workflow_runs"]) == 1'],
    ['fresh','assert not out.exists()'],
    ['optimization','if not __debug__: raise RuntimeError("Python optimization is forbidden")'],
    ['affinity','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'],
    ['memory','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))'],
    ['cpu','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))'],
    ['wall','signal.setitimer(signal.ITIMER_REAL, 1200)'],
    ['producer_success','assert original["status"] == "completed" and original["conclusion"] == "success"'],
    ['single_job','assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB'],
    ['artifact_expiry','assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]'],
    ['artifact_digest','assert a["digest"] == "sha256:" + digest'],
    ['archive_exact','assert len(data) == size and sha(data) == digest'],
    ['member_limit','assert 0 < len(infos) <= 10000'],
    ['expanded_limit','assert sum(i.file_size for i in infos) <= MAX_EXPANDED'],
    ['member_size','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER'],
    ['no_commit_ref','assert path in ("/git/blobs", "/git/trees")'],
    ['error_no_retry','FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY'],
    ['token_clear','        TOKEN = None']
  ];
  for(const [id,literal] of sourceGuards)check("guard."+id,d.source.text.includes(literal),literal);
  check("preservation.before_parse",d.source.text.indexOf('parts_manifest = {')<d.source.text.indexOf('with zipfile.ZipFile(io.BytesIO(data)) as z:'),"Original slices and manifest are prepared before ZIP member parsing.");
  check("preservation.every_member",d.source.text.includes("for info in infos:")&&d.source.text.includes('add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,'),"No member selection or source filtering.");
  check("preservation.no_packed_exception",!d.source.text.includes("native_result.zip")&&!d.source.text.includes("INVENTORY.json"),"Ordinary bounded collector unchanged.");
  for(const [id,literal] of [
    ["shell","timeout --signal=TERM --kill-after=30s 1260s python3 "],
    ["job","    timeout-minutes: 30"],
    ["step","        timeout-minutes: 22"],
    ["receipt","        timeout-minutes: 3"],
    ["thread","      LEAN_NUM_THREADS: '1'"],
    ["source_sha",d.source.pin.sha256],
    ["source_bytes","assert p.stat().st_size == "+d.source.pin.bytes],
    ["final_success",'assert r[\'status\']==\'IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF\''],
    ["zero_actions","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"],
    ["final_tree","assert r['output_tree']==r['current_tree']"]
  ])check("workflow."+id,d.workflow.text.includes(literal),literal);
  check("workflow.one_sparse_source",d.workflow.text.split("\n").filter(x=>x.trim().startsWith("/research/")).length===1,d.config.control_directory+"/publish_original_artifacts.py");
  for(const [key,value] of Object.entries(d.baseline_packet.value.resources))check("limits."+key,same(d.contract.value.resources[key],value),value);
  for(const [key,value] of Object.entries(d.baseline_packet.value.archive_caps))check("archive_caps."+key,same(d.contract.value.archive_caps[key],value),value);
  check("baseline.commit",d.baseline_commit.value.sha==="bd705601dd5f94552230d3723a3f70edc7046207"&&d.baseline_commit.value.tree.sha==="5052ff94980d39aa61b52d64510538aa1d6cb9f0",d.baseline_commit.value.tree.sha);
  check("baseline.approval",d.baseline_root_review.value.status==="PASS_APPROVE_ONE_FIRST_ORIGINAL_SOURCE_PAIR_COLLECTION",d.baseline_root_review.pin);
  check("baseline.root_subject",d.baseline_commit.value.parents[0].sha===d.baseline_root_review.value.candidate.commit,d.baseline_root_review.value.candidate);
  check("parent.fixed",d.parent_commit.value.sha===d.config.parent&&d.parent_commit.value.tree.sha===d.config.parent_tree,{commit:d.config.parent,tree:d.config.parent_tree});
  check("producer.commit",d.producer_commit.value.sha===d.task.producer.head&&d.producer_commit.value.tree.sha===d.task.producer.tree,d.task.producer);
  check("producer.review_parent",d.producer_commit.value.parents.length===1&&d.producer_commit.value.parents[0].sha===d.preparation_control_peer.value.subject.candidate,d.preparation_control_peer.value.subject);
  check("preparation.root_subject",same(d.preparation_root_review.value.subject,d.preparation_control_peer.value.subject),d.preparation_root_review.pin);
  check("preparation.packet_binding",same(d.preparation_control_peer.value.source_packet,d.preparation_packet.pin),d.preparation_packet.pin);
  check("preparation.root_status",d.preparation_root_review.value.status==="APPROVED_FIRST_SOURCE_PREPARATION_ONLY_NOT_A_LEAN_RESULT",d.preparation_root_review.value.status);
  check("preparation.peer_status",d.preparation_control_peer.value.status==="PASS_SOURCE_CONTROL_INPUT_AND_CUSTODY_REVIEW_ONLY_NOT_INVOKED",d.preparation_control_peer.value.status);
  for(const x of d.deployed_bindings.value.parent.absences)check("parent.absent."+x.path,x.found===false,x.chain);
  for(const x of d.deployed_bindings.value.producer.paths){
    const expected=Object.values(d.preparation_packet.value.controls).find(p=>p.path===x.path);
    check("producer.deployed."+x.path,!!expected&&x.found===true&&x.entry.sha===expected.git_blob,{observed:x.entry,expected});
  }
  const scope=d.api.value.scope;
  check("scope.fixed_counts",scope.modules===3&&scope.endpoints===9&&same(scope.endpoint_counts,[4,2,3]),{modules:scope.modules,endpoints:scope.endpoints,per_module:scope.endpoint_counts});
  check("scope.plan_order",same(scope.target_order,d.expected_plan.value.target_order),scope.target_order);
  check("scope.two_internal_edges",same(scope.same_cohort_imports,d.preparation_packet.value.source_scope.same_cohort_edges)&&scope.same_cohort_imports.length===2,scope.same_cohort_imports);
  check("scope.no_pending_external",scope.pending_external_source_dependencies.length===0,[]);
  check("scope.original622_only",scope.accepted_input.pairs===622&&scope.complete_accepted_records.count===100,{input:622,required:100});
  check("scope.expected_not_actual",d.fixed_binding.value.future.actual_source_commit===null&&d.fixed_binding.value.future.actual_source_tree===null&&d.fixed_binding.value.future.actual_source_plan===null&&d.fixed_binding.value.future.actual_source_bundle===null,d.fixed_binding.value.future);
  check("scope.plan_identity",same(pin(d.expected_plan.text),scope.reviewed_expected_plan),scope.reviewed_expected_plan);
  check("scope.three_targets_uncompiled",scope.targets.every(t=>t.accepted===false&&t.compiled===false),scope.targets.map(t=>t.module));
  for(let i=0;i<d.targets.length;i++){
    const target=d.targets[i],source=d.lean_sources[i],plan=d.expected_plan.value.modules[target.module];
    check("target."+i+".full_source",same(pin(source.text),target.source),target.source);
    check("target."+i+".plan_source",plan.sha256===target.source.sha256&&plan.bytes===target.source.bytes,{sha256:plan.sha256,bytes:plan.bytes});
    check("target."+i+".imports",same(plan.imports,target.imports),target.imports);
    check("target."+i+".endpoint_order",same(plan.endpoints,target.endpoints)&&plan.endpoints.length===[4,2,3][i],target.endpoints);
    const ns=source.text.match(/^namespace (\S+)$/m)[1];
    const prints=[...source.text.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]);
    check("target."+i+".actual_print_order",same(prints,target.endpoints),prints);
    for(const h of target.headers){
      const text=source.text.slice(h.start_utf16,h.end_utf16);
      check("header."+h.endpoint,text===h.header&&same(pin(text),{git_blob:h.git_blob,sha256:h.sha256,bytes:h.bytes}),{start:h.start_utf16,end:h.end_utf16,sha256:h.sha256});
    }
  }
  check("dependencies.original_map_count",Object.keys(d.original622_map.value).length===622,d.original622_map.pin);
  check("dependencies.required100",Object.keys(d.complete_original100.value.records).length===100&&d.complete_original100.value.count===100,d.complete_original100.pin);
  const required=d.complete_original100.value.records;
  for(const name of Object.keys(required).sort()){
    check("dependency.whole_record."+name,same(required[name],d.original622_map.value[name]),{required:pin(JSON.stringify(canonical(required[name]))),original:pin(JSON.stringify(canonical(d.original622_map.value[name])))});
  }
  check("dependencies.plan_names",same(Object.keys(required).sort(),d.expected_plan.value.adjacent18_nine_interval_staging.accepted_dependency_names.slice().sort()),100);
  for(const target of scope.target_order)check("dependencies.new_target_absent."+target,!Object.hasOwn(d.original622_map.value,target),target);
  check("logs.guard",d.producer_log_guard.value.head===d.task.producer.head&&d.producer_log_guard.value.run===d.task.producer.run&&d.producer_log_guard.value.job===d.task.producer.job,d.producer_log_guard.value);
  for(const e of d.producer_terminal.value.exact_log_excerpts){
    check("logs.exact_excerpt."+e.needle,d.producer_saved_log.text.slice(e.start_utf16,e.end_utf16)===e.text&&e.text.includes(e.needle),{start:e.start_utf16,end:e.end_utf16,sha256:e.sha256});
  }
  for(const a of [d.task.primary,d.task.receipt]){
    check("archive."+a.id+".fixed_tuple",d.source.text.includes(a.id+": ("+a.bytes+', "'+a.sha256+'"'),a);
    check("archive."+a.id+".name_in_saved_log",d.producer_saved_log.text.includes(a.name),a.name);
    check("archive."+a.id+".length_in_saved_log",d.producer_saved_log.text.includes("Final size is "+a.bytes+" bytes."),a.bytes);
    check("archive."+a.id+".root_exclusive",a.original_status==="UNTOUCHED_ROOT_EXCLUSIVE",a.original_status);
  }
  for(const [k,v] of Object.entries(d.fixed_binding.value.author_actions))check("author.zero."+k,v===0,v);
  for(const [k,v] of Object.entries(d.fixed_binding.value.future))check("future."+k,k==="new_mathematical_acceptance"?v===0:v===null,v);
  check("authority.root_activation",d.fixed_binding.value.activation_owner==="root","root");
  return {schema:"e8-adjacent18-nine-interval-first-source-collector-author-checks-v1",status:checks.every(c=>c.status==="PASS")?"PASS_STATIC_SOURCE_CONTROL_AND_BINDINGS_ONLY":"BLOCKED_STATIC_CHECK",checks,check_count:checks.length,passed:checks.filter(c=>c.status==="PASS").length,failed:checks.filter(c=>c.status!=="PASS").length,collector_invoked:false,original_access:false,new_mathematical_acceptance:0};
}
