function reviewReceiver3(I,H) {
const checks=[], stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)), ck=(name,ok)=>checks.push({name,status:ok?"PASS":"FAIL"});
const P=JSON.parse(I.plan), C=I.case, R=I.receiver, V=I.validator, W=I.workflow, T=I.contract;
ck("actual_source_and_input_parent",I.actual.sha===I.expected_source_core&&I.actual.parents.length===1&&I.actual.parents[0].sha===I.input_parent);
ck("exact_source_additions_preserve_all_inputs",I.delta.length===I.expected_source_additions&&I.delta.every(x=>x.before===null&&x.path.startsWith(I.prefix+"/")));
ck("whole_receiver_pin",eq(H(R),T.receiver_pin));
ck("literal_whole_validator",V===I.old_validator&&eq(H(V),T.validator_pin));
ck("whole_workflow_pin",eq(H(W),T.workflow_pin)&&eq(H(W),P.workflow_pin));
ck("whole_prepared_plan_pin",eq(H(I.plan),T.prepared_plan_pin));
for(const [file,before,after] of [["receive_originals.py",I.old_receiver,R],["workflow_candidate.yml.txt",I.old_workflow,W]]) {
let f=before;const frames=I.frames.filter(x=>x.file===file);
for(const x of frames){ck("forward:"+x.label,f.split(x.before).length-1===x.count);f=f.split(x.before).join(x.after);}
ck("whole_forward:"+file,f===after);
let b=after;for(const x of frames.slice().reverse()){ck("inverse:"+x.label,b.split(x.after).length-1===x.count);b=b.split(x.after).join(x.before);}
ck("whole_inverse:"+file,b===before);
}
ck("exact31_frames",I.frames.length===31);
const changed=[];
for(const b of I.blocks){ck("whole_block:"+b.name,I.old_receiver.includes(b.before)&&R.includes(b.after)&&eq(H(b.before),b.before_pin)&&eq(H(b.after),b.after_pin));ck("block_status:"+b.name,b.status===(b.before===b.after?"UNCHANGED":"CHANGED"));if(b.before!==b.after)changed.push(b.name);}
ck("five_changed_twentyone_literal_callables",I.blocks.length===26&&eq(changed,["review_gate","receive","publish_group","publish_batch","main"]));
const descriptor=s=>s.slice(s.indexOf("    descriptor = {"),s.indexOf("    raw = json_bytes(descriptor)"));
ck("group_v2_descriptor_literal",descriptor(R)===descriptor(I.old_receiver));
ck("unarmed_prepared_plan",P.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
ck("current_schema",P.schema==="p196-one-bundle-three-native8-receiver-plan-v1"&&R.includes('"'+P.schema+'"'));
ck("fixed_repo_branch",P.repository==="taco-jpg/p196-algorithm"&&P.branch==="research/serotine95-affine-nine-consumers-r1-native-20261224");
ck("one_three_four_twentyfour",P.group_count===1&&P.selected_module_count===3&&P.full_endpoint_count===4&&P.selected_member_count===24&&P.cases.length===1);
ck("one_request_no_retry_no_native_no_ref",P.original_download_limit===1&&P.per_original_download_limit===1&&!P.automatic_retry&&P.forbidden_ref_mutation===true&&P.native_processes===0&&P.accepted_proof_replays===0);
ck("two_nonauthor_controls",R.includes('require(len(reviewers) == 2')&&R.includes('report["reviewer"] != "R134 /root/verification_access"')&&T.two_distinct_non_author_reviewers_required);
ck("six_activation_fields",R.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
ck("sole_new_original_pair",R.includes("ORIGINAL_IDS = ((52170111601, 17999184046),)")&&!R.includes("52148455639")&&!R.includes("52155028193"));
ck("no_original_log_route",!/(?:actions\/jobs\/|\/logs)/.test(R));
ck("only_git_subprocesses",R.split("\n").filter(x=>x.includes("subprocess.check_output(")).length===2&&R.includes('subprocess.check_output(["git", "show"')&&R.includes('subprocess.check_output(["git", "rev-parse", "HEAD"]'));
ck("only_git_object_posts",eq(P.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&R.includes('(method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits"))'));
ck("attempt1_push_only",R.includes('os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
const latch=R.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"'),request=R.indexOf('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"');
ck("persisted_latch_precedes_archive_request",latch>=0&&latch<request&&R.slice(latch,request).includes("record_state()"));
ck("workflow_caps_unchanged",["ulimit -v 1048576","ulimit -s 65536","ulimit -t 180","timeout --signal=TERM --kill-after=10s 600","timeout-minutes: 12","fetch-depth: 0","persist-credentials: false","cancel-in-progress: false"].every(s=>W.includes(s)));
ck("workflow_data_only",!/(?:\blean\s|lean4checker|lake\s+build)/.test(W));
ck("retired_native_and_receiver_forbidden",P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml")&&P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-six-originals.yml"));
ck("all_eleven_input_pins",Object.keys(P.input_pins).length===11&&Object.keys(I.files).length===11);
for(const [name,body]of Object.entries(I.files))ck("input:"+name,eq(H(body),P.input_pins[name]));
ck("literal_case_reference",eq(JSON.parse(I.files[P.cases[0].path]),C)&&eq(H(I.files[P.cases[0].path]),P.cases[0].pin));
ck("literal_scope",I.files["cases/"+C.case_id+"/ORIGINAL_SCOPE.json"]===I.scope&&eq(C.original_scope,JSON.parse(I.scope))&&eq(C.original_scope_pin,H(I.scope)));
ck("exact_original_identity",C.original.run_id===52170111601&&C.original.job_id===161323008323&&C.original.run_attempt===1&&C.original.head===I.acceptance.identity.head&&C.original.artifact_id===17999184046);
const artifact=I.acceptance.artifact_metadata.artifacts.find(a=>a.id===17999184046);
ck("zip_pin",C.original.zip_bytes===artifact.size_in_bytes&&"sha256:"+C.original.zip_sha256===artifact.digest&&C.original.artifact_name===artifact.name);
ck("tar_pin",C.original.tar_bytes===I.bundle.bytes&&C.original.tar_sha256===I.bundle.sha256&&C.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz");
ck("closed_original_terminal_parser_open_archive",C.original_terminal_latch==="CLOSED_SPENT1"&&C.saved_parser_latch==="CLOSED_SPENT1"&&C.archive_latch.owner==="Root95"&&C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1);
ck("partial_partition_retained",C.original_conclusion==="failure"&&C.full_cohort_acceptance_present===false&&eq(C.original_partition,I.acceptance.partition)&&eq(C.original_accepted_records,I.acceptance.accepted));
ck("exact_selected_order",eq(C.providers.map(p=>p.module),I.acceptance.accepted.map(p=>p.module))&&eq(P.module_order,C.providers.map(p=>p.module)));
ck("complete114_context",C.original_old_module_count===114&&Object.keys(C.expected_old_objects).length===114&&eq(C.expected_old_objects,I.old_objects));
const pair=p=>({bytes:p.bytes,sha256:p.sha256});
const available=Object.fromEntries(I.old_providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
ck("old114_sources_objects_match",Object.keys(available).length===114&&I.old_providers.every(p=>eq(pair(p.object),C.expected_old_objects[p.module])));
let endpoints=0,size=0;const names=new Set(Object.values(C.shared_member_paths));
for(const [i,p]of C.providers.entries()){
const rec=I.acceptance.accepted[i],short=p.module.split(".").at(-1)+".lean.txt";
ck("provider:"+i,p.original_target_index===i+1&&C.original_scope.targets[i].module===p.module&&eq(p.accepted_record,rec)&&eq(p.object,rec.object)&&p.source.bytes===rec.source_bytes&&p.source.sha256===rec.source_sha256);
ck("source_audit:"+i,eq(H(I.files["cases/"+C.case_id+"/sources/"+short]),p.source)&&eq(H(I.files["cases/"+C.case_id+"/audits/"+short]),p.audit));
ck("full_endpoints:"+i,eq(p.endpoints,rec.endpoints)&&eq(p.endpoints,p.full_type.endpoints)&&Object.keys(p.full_type.full_public_types).length===p.endpoints.length);
ck("direct_imports:"+i,eq(I.files["cases/"+C.case_id+"/sources/"+short].split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),p.imports)&&p.imports.every(m=>available[m])&&eq(p.direct_dependency_pins,Object.fromEntries(p.imports.map(m=>[m,available[m]]))));
ck("three_saved_stages:"+i,p.saved_stage_records.length===3&&eq(p.saved_stage_records,I.stages.filter(s=>s.module===p.module).map(({name,...receipt})=>receipt))&&p.saved_stage_records.every(s=>s.status==="PASS"&&s.returncode===0&&s.failure===null));
for(const [j,s]of p.saved_stage_records.entries())ck("exact_stored_receipt:"+i+":"+j,!Object.hasOwn(s,"name")&&H(JSON.stringify(stable(s),null,2)+"\n").sha256===rec.stage_receipts[j].sha256&&H(JSON.stringify(stable({...s,name:rec.stage_receipts[j].name}),null,2)+"\n").sha256!==rec.stage_receipts[j].sha256);
ck("standalone_authority:"+i,p.accepted_key===null&&rec.canonical_replay_key===null&&rec.old_module_builds===0&&rec.old_module_replays===0&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
ck("context_checker:"+i,rec.dependency_context_sha256===C.dependency_context_sha256&&rec.checker.sha256===C.runtime.checker_sha256);
for(const n of Object.values(p.member_paths)){ck("member_unique:"+n,!names.has(n));names.add(n);}
endpoints+=p.endpoints.length;size+=p.source.bytes+p.audit.bytes+p.object.bytes;available[p.module]={source:pair(p.source),object:p.object};
}
ck("exact24members4endpoints",names.size===24&&C.selected_member_count===24&&endpoints===4);
ck("measured_caps",C.limits.max_object_bytes===6170680&&C.limits.max_object_bytes===Math.max(...C.providers.map(p=>p.object.bytes))&&C.limits.max_selected_total_bytes===size+15*1048576);
ck("original_context_and_cohort_complete",C.original_scope.old_module_count===114&&C.original_scope.targets.length===8&&C.original_source_packet_commit==="a29933ff421ee4ba7b4a0bf741cd5237b72789d8");
return{schema:"p196-native8-three-receiver-root-checks-v1",status:checks.every(c=>c.status==="PASS")?"PASS":"FAIL",checks_passed:checks.filter(c=>c.status==="PASS").length,checks_failed:checks.filter(c=>c.status==="FAIL").length,checks,original_requests:0,native_processes:0,accepted_proof_replays:0};
}
