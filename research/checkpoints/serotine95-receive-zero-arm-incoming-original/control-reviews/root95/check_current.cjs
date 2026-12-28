"use strict";
module.exports=function check(I,H){
const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
const refs=Object.fromEntries(I.refs.map(r=>[r.id,r]));
const text=id=>refs[id].content,J=id=>JSON.parse(text(id));
const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
for(const r of I.refs){ck("whole input "+r.id,eq(H(r.content),pin(r))&&r.returned_git_blob===r.git_blob);ck("immutable input "+r.id,/^[0-9a-f]{40}$/.test(r.commit)&&r.path.startsWith("research/checkpoints/"));}
const B=J("binding:ACTUAL_SOURCE_BINDING.json"),L=J("binding:ACTUAL_GIT_LEAVES.json"),D=J("file:CONTROL_DELTA.json"),C=J("file:cases/run-52385031878/CASE.json"),P=J("file:RECEIVE_PLAN.json"),A=J("file:INPUT_AUTHORITY.json"),T=J("file:FULL_TYPE_INVENTORY.json"),S=J("file:STAGE_RECORD_BINDINGS.json"),R=J("authority:result_origin"),V=C.providers[0],AR=R.accepted_authority[0],K=J("binding:REVIEW_CONTRACT.json");
const receiver=text("file:receive_originals.py"),workflow=text("file:workflow_candidate.yml.txt"),validator=text("file:validate_originals.py"),stage=text("file:NativeGate.stage.py.txt");
ck("actual source commit and sole parent",I.actual_source_commit.sha===I.source_commit&&I.actual_source_commit.tree.sha===B.source_tree&&eq(I.actual_source_commit.parents.map(x=>x.sha),[B.source_parent]));
ck("actual binding sole source parent",I.actual_binding_commit.sha===I.binding_commit&&eq(I.actual_binding_commit.parents.map(x=>x.sha),[I.source_commit]));
ck("actual author final",I.actual_author_final.sha===I.author_final&&I.actual_author_final.tree.sha==="0092ea23445fb43c90b2b988bbe3e5add295002b");
ck("source binding all17 texts",Object.keys(B.whole_current_files).length===17);
for(const [name,r] of Object.entries(B.whole_current_files)){
 ck("source-bound full pin "+name,r.commit===I.source_commit&&r.path===I.source_prefix+"/"+name&&eq(pin(r),H(text("file:"+name))));
 const leaf=L.leaves[name];let tree=B.source_tree,ok=true;
 for(const edge of leaf.path_proof){const m=I.actual_trees[tree];ok=ok&&edge.tree===tree&&m?.sha===tree&&m.truncated===false&&m.tree.some(e=>eq(e,edge.entry));tree=edge.entry.sha;}
 const final=leaf.path_proof.at(-1).entry;
 ck("actual Git chain "+name,ok&&final.type==="blob"&&final.mode==="100644"&&final.sha===r.git_blob&&final.size===r.bytes);
}
for(const [sha,m] of Object.entries(I.actual_trees))ck("complete actual tree "+sha,eq(m,L.tree_metadata[sha])&&m.truncated===false);
ck("bound contract current source",K.reviewed_source_commit===I.source_commit&&K.source_tree===B.source_tree&&K.report_schema==="p196-one-bundle-zero-arm-incoming-receiver-control-review-v1");
ck("bound contract two distinct non-authors",K.author==="Serotine134 /root/verification_access"&&K.two_distinct_non_author_reviewers_required===true);
for(const [role,name] of [["receiver","receive_originals.py"],["validator","validate_originals.py"],["workflow","workflow_candidate.yml.txt"],["prepared_plan","RECEIVE_PLAN.json"]])ck("bound "+role+" pin",eq(B[role],H(text("file:"+name))));
function frames(before,after,rows,label){let q=before;for(const f of rows){const count=q.split(f.before).length-1;ck(label+" frame "+f.id,count===f.count);q=q.split(f.before).join(f.after);}ck(label+" complete forward",q===after);q=after;for(const f of [...rows].reverse()){ck(label+" inverse count "+f.id,q.split(f.after).length-1===f.count);q=q.split(f.after).join(f.before);}ck(label+" complete inverse",q===before);}
frames(text("baseline:receive_originals.py"),receiver,D.receiver_frames,"receiver");
frames(text("baseline:workflow_candidate.yml.txt"),workflow,D.workflow_frames,"workflow");
ck("13 receiver and2 workflow frames",D.receiver_frames.length===13&&D.workflow_frames.length===2);
ck("literal validator14690",validator===text("baseline:validate_originals.py")&&H(validator).bytes===14690);
ck("literal stage5290",stage===text("baseline:NativeGate.stage.py.txt")&&H(stage).bytes===5290);
function blocks(s){const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm)];return Object.fromEntries(m.map((r,i)=>[r[1],s.slice(r.index,i+1<m.length?m[i+1].index:s.indexOf('if __name__',r.index)).trimEnd()+"\n"]));}
const oldBlocks=blocks(text("baseline:receive_originals.py")),newBlocks=blocks(receiver);
for(const row of D.callable_bindings)ck("callable pin "+row.name,eq(H(oldBlocks[row.name]),row.before)&&eq(H(newBlocks[row.name]),row.after)&&(oldBlocks[row.name]===newBlocks[row.name])===row.literal);
ck("22of26 callable blocks literal",D.callable_bindings.length===26&&D.callable_bindings.filter(x=>x.literal).length===22);
for(const q of D.baseline_controls){const r=J(q.id);ck("reused baseline control "+q.id,r.schema===q.schema&&r.status==="PASS"&&r.source_commit===D.baseline.source_commit&&r.checks_failed===0&&r.checks_passed===q.checks_passed&&eq(H(text(q.id)),q.pin));}
ck("current one group one provider five endpoints",P.group_count===1&&P.selected_module_count===1&&P.full_endpoint_count===5&&C.providers.length===1&&V.endpoints.length===5&&eq(P.module_order,[V.module]));
ck("selected10 members",P.selected_member_count===10&&C.selected_member_count===10&&Object.keys(V.member_paths).length===7&&Object.keys(C.shared_member_paths).length===3);
ck("exact accepted module",V.module==="P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions"&&V.original_target_index===1);
ck("full partial result preserved",R.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&R.transcript_valid===true&&R.checks_passed===248&&R.checks_failed===0&&R.accepted_module_count===1&&R.accepted_endpoint_count===5&&R.native_stage_count===4);
ck("original8/21/24 over132",eq(R.fixed_counts,{modules:8,endpoints:21,native_stages:24,retained_providers:132,prospective_modules:140}));
ck("partial partition exact",eq(C.original_partition,R.partition)&&R.partition.accepted.length===1&&R.partition.failed.length===1&&R.partition.unattempted.length===6&&R.partition.incomplete_unaccepted.length===0&&!C.full_cohort_acceptance_present&&!R.full_cohort_native_acceptance);
ck("complete accepted authority exact",eq(A.accepted_authority,R.accepted_authority)&&eq(V.accepted_record,AR.accepted_record)&&eq(C.original_accepted_records,[AR.accepted_record]));
ck("saved result immutable origin",eq(pin(A.result_origin),H(text("authority:result_origin")))&&A.result_origin.commit==="085b43dd7c4436555d5b65d8e9bfa8282f219625");
ck("same source/audit origins",eq(V.source_authority,AR.source_origin)&&eq(V.audit_authority,AR.audit_origin));
ck("source and audit whole pins",eq(H(text("file:cases/run-52385031878/sources/ZeroArmIncomingObstructions.lean.txt")),V.source)&&eq(H(text("file:cases/run-52385031878/audits/ZeroArmIncomingObstructions.lean.txt")),V.audit));
ck("native source packet",C.original_source_packet_commit===AR.source_packet_commit&&AR.source_packet_commit==="b6f003fd882dafd709f38e792815b65e7bc9beeb");
ck("all132 old object pins literal",Object.keys(C.expected_old_objects).length===132&&eq(C.expected_old_objects,R.complete_expected_old_objects)&&eq(C.expected_old_objects,A.expected_old_objects)&&C.original_old_module_count===132);
ck("one selected complete type inventory",T.new_module_count===1&&T.new_endpoint_count===5&&T.modules.length===1&&eq(V.full_type,AR.full_type_inventory)&&eq(T.modules[0],V.full_type));
const G=J("acceptedGenuine");
ck("native accepted genuine exact identity",G.reviewed_commit===V.source_authority.commit&&G.checks_failed===0&&eq(H(text("acceptedGenuine")),pin(AR.source_review)));
for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){ck("complete accepted API "+k,eq(V.full_type[k],G[k]));}
for(const ep of V.endpoints){ck("all standard axioms "+ep,eq(V.accepted_record.observed_axioms[ep],AR.accepted_record.observed_axioms[ep])&&V.accepted_record.observed_axioms[ep].every(a=>["Classical.choice","Quot.sound","propext"].includes(a)));ck("whole caller arity "+ep,V.full_type.argument_order[ep].length===V.full_type.explicit_argument_counts[ep]);}
ck("two literal direct dependencies",eq(V.imports,AR.imports)&&V.imports.length===2&&eq(Object.keys(V.direct_dependency_pins).sort(),V.imports.slice().sort()));
for(const dep of V.imports){ck("dependency object "+dep,eq(V.direct_dependency_pins[dep].object,C.expected_old_objects[dep])&&eq(V.direct_dependency_pins[dep].object,V.saved_stage_records[0].direct_dependency_bindings[dep]));}
ck("exact accepted object1370544",eq(V.object,AR.object)&&V.object.bytes===1370544&&V.object.sha256==="988ebf0efa866bf4b5ea5918a54901139142c9c0cdb68eba4aa6a044d7a36148");
ck("three original records exact",V.saved_stage_records.length===3&&eq(V.saved_stage_records,AR.original_stage_records.map(({name,...record})=>record))&&eq(S.accepted_receipts,AR.accepted_record.stage_receipts)&&eq(S.bindings,AR.original_stage_record_bindings));
let known=V.source.bytes+V.audit.bytes+V.object.bytes;
const pythonJSON=o=>JSON.stringify(sort(o),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";
for(let i=0;i<3;i++){const r=V.saved_stage_records[i],raw={...r},recordName=AR.original_stage_records[i].name;delete raw.name;const hp=H(pythonJSON(raw));known+=hp.bytes;ck("serialized original receipt "+recordName,eq(hp,pin(S.serialized_record_pins[i]))&&hp.sha256===V.accepted_record.stage_receipts[i].sha256);ck("original PASS and all8 source/object maps "+recordName,r.status==="PASS"&&r.returncode===0&&!r.timed_out&&!r.interrupted&&!r.warning_seen&&Object.keys(r.source_hashes_before).length===8&&Object.keys(r.source_hashes_after).length===8&&Object.keys(r.object_hashes_before).length===8&&Object.keys(r.object_hashes_after).length===8);}
const acceptedSerialized=H(pythonJSON(V.accepted_record));known+=acceptedSerialized.bytes;
ck("accepted record exact serialization",eq(acceptedSerialized,pin(S.serialized_accepted_record_pins[0])));
ck("only selected object in receipt maps",V.saved_stage_records.every(r=>Object.entries(r.object_hashes_after).every(([k,v])=>k===V.module?eq(v,V.object):v===null)));
ck("known selected1406553",known===1406553&&known===A.caps.known_selected_bytes);
ck("selected conservative cap4552281",C.limits.max_selected_total_bytes===known+3*1048576&&C.limits.max_selected_total_bytes===4552281&&C.limits.max_object_bytes===V.object.bytes);
ck("exact archive size caps",C.limits.max_zip_bytes===9489453&&C.limits.max_tar_gzip_bytes===9512761&&C.limits.max_zip_uncompressed_bytes===9512761&&C.limits.max_total_uncompressed_bytes===134217728);
const artifact=I.root_artifact_metadata.artifacts.find(x=>x.id===18086283657);
ck("Root actual artifact metadata",artifact&&!artifact.expired&&artifact.size_in_bytes===C.original.zip_bytes&&artifact.digest==="sha256:"+C.original.zip_sha256&&artifact.name===C.original.artifact_name&&artifact.workflow_run.head_sha===C.original.head&&artifact.workflow_run.id===C.original.run_id);
for(const k of Object.keys(A.selected_artifact))ck("selected artifact field "+k,eq(A.selected_artifact[k],artifact[k]));
ck("exact run/job/head/attempt",eq(R.identity,A.native_identity)&&R.identity.run_id===52385031878&&R.identity.job_id===162034972129&&R.identity.run_attempt===1&&R.identity.head==="fb0d1032fd36c98a97b3249d1eac51343a604981");
const meta=J("authority:original_metadata_origin"),inv=J("authority:invocation_origin");
ck("raw completed failed native",meta.run.id===R.identity.run_id&&meta.run.head_sha===R.identity.head&&meta.run.event==="push"&&meta.run.status==="completed"&&meta.run.conclusion==="failure"&&meta.job.id===R.identity.job_id&&meta.job.status==="completed"&&meta.job.conclusion==="failure");
ck("closed original and parser",inv.original_requests===1&&inv.parser_invocations===1&&inv.original_latch==="CLOSED"&&inv.parser_latch==="CLOSED"&&C.original_terminal_latch==="CLOSED_SPENT1"&&C.saved_parser_latch==="CLOSED_SPENT1"&&I.closed_latches.original&&I.closed_latches.parser);
ck("archive unrequested at review",I.closed_latches.archive_requested===false&&C.archive_latch.owner==="Root95"&&C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1);
ck("original scope complete and current",eq(C.original_scope,J("file:cases/run-52385031878/ORIGINAL_SCOPE.json"))&&eq(H(text("file:cases/run-52385031878/ORIGINAL_SCOPE.json")),C.original_scope_pin)&&C.original_scope.source_commit===AR.source_packet_commit&&C.original_scope.targets.length===8&&eq(C.original_scope.targets[0].endpoints,V.endpoints));
ck("prepared inactive six null bindings",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
for(const [name,p] of Object.entries(P.input_pins))ck("prepared input "+name,eq(H(text("file:"+name)),p));
ck("source author explicitly excluded",receiver.includes('report["reviewer"] != "Serotine134 /root/verification_access"')&&receiver.includes('require(len(reviewers) == 2'));
ck("only six activation fields",receiver.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
ck("literal per-provider receipt formulas",receiver.split('"original_stage_receipts": 3 * len(verified)').length-1===2&&receiver.includes('"original_stage_receipts": 3,\n        "received_original_requests": 1'));
ck("persist latch before sole archive transfer",receiver.indexOf('record_state()\n    archive_path = work / "ORIGINAL_ARTIFACT.zip"')<receiver.indexOf('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True)'));
ck("only current original IDs",receiver.includes("ORIGINAL_IDS = ((52385031878, 18086283657),)"));
ck("one-shot limits",P.original_download_limit===1&&P.per_original_download_limit===1&&!P.automatic_retry&&receiver.includes('require(STATE["original_download_requests"] <= 1'));
ck("no reference publication",P.forbidden_ref_mutation===true&&eq(P.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&!/git\/refs|git\/matching-refs/.test(receiver));
ck("two git-only subprocess sites",(receiver.match(/subprocess\.check_output\(/g)||[]).length===2&&receiver.includes('["git", "show"')&&receiver.includes('["git", "rev-parse", "HEAD"]')&&!/subprocess\.(run|Popen|call)\(/.test(receiver));
ck("no transcript or parser endpoint",!receiver.includes("/logs")&&!receiver.includes("PARSER_INPUT")&&!receiver.includes("validateOriginalTranscript"));
ck("authenticated API anonymous signed destination",receiver.includes('"Authorization": "Bearer " + TOKEN')&&receiver.includes('anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})'));
ck("bounded regular archive extraction",receiver.includes("not item.issparse() and not item.linkname")&&receiver.includes('require(set(members) == set(wanted)')&&receiver.includes('No fallback/retry.')&&receiver.includes('partial bytes retained'));
ck("failure evidence retained",receiver.includes('FAILED_NO_AUTOMATIC_RETRY')&&receiver.includes('CLOSED_BYTES_VERIFIED_MEMBERS_REJECTED')&&workflow.includes("if: always()"));
ck("workflow constrained current branch",workflow.includes("branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("persist-credentials: false")&&workflow.includes("timeout-minutes: 12"));
ck("workflow standard token and bounded data process",workflow.includes('GITHUB_TOKEN: \${{ github.token }}')&&workflow.includes("ulimit -v 1048576")&&workflow.includes("ulimit -t 180")&&workflow.includes("timeout --signal=TERM --kill-after=10s 600 python3"));
const author=J("author:AUTHOR_REPORT.json"),corr=J("author:CHECKER_CORRECTIONS.json"),receipt=J("author:PUBLICATION_READBACK.json");
ck("author current source and binding",author.source_commit===I.source_commit&&author.binding_commit===I.binding_commit&&author.current_source_checks.failed===0&&author.current_binding_checks.failed===0&&author.returned_reproduction.checks_passed===499&&author.returned_reproduction.checks_failed===0);
ck("author observer correction separately disclosed",corr.candidate_changed===false&&corr.initial.checks_failed===5&&corr.current.checks_failed===0&&author.source_corrections===0);
ck("author receipt unchanged source",receipt.source_commit===I.source_commit&&receipt.binding_commit===I.binding_commit&&receipt.source_changes_after_core===0);
return {schema:"p196-root95-zero-arm-incoming-current-control-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,reference_count:I.refs.length,reference_bytes:I.refs.reduce((n,r)=>n+r.bytes,0),scope:{groups:1,providers:1,endpoints:5,members:10,receipts:3,historical_context:132},execution_boundary:"Static current derivative, exact current ordinary data and actual Git identity; no original/parser/archive/native/old-suite invocation."};
};
