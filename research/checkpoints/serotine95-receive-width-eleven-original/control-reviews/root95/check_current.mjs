export function check(T,I,H){
 const C=[],c=(name,ok)=>C.push({name,ok:Boolean(ok)}),sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),J=k=>JSON.parse(T[k]);
 const R=T["receive_originals.py"],V=T["validate_originals.py"],W=T["workflow_candidate.yml.txt"],P=J("RECEIVE_PLAN.json"),K=J("cases/run-52189351223/CASE.json"),B=J("BASELINE_BINDINGS.json"),D=J("CONTROL_DELTA.json"),F=J("FUNCTION_BINDINGS.json"),A=J("accepted"),N=J("result"),S=J("static"),Q=J("REVIEW_CONTRACT.json"),U=J("INPUT_AUTHORITY.json"),p=K.providers[0];
 for(const ref of I.references)c("whole-reference:"+ref.key,eq(H(T[ref.key]),{bytes:ref.bytes,sha256:ref.sha256,git_blob:ref.git_blob}));
 for(const [role,cur,before] of [["receiver",R,T["before/receive_originals.py"]],["workflow",W,T["before/workflow_candidate.yml.txt"]]]){
  let forward=before;
  for(const f of D[role].frames){c(role+":frame-count:"+f.id,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}
  c(role+":whole-forward-frame",forward===cur);
  let inverse=cur;for(const f of D[role].frames.slice().reverse())inverse=inverse.split(f.after).join(f.before);
  c(role+":whole-inverse-frame",inverse===before);
  c(role+":before-pin",eq(H(before),D[role].before));c(role+":after-pin",eq(H(cur),D[role].after));
 }
 c("whole-validator-literal",V===T["before/validate_originals.py"]&&eq(H(V),D.validator.before)&&eq(H(V),D.validator.after));
 const blocks=t=>{const a=[...t.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],t.slice(m.index,a[i+1]?.index??t.length)]));};
 const oldBlocks=blocks(T["before/receive_originals.py"]),newBlocks=blocks(R),vb=blocks(V);
 c("exact-26-receiver-functions",Object.keys(newBlocks).length===26&&Object.keys(oldBlocks).length===26);
 for(const row of F.receiver_blocks)c("receiver-block:"+row.name,eq(H(oldBlocks[row.name]),row.before)&&eq(H(newBlocks[row.name]),row.after)&&(oldBlocks[row.name]===newBlocks[row.name])===row.literal);
 for(const row of F.validator_blocks)c("validator-block:"+row.name,eq(H(vb[row.name]),row.pin));
 c("only-four-changed-functions",eq(F.changed_receiver_blocks,["review_gate","publish_group","publish_batch","main"])&&F.unchanged_receiver_blocks.length===22);
 c("native-stage-literal-not-executed",T.producer.includes(T["NativeGate.stage.py.txt"])&&eq(H(T["NativeGate.stage.py.txt"]),B.native_stage_literal));
 c("prepared-unarmed",P.status==="PREPARED_DATA_ONLY_UNARMED"&&P.activation_base===null&&P.reviewed_source_commit===null);
 c("one-group-one-module-two-types-ten-members",P.group_count===1&&P.selected_module_count===1&&P.full_endpoint_count===2&&P.selected_member_count===10&&K.providers.length===1&&K.selected_member_count===10);
 c("only-accepted-W11",eq(P.module_order,[A.accepted.module])&&p.module===A.accepted.module&&p.original_target_index===1);
 c("exact-original-identity",K.original.run_id===52189351223&&K.original.job_id===161385140727&&K.original.run_attempt===1&&K.original.head==="d8b8e592a2d18cd0697b5219a9942d2cf2e707f1");
 c("exact-artifact-metadata",K.original.artifact_id===A.retention_artifact.id&&K.original.artifact_name===A.retention_artifact.name&&K.original.zip_bytes===A.retention_artifact.size_in_bytes&&"sha256:"+K.original.zip_sha256===A.retention_artifact.digest);
 c("exact-inner-tar-pin",K.original.tar_bytes===8344740&&K.original.tar_sha256==="d4b64a658a0777f9807e665a5bca0a27a19eacaf462bd7ad6361ba809d76df34"&&eq(U.bundle_transport_receipt,{bytes:K.original.tar_bytes,sha256:K.original.tar_sha256,mode:"standalone"}));
 c("original-and-parser-closed",K.original_terminal_latch==="CLOSED_SPENT1"&&K.saved_parser_latch==="CLOSED_SPENT1"&&S.original_and_parser_closed===true);
 c("Root-payload-unrequested-zero",K.archive_latch.owner==="Root95"&&K.archive_latch.state==="UNREQUESTED0"&&K.archive_latch.requests===0&&K.archive_latch.maximum_requests===1);
 c("complete-frozen-scope-bytes",T["cases/run-52189351223/ORIGINAL_SCOPE.json"]===T.frozenScope&&eq(K.original_scope,J("cases/run-52189351223/ORIGINAL_SCOPE.json"))&&eq(H(T.frozenScope),K.original_scope_pin));
 c("full-original-partition",eq(K.original_partition,N.partition)&&K.original_partition.accepted.length===1&&K.original_partition.failed.length===1&&K.original_partition.unattempted.length===5);
 c("all117-original-objects",K.original_old_module_count===117&&Object.keys(K.expected_old_objects).length===117&&eq(K.expected_old_objects,S.expectedOldObjects));
 c("whole-accepted-record",eq(p.accepted_record,A.accepted)&&eq(N.accepted,[A.accepted]));
 c("object312672-exact",eq(p.object,A.accepted.object)&&p.object.bytes===312672);
 c("source-audit-identity",p.source.sha256===A.accepted.source_sha256&&p.source.bytes===A.accepted.source_bytes&&eq(H(T["cases/run-52189351223/sources/Actual196WidthElevenProfile.lean.txt"]),p.source)&&eq(H(T["cases/run-52189351223/audits/Actual196WidthElevenProfile.lean.txt"]),p.audit));
 c("original-source-audit-authority",U.source_origin.commit==="cdab7505376c38aaf40eb62ee4570618c7e956de"&&U.audit_origin.commit==="0deb5686023c895e8702182f240da76c662602a9");
 for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])c("both-complete-types:"+field,eq(p.full_type[field],A[field]));
 c("exact-callers3and5",eq(Object.values(p.full_type.explicit_argument_counts),[3,5])||eq(Object.values(p.full_type.explicit_argument_counts),[5,3]));
 c("source-checker-context-preserved",K.original_source_packet_commit===A.source_core&&K.dependency_context_sha256===A.accepted.dependency_context_sha256&&K.runtime.checker_sha256===S.expectedCheckerSha256);
 c("exact-three-stages",p.saved_stage_records.length===3);
 for(let i=0;i<3;i++){
  const original=N.stages[i],saved=p.saved_stage_records[i],without={...original};delete without.name;
  c("stage-complete-minus-only-name:"+i,eq(saved,without)&&saved.status==="PASS");
  const serialized=JSON.stringify(sort(saved),null,2)+"\n";
  c("stage-serialized-receipt-pin:"+i,H(serialized).sha256===p.accepted_record.stage_receipts[i].sha256);
  c("stage-object-invariant:"+i,eq(saved.object_hashes_after[p.module],p.object)&&(i===0||eq(saved.object_hashes_before[p.module],p.object)));
 }
 const members=[...Object.values(K.shared_member_paths),...Object.values(p.member_paths)];
 c("ten-unique-exact-members",members.length===10&&new Set(members).size===10&&Object.keys(p.member_paths).length===7&&Object.keys(K.shared_member_paths).length===3);
 c("safe-relative-member-paths",members.every(x=>!x.startsWith("/")&&!x.split("/").includes("..")));
 c("bounded-zip-tar-object",K.limits.max_zip_bytes===K.original.zip_bytes&&K.limits.max_tar_gzip_bytes===K.original.tar_bytes&&K.limits.max_object_bytes===p.object.bytes&&K.limits.max_total_uncompressed_bytes===134217728);
 for(const [key,pin] of Object.entries(P.input_pins))c("prepared-input:"+key,eq(H(T[key]),pin));
 c("two-current-non-author-controls",Q.two_distinct_non_author_reviewers_required===true&&R.includes('report["reviewer"] != "native117_retry /root/native117_retry"')&&R.includes('require(len(reviewers) == 2'));
 c("six-activation-fields",R.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 c("literal-one-request-transport",newBlocks.receive===oldBlocks.receive&&newBlocks.api===oldBlocks.api&&newBlocks.verify_original_metadata===oldBlocks.verify_original_metadata);
 c("one-shot-zero-native-no-ref",P.original_download_limit===1&&P.per_original_download_limit===1&&P.automatic_retry===false&&P.native_processes===0&&P.accepted_proof_replays===0&&P.forbidden_ref_mutation===true&&eq(P.allowed_api_mutations,["git/blobs","git/trees","git/commits"]));
 c("workflow-resource-limits",W.includes("timeout-minutes: 12")&&W.includes("ulimit -v 1048576")&&W.includes("ulimit -t 180")&&W.includes("timeout --signal=TERM --kill-after=10s 600"));
 c("workflow-pinned-by-plan",eq(H(W),P.workflow_pin)&&eq(H(R),Q.receiver_pin)&&eq(H(V),Q.validator_pin)&&eq(H(W),Q.workflow_pin)&&eq(H(T["RECEIVE_PLAN.json"]),Q.prepared_plan_pin));
 c("immutable-group-descriptor",newBlocks.publish_group.includes('"schema": "p196-verified-original-modules-receiving-v2"')&&newBlocks.publish_group.includes('"historical_context_provider_count": case["original_old_module_count"]'));
 return {schema:"p196-root-width-eleven-receiver-current-checks-v1",checks:C,checks_passed:C.filter(x=>x.ok).length,checks_failed:C.filter(x=>!x.ok).length,native_processes:0,artifact_requests:0,original_terminal_requests:0,formal_parser_invocations:0};
}
