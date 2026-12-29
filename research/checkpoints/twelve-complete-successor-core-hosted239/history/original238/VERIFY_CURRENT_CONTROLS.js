
function verifySource238Binding(files,base,H,metadataDelta238,peerCustody){
 const rows=[];const ck=(id,pass,evidence)=>rows.push({id,pass:!!pass,evidence});
 const delta=JSON.parse(files["EXACT_CONTROLLER_DELTA.json"]),md=JSON.parse(files["EXACT_METADATA_DELTA.json"]);
 function apply(raw,groups,reverse){for(const op of reverse?[...groups].reverse():groups){const a=reverse?op.after:op.before,b=reverse?op.before:op.after;if(raw.split(a).length-1!==op.occurrences)throw Error("occurrences "+op.id);raw=raw.split(a).join(b);}return raw;}
 ck("runner-two-groups",delta.runner_groups.length===2);ck("workflow-one-group",delta.workflow_groups.length===1&&delta.workflow_groups[0].occurrences===2);
 ck("runner-forward",apply(base["HOSTED_RUNNER.py"],delta.runner_groups,false)===files["HOSTED_RUNNER.py"]);
 ck("runner-inverse",apply(files["HOSTED_RUNNER.py"],delta.runner_groups,true)===base["HOSTED_RUNNER.py"]);
 ck("workflow-forward",apply(base["HOSTED_WORKFLOW.yml.txt"],delta.workflow_groups,false)===files["HOSTED_WORKFLOW.yml.txt"]);
 ck("workflow-inverse",apply(files["HOSTED_WORKFLOW.yml.txt"],delta.workflow_groups,true)===base["HOSTED_WORKFLOW.yml.txt"]);
 ck("runner-delta-pins",JSON.stringify(H.fingerprint(files["HOSTED_RUNNER.py"]))===JSON.stringify(delta.current_runner)&&JSON.stringify(H.fingerprint(base["HOSTED_RUNNER.py"]))===JSON.stringify(delta.baseline_runner));
 ck("workflow-delta-pins",JSON.stringify(H.fingerprint(files["HOSTED_WORKFLOW.yml.txt"]))===JSON.stringify(delta.current_workflow)&&JSON.stringify(H.fingerprint(base["HOSTED_WORKFLOW.yml.txt"]))===JSON.stringify(delta.baseline_workflow));
 ck("explicit-blocker-only-removal",delta.runner_groups[1].after==="def validate_activation(activation, script_path):\n"&&delta.runner_groups[1].before.startsWith(delta.runner_groups[1].after)&&delta.runner_groups[1].before.includes('require(False, "SOURCE238_GENUINE_SOURCE_REVIEW_UNBOUND:'));
 const t=JSON.parse(files["HOSTED_RUNNER.py"].split("\n").find(x=>x.startsWith("TARGETS = ")).slice(10))[0];
 const oldt=JSON.parse(base["HOSTED_RUNNER.py"].split("\n").find(x=>x.startsWith("TARGETS = ")).slice(10))[0];
 const allowed=["source_review_blob","source_peer_descriptor","source_peer_readback","source_peer_carrier","source_review_scope","source_review_publication_status"];
 ck("target-key-order",JSON.stringify(Object.keys(t))===JSON.stringify(Object.keys(oldt)));
 for(const k of Object.keys(t).filter(k=>!allowed.includes(k)))ck("unchanged-target-field:"+k,JSON.stringify(t[k])===JSON.stringify(oldt[k]));
 ck("source-main-exact",t.source_review_blob==="be3a6a74217aa1d2b8b4564e1936e92f74492c27");
 ck("source-descriptor-exact",t.source_peer_descriptor==="50cfe1d18b0bd19625072ab7bbf66cdf54e9b227");
 ck("source-readback-exact",t.source_peer_readback==="122fd4ec2645e145319851a167e3ac41b54b7778");
 ck("source-carrier-exact",t.source_peer_carrier==="fe6cbcd272a2851bd2c72676fcf4d0e863835714");
 const main=JSON.parse(files["reference/source238_peer/MAIN.json"]),desc=JSON.parse(files["reference/source238_peer/DESCRIPTOR.json"]);
 ck("genuine-author-separation",main.reviewer==="/root/uniform_gluing"&&main.author==="/root/cap_continuation");
 ck("genuine254-22",main.current_comparisons===254&&main.independent_assessments===22&&main.failed===0&&main.source_corrections_requested===0);
 ck("genuine-source-only",main.status==="PASS_SOURCE_ONLY_NATIVE_PENDING");
 ck("genuine-current-source",main.candidate.source.git_blob_sha1===t.source_git_sha1&&main.candidate.source.sha256===t.source_pin[1]&&main.candidate.source.bytes===t.source_pin[0]);
 ck("genuine-current-audit",main.candidate.audit.git_blob_sha1===t.audit_git_sha1&&main.candidate.audit.sha256===t.audit_pin[1]&&main.candidate.audit.bytes===t.audit_pin[0]);
 ck("genuine-full18-17",JSON.stringify(main.public_arities)==="[18,17]"&&JSON.stringify(main.literal_arities)==="[18,17]"&&main.source_queries===4&&main.audit_queries===4);
 ck("peer-main-whole-pin",H.fingerprint(files["reference/source238_peer/MAIN.json"]).git_blob_sha1===t.source_review_blob);
 ck("peer-descriptor-whole-pin",H.fingerprint(files["reference/source238_peer/DESCRIPTOR.json"]).git_blob_sha1===t.source_peer_descriptor);
 ck("peer-readback-whole-pin",H.fingerprint(files["reference/source238_peer/READBACK.json"]).git_blob_sha1===t.source_peer_readback);
 ck("peer48-whole-members",peerCustody.length===48&&peerCustody.every(x=>x.pass));
 for(const row of peerCustody)ck("peer-member-exact:"+row.path,H.fingerprint(files["reference/source238_peer/packet/"+row.path]).git_blob_sha1===row.git_blob_sha1);
 const input=JSON.parse(files["INPUT_BINDINGS.json"]),template=JSON.parse(files["ACTIVATION.TEMPLATE.json"]),authority=JSON.parse(files["CURRENT_SOURCE_AUTHORITY.json"]),scope=JSON.parse(files["PREPARATION_SCOPE.json"]),required=JSON.parse(files["CURRENT_CONTROL_REVIEW.REQUIRED.json"]);
 ck("input-target-identical",JSON.stringify(input.ordered_targets)==JSON.stringify([t]));
 ck("input-source-status",input.source_scope.genuine_source_review_bound===true&&input.source_scope.source_status==="SOURCE_ONLY_UNCOMPILED_GENUINE_REVIEW_PASS");
 ck("authority-receipt-exact",authority.genuine_peer.git_blob_sha1===t.source_review_blob&&authority.peer_descriptor.git_blob_sha1===t.source_peer_descriptor&&authority.peer_readback.git_blob_sha1===t.source_peer_readback);
 ck("authority-comparison-scope",authority.current_source_comparisons===254&&authority.proof_interface_assessments===22&&authority.source_proof_suite_repeated===0);
 ck("scope-bound",scope.genuine_source_reviewer==="/root/uniform_gluing"&&scope.whole_original17_parent_retained_by_source_authority===true&&scope.executable_source_review_blocker===false);
 ck("template-source-authority",JSON.stringify(template.current_source_authority_required)===JSON.stringify(authority)&&template.required_current_source_review_pin.git_blob_sha1===t.source_review_blob);
 ck("fresh-template-disabled",template.enabled===false&&template.activation_id===null&&template.approved_preparation_commit===null&&template.task===null&&template.current_control_review_pin===null);
 ck("fresh-input-authority-null",input.authority.task===null&&input.authority.grant===null&&input.authority.activation_id===null&&input.authority.current_control_review===null&&input.authority.operative_ledger===null);
 ck("current-control-review-required",required.current_independent_control_peer===null&&required.fresh_task===null&&required.fresh_fence===null&&required.fresh_expiry===null&&required.fresh_activation===null&&required.operative_ledger===null&&required.no_native_authority===true);
 ck("source-authority-not-native",authority.no_native_authority===true&&scope.native_authority===false);
 ck("fresh-797-guard-exact",files["HOSTED_RUNNER.py"].includes('task["agentNumber"] == 797')&&JSON.stringify(input.required_actual_actor)===JSON.stringify(JSON.parse(base["INPUT_BINDINGS.json"]).required_actual_actor));
 ck("all-counts-same",JSON.stringify(input.count_joins)===JSON.stringify({historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 for(const p of ["ACCEPTED_OBJECT_IDENTITIES_52.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","STANDARD_LIBRARY_PINS.json","PUBLIC_EVIDENCE_EXPORT.py","PARENT_CUSTODY_BINDINGS.json","ROOT_CURRENT_ACTOR_REQUIREMENT.json","CURRENT_PREPARATION_ACCOUNTING.json","BASELINE_ACTUAL_CONTROL_BINDINGS.json","QUERY_INVENTORY.json","source/OneEightLow111TwelveMiddleSuccessor.lean.txt","source/OneEightLow111TwelveMiddleSuccessorAudit.lean.txt"])ck("unchanged-complete:"+p,files[p]===base[p]);
 ck("input-accounting-unchanged",JSON.stringify(input.accounting)===JSON.stringify(JSON.parse(base["INPUT_BINDINGS.json"]).accounting));
 ck("no-invented-source-publication",authority.source_publication===null);
 ck("all-old-custody-preserved",Object.keys(base).every(p=>files[p]===base[p]||files["history/source_unbound238/"+p]===base[p]));
 ck("metadata-six-documents",md.documents.length===6);
 for(const d of md.documents){
  const observed=metadataDelta238(base[d.path],files[d.path]);
  ck("metadata-ops-exact:"+d.path,JSON.stringify(observed.operations)===JSON.stringify(d.operations));
  ck("metadata-order-exact:"+d.path,JSON.stringify(observed.order_groups)===JSON.stringify(d.order_groups));
  ck("metadata-pins:"+d.path,H.fingerprint(base[d.path]).git_blob_sha1===d.before.git_blob_sha1&&H.fingerprint(files[d.path]).git_blob_sha1===d.after.git_blob_sha1);
 }
 for(const k of ["runner","workflow","activation_template","closure_graph","exact_current_controller_delta","current_source_authority","source_peer","source_peer_descriptor","source_peer_readback","source_peer_member_index"])ck("input-dependent-pin:"+k,JSON.stringify(input.pins[k])===JSON.stringify(H.fingerprint(files[input.pin_paths[k]])));
 ck("workflow-runner-pin-twice",files["HOSTED_WORKFLOW.yml.txt"].split(H.fingerprint(files["HOSTED_RUNNER.py"]).sha256).length===3);
 ck("original-source-audit-pins",t.source_git_sha1==="e6be8d7f5f88fa546dcbdecdf31cfe88a51a8a4d"&&t.audit_git_sha1==="f4330bd39de8c0438734f7f7e5ebaada1c809dab");
 return {schema:"p196-sole238-source-binding-current-author-data-v1",current_comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,old262_suite_runs:0,source137_suite_runs:0,genuine254_suite_runs:0,native:0,provider:0,environment:0,ref_mutations:0};
}
