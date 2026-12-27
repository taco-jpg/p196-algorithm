function reviewGuard4FinalAuthorBindings(E,H){
"use strict";
const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),same=(a,b)=>eq(p(a),p(b)),check=(id,pass)=>rows.push({id,pass:!!pass});
const a=E.handoff.value,c=E.candidate_comparison,s=E.stage_comparison;
for(const [k,f]of Object.entries(E.files))check("whole_file."+k,same(H.pin(f.text),f.pin)&&f.remote_full_readback===true);
check("candidate.exact",a.candidate===c.candidate&&a.tree===c.candidate_tree&&a.sole_parent===c.sole_parent);
check("stage.exact",a.source_stage.commit===s.stage_commit&&a.source_stage.tree===s.stage_tree&&a.source_stage.sole_parent===s.sole_parent);
check("ready.exact",a.expected_ready_tree===c.expected_ready_tree&&eq(a.exact_activation_paths,E.ready_projection.value.exact_changed_paths));
for(const [field,pin]of Object.entries(E.expected_links))check("handoff.link."+field,same(a[field],pin));
check("author.index41",E.index.value.files.length===41&&new Set(E.index.value.files.map(x=>x.name)).size===41);
for(const r of E.index.value.files)check("author.record."+r.name,same(E.known_pins[r.git_blob],r));
check("author.540_pass",E.author_comparison.value.passed===540&&E.author_comparison.value.failed===0&&E.author_comparison.value.checks.length===540&&E.author_comparison.value.checks.every(x=>x.pass));
check("actual_receipt.complete_commit_equal",eq(E.actual_receipt.value.actual_commit,E.actual_commit.value)&&same(E.actual_receipt.value.response_pin,E.actual_commit.pin));
check("actual_receipt.boundaries",E.actual_receipt.value.commit===c.candidate&&E.actual_receipt.value.tree===c.candidate_tree&&E.actual_receipt.value.sole_parent===c.sole_parent&&E.actual_receipt.value.owned_leaves===215&&E.actual_receipt.value.owned_tree_count===48);
check("readbacks.count_bytes",E.full_reads.value.count===10&&E.full_reads.value.readbacks.length===10&&E.full_reads.value.total_bytes===c.full_committed_bytes&&E.full_reads.value.commit===c.candidate);
for(const r of E.full_reads.value.readbacks){const own=E.committed.find(x=>x.path===r.path);check("readbacks.independently_equal."+r.path,!!own&&same(r.pin,own.pin)&&r.complete===true);}
check("author.same_scope",eq(a.scope,c.scope)&&a.required_cases===35);
check("author.delta_counts",a.counts.owned_leaves===215&&a.counts.owned_additions===48&&a.counts.owned_modifications===1&&a.counts.owned_preserved===166&&a.counts.owned_deletions===0&&a.counts.workflow_modifications===1);
check("author.inert",a.ready===false&&a.activation_created===false&&a.ref_actions===0&&a.native_invocations===0);
check("unchanged_candidate_peer",c.status==="PASS"&&c.checks===2609&&c.failed===0&&s.status==="PASS"&&s.checks===1284&&s.failed===0);
return {schema:"p196.guard4.independent_final_author_bindings.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,failed:rows.filter(x=>!x.pass).length,candidate:c.candidate,author_handoff:E.handoff.pin,author_index:E.index.pin,whole_boundary_checks_reused:3893,physical_or_native_calls:0,rows};
}
