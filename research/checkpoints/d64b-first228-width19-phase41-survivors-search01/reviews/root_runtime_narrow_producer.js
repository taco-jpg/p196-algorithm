
const checks=[];
const c=(id,pass)=>checks.push({id,pass:!!pass});
c("peer_identity",hashes(peerBody).git_blob===input.peer.git_blob&&hashes(peerBody).sha256===input.peer.sha256&&hashes(peerBody).bytes===input.peer.bytes);
c("failed_comparison_identity",hashes(comparisonBody).git_blob===input.comparison.git_blob);
c("only_source_peer_schema_observer_failed",comparison.failed===1&&comparison.passed===231&&comparison.checks.filter(x=>!x.pass).map(x=>x.id).join(",")==="source_peer_pass");
c("empty_failure_array",Array.isArray(peer.checks_failed)&&peer.checks_failed.length===0);
c("three_source_review_flags",peer.source_review_passed===true&&peer.predicate_review_passed===true&&peer.certificate_design_review_passed===true);
c("independent_source_pass",peer.independent_review_passed===true&&peer.status==="PASS_INDEPENDENT_SOURCE_PREDICATE_AND_CERTIFICATE_DESIGN");
c("340_effective_source_checks",peer.checks_passed===340&&peer.check_accounting.effective_passes===340&&peer.check_accounting.all_original_331_obligations_covered===true);
c("no_body_or_predicate_changes",input.source_changes===0&&input.runtime_changes===0&&input.full_comparison_replays===0);
return {schema:"d64b-width19-runtime-narrow-schema-resolution-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,resolves:"source_peer_pass compared an empty failure array with numeric zero; the independent peer already represents zero failures by []",original_comparison:input.comparison,retained_original_passes:231,effective_passes:231+checks.filter(x=>x.pass).length,source_changes:0,runtime_changes:0,full_comparison_replays:0,mathematical_evaluations:0,lean_invocations:0};
