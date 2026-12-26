function checkRepairEvidence(I,U){
"use strict";
const checks=[],C=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",evidence});
const H=s=>{const q=U.pin(s);return{bytes:q.bytes,sha256:q.sha256,git_blob:q.git_blob_sha1};};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinok=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
const J=n=>JSON.parse(I.documents[n].content),cur=I.source_inputs.source,au=I.source_inputs.audit,old=I.source_inputs.baseline.source,oldau=I.source_inputs.baseline.audit,api=I.source_result.api;
const d=J("REPAIR_DELTA.json"),ab=J("API_BINDINGS.json"),ai=J("AUTHOR_INPUTS.json"),fi=J("FAILURE_INPUTS.json"),fp=J("FAILURE_AND_PROVENANCE.json"),cp=J("CHECKPOINT.json"),receipt=J("PUBLICATION_READBACK.json");
const m=I.metadata;
for(const [n,r] of Object.entries(I.documents)){
 C("document_hash:"+n,pinok(r.content,r.pin)&&r.reported_git===r.pin.git_blob,r.pin);
 const e=n.startsWith("utilities/")?m.utilities_tree.tree.find(x=>x.path===n.slice(10)):m.author_final_directory.find(x=>x.path===r.path);
 C("document_current_path:"+n,!!e&&e.sha===r.pin.git_blob&&e.size===r.pin.bytes,{path:r.path,sha:e?.sha});
 if(n!=="PUBLICATION_READBACK.json"&&!n.startsWith("utilities/")){
  const b=m.author_docs_directory.find(x=>x.path===r.path);
  C("document_unchanged_to_final:"+n,!!b&&b.sha===e.sha&&b.size===e.size,{docs:I.identity.docs,final:I.identity.final});
 }
}
C("document_file_count",Object.keys(I.documents).length===19,19);
C("utility_tree_bound",m.author_final_directory.find(x=>x.name==="utilities")?.sha===m.utilities_tree.sha,m.utilities_tree.sha);
C("source_subtree_unchanged_to_final",m.author_docs_directory.find(x=>x.name==="sources")?.sha===m.author_final_directory.find(x=>x.name==="sources")?.sha,m.author_final_directory.find(x=>x.name==="sources")?.sha);
C("pair_parent",same(m.pair.parents.map(x=>x.sha),[old.commit]),m.pair.parents.map(x=>x.sha));
C("docs_source_parent",m.docs.parents[0].sha===I.identity.pair,m.docs.parents.map(x=>x.sha));
C("docs_failure_and_prior_review_ancestry",m.docs.parents.some(x=>x.sha===fi.evidence_commit)&&m.docs.parents.some(x=>x.sha===I.source_inputs.baseline.peer.commit),m.docs.parents.map(x=>x.sha));
C("final_receipt_parent",same(m.final.parents.map(x=>x.sha),[I.identity.docs]),m.final.parents.map(x=>x.sha));
C("current_commit_metadata",m.pair.sha===I.identity.pair&&m.docs.sha===I.identity.docs&&m.final.sha===I.identity.final,{pair:m.pair.sha,docs:m.docs.sha,final:m.final.sha});
C("receipt_exact_pair",receipt.source_pair.commit===I.identity.pair&&receipt.documentation.commit===I.identity.docs,{pair:receipt.source_pair.commit,docs:receipt.documentation.commit});
C("receipt_only_final_contract",receipt.final_child_contract.expected_parent===I.identity.docs&&receipt.final_child_contract.only_added_path===I.documents["PUBLICATION_READBACK.json"].path,receipt.final_child_contract);
C("complete_source_frames",d.exact_source_before===old.content&&d.exact_source_forward===cur.content,{before:H(d.exact_source_before),after:H(d.exact_source_forward)});
C("complete_changed_private_frames",d.complete_before_private===I.source_result.exact_delta.complete_before&&d.complete_after_private===I.source_result.exact_delta.complete_after,{before:H(d.complete_before_private),after:H(d.complete_after_private)});
let forward=old.content,inverse=cur.content;
C("four_frames",d.frames.length===4,d.frames.length);
for(const f of d.frames){
 C("unique_forward_frame:"+f.id,forward.split(f.before).length===2,{original_start:f.original_start_line,original_end:f.original_end_line});
 forward=forward.replace(f.before,f.after);
 C("frame_one_deleted_decide:"+f.id,f.before.replace(f.deleted_line.content+"\n","")===f.after&&/^\s+decide$/.test(f.deleted_line.content),f.deleted_line);
}
for(const f of [...d.frames].reverse()){C("unique_inverse_frame:"+f.id,inverse.split(f.after).length===2,f.id);inverse=inverse.replace(f.after,f.before);}
C("complete_forward_inverse",forward===cur.content&&inverse===old.content,{source_delta:cur.pin.bytes-old.pin.bytes});
C("author_source_inputs_exact",ai.baseline_source.content===old.content&&ai.baseline_audit.content===oldau.content&&ai.current_source.content===cur.content&&ai.current_audit.content===au.content,"All four complete source texts");
C("author_baseline_peer_exact",ai.baseline_peer.content===I.source_inputs.baseline.peer.content,I.source_inputs.baseline.peer.pin);
C("current_API_pair",ab.source_commit===I.identity.pair&&ab.audit_commit===I.identity.pair&&ab.source.commit===I.identity.pair&&ab.audit.commit===I.identity.pair,I.identity.pair);
C("current_API_pins",pinok(cur.content,ab.source)&&pinok(au.content,ab.audit),{source:ab.source,audit:ab.audit});
for(const n of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","direct_imports"])C("current_API:"+n,same(ab[n],api[n]),n);
C("current_API_flags",ab.full_expanded_audit_matches_public_type_byte_for_byte===true&&ab.raw_public_and_audit_byte_identical===true&&ab.entire_public_declaration_unchanged===true&&ab.native_acceptance===false&&ab.lean_parse_verified===false,"Exact static interface; runtime pending");
const ar=J("AUTHOR_CHECKS.json"),fr=J("FAILURE_BINDING_CHECKS.json");
C("author_result_attribution",ar.checks_passed===79&&ar.checks_failed===0&&ar.checks.length===79&&ar.checks.every(x=>x.passed)&&fr.checks_passed===33&&fr.checks_failed===0&&fr.checks.length===33&&fr.checks.every(x=>x.passed),{source:79,failure:33,executed_by_reviewer:false});
C("author_no_native_claim",ar.native_acceptance===false&&ar.lean_parser_execution===false&&fr.current_native_acceptance===false&&fr.original_endpoint_reads===0&&fr.original_parser_rerun===false,"Author results are attributed, not rerun");
for(const [name,r] of Object.entries(I.failure)){
 C("saved_failure_hash:"+name,pinok(r.content,r.pin)&&r.reported_git===r.pin.git_blob,r.pin);
 const e=m.failure_directory.find(x=>x.path===r.path);
 C("saved_failure_path:"+name,!!e&&e.sha===r.pin.git_blob&&e.size===r.pin.bytes,{commit:r.commit,path:r.path});
 const embedded=fi.files.find(x=>x.path===r.path);
 C("author_failure_text_matches_actual_inactive_base:"+name,!!embedded&&embedded.content===r.content&&pinok(embedded.content,r.pin),{author_commit:embedded?.commit,actual_inactive_commit:r.commit});
}
const result=JSON.parse(I.failure.result.content),stage=result.stages[0];
C("saved_run_identity",same(result.identity,{head:"94184bec07439731de23d2394e1cc76213dd6d04",run_id:52015548580,job_id:160827629058,run_attempt:1}),result.identity);
C("saved_parser_attribution",result.checks_passed===75&&result.checks_failed===0&&result.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE", {passed:result.checks_passed,failed:result.checks_failed,status:result.status,rerun:false});
C("zero_acceptance",result.accepted.length===0&&result.accepted_module_count===0&&result.accepted_endpoint_count===0&&result.full_cohort_native_acceptance===false,result.partition);
C("failed_first_only",same(result.partition.failed,[api.module])&&result.partition.accepted.length===0&&result.partition.incomplete_unaccepted.length===0&&same(result.failed_stages,["01-compile"]),result.partition);
C("two_later_unattempted",same(result.partition.unattempted,["P196.Actual196NongrowthAdjacency.NineFourteenZeroObstruction","P196.Actual196NongrowthAdjacency.TenFourFiveNonzeroGrowingIncomingProfile"]),result.partition.unattempted);
C("exact_failed_stage",result.stages.length===1&&stage.name==="01-compile"&&stage.kind==="compile"&&stage.module===api.module&&stage.status==="FAILED"&&stage.returncode===1&&!stage.timed_out&&!stage.interrupted&&!stage.warning_seen,{name:stage.name,status:stage.status,returncode:stage.returncode});
C("strict_flags_retained",["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"].every(x=>stage.command.includes(x)),stage.command);
C("failed_source_is_actual_baseline",stage.source_hashes_before[api.module]===old.pin.sha256&&stage.source_hashes_after[api.module]===old.pin.sha256,old.pin);
C("all_selected_sources_unchanged_at_failure",same(stage.source_hashes_before,stage.source_hashes_after),stage.source_hashes_after);
C("no_current_objects",Object.values(stage.object_hashes_before).every(x=>x===null)&&Object.values(stage.object_hashes_after).every(x=>x===null),stage.object_hashes_after);
const diagnostic=result.failed_stage_axiom_diagnostics[0];
C("sorryAx_rejected",diagnostic.accepted===false&&diagnostic.contains_unapproved_axioms===true&&diagnostic.observed_axioms[api.endpoints[0]].includes("sorryAx"),diagnostic);
const matches=[...I.failure.errors.content.matchAll(/TenFourFiveAffineIncomingProfile\.lean:(\d+):(\d+): error: no goals to be solved/g)];
C("four_exact_measured_locations",same(matches.map(x=>[+x[1],+x[2]]),[[234,4],[249,6],[254,6],[259,6]]),matches.map(x=>[+x[1],+x[2]]));
const oldlines=old.content.split("\n");
for(const x of matches)C("measured_line_is_removed_decide:"+x[1],oldlines[+x[1]-1].trim()==="decide"&&d.deleted_tactic_lines.some(y=>y.original_line===+x[1]&&y.content===oldlines[+x[1]-1]),{line:+x[1],old_text:oldlines[+x[1]-1]});
C("failure_provenance_identical",same(fp.actual_failure.identity,result.identity)&&same(fp.actual_failure.partition,result.partition)&&same(d.measured_failure.partition,result.partition),result.partition);
C("initial_evidence_vs_actual_retirement",fi.evidence_commit==="cc911f8b4490357a76a03e6634c2b5cc1370e597"&&I.failure.result.commit==="02c98ee1433b3b14993dd53c6ea7f1fab827209b"&&m.inactive_base.sha===I.failure.result.commit,{first_publication:fi.evidence_commit,inactive_base:I.failure.result.commit});
C("retirement_preserves_measured_head_lineage",m.inactive_base.parents.length===1&&m.inactive_base.parents[0].sha===result.identity.head,m.inactive_base.parents.map(x=>x.sha));
C("checkpoint_scope",cp.source_commit===I.identity.pair&&cp.audit_commit===I.identity.pair&&cp.full_public_endpoint_count===1&&same(cp.callers,[13])&&same(cp.raw_type_bytes,[2368])&&same(cp.trimmed_type_bytes,[2362])&&cp.native_acceptance===false, {callers:cp.callers,raw:cp.raw_type_bytes,trim:cp.trimmed_type_bytes});
C("prior_reviewer_failures_preserved",I.prior_attempts[0].checks_failed===3&&I.prior_attempts[1].checks_failed===1&&I.reviewer_correction.candidate_source_changed===false&&I.reviewer_correction.candidate_audit_changed===false,{first:I.prior_attempts[0].failed_checks,second:I.prior_attempts[1].failed_checks});
const failed=checks.filter(x=>x.status==="FAIL");
return {schema:"p196-r126-measured-repair-evidence-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failed_checks:failed,native_acceptance:false,original_parser_rerun:false,author_checkers_executed:false};
}
