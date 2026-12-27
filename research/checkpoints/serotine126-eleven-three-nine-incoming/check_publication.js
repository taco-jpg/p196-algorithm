function checkPublication(B,F,U){
 const checks=[];function ck(n,b){checks.push({name:n,pass:!!b});}function eq(n,a,b){ck(n,JSON.stringify(a)===JSON.stringify(b));}
 const api=JSON.parse(F["API_BINDINGS.json"]),status=JSON.parse(F["SOURCE_STATUS.json"]);
 eq("actual_source_commit",B.source_metadata.sha,B.source_commit);
 eq("actual_source_tree",B.source_metadata.tree.sha,B.source_tree);
 eq("actual_sole_parent",B.source_metadata.parents.map(x=>x.sha),["8d249aaa5cab614ed2da5ce180d6692ed4c33f2a"]);
 eq("paired_source_and_audit_origins",[api.paired_source_commit,api.source.commit,api.audit.commit],[B.source_commit,B.source_commit,B.source_commit]);
 eq("source_bytes_unchanged",U.pin(F["sources/ElevenThreeNineIncomingProfile.lean.txt"]),B.source_pin);
 eq("audit_bytes_unchanged",U.pin(F["sources/ImportedAudit.lean.txt"]),B.audit_pin);
 eq("initial_complete_readbacks",B.initial_full_readbacks.length,18);
 ck("all_initial_reads_exact",B.initial_full_readbacks.every(x=>x.complete&&x.exact));
 eq("initial_only_eighteen_additions",[B.initial_publication_delta.added.length,B.initial_publication_delta.modified.length,B.initial_publication_delta.removed.length],[18,0,0]);
 eq("four_complete_documentary_frames",B.complete_frames.length,4);
 for(const f of B.complete_frames){eq(f.path+"_before_pin",U.pin(f.before),f.before_pin);eq(f.path+"_after_pin",U.pin(f.after),f.after_pin);eq(f.path+"_actual_after",F[f.path],f.after);ck(f.path+"_changed",f.before!==f.after);}
 eq("old_pair_plan_unfulfilled",B.original_pair_only_plan_fulfilled,false);
 eq("actual_substantive_plan_fulfilled",B.substantive_parent_plan_fulfilled,true);
 eq("source_status_bound",status.actual_source_and_author_commit,B.source_commit);
 eq("native_status_unchanged",[status.native_acceptance,api.native_acceptance],[false,false]);
 eq("source_edit_count",B.new_source_edits,0);
 eq("returned_source_checks",B.returned_text_reproduction,{passed:125,failed:0,exact:true});
 eq("no_execution_activity",Object.values(B.activity),[0,0,0,0,0,0,0]);
 const failed=checks.filter(x=>!x.pass);return {schema:"p196-eleven-three-nine-publication-checks-v1",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed};
}
