(function(){
 const S="spatial_second07_native01_controls_",copy=x=>JSON.parse(JSON.stringify(x)),pin=eval(load("spatial_pin_source"));
 const old=load(S+"baseline_plan"),a=load(S+"assignment"),root=load(S+"root_source_approval").json,prep=load(S+"preparation_root").json,cr=load(S+"collector_root").json,rec=load(S+"collector_receipt").json,freeze=load(S+"actual_freeze").json,proof=load(S+"actual_plan").json;
 const plan=copy(old.json),groups=[];
 const get=(obj,path)=>path.reduce((v,k)=>v[k],obj);
 const set=(obj,path,v)=>{let p=obj;for(const k of path.slice(0,-1))p=p[k];p[path.at(-1)]=copy(v)};
 const patch=(path,after,reason)=>{const before=get(plan,path);if(JSON.stringify(before)===JSON.stringify(after))return;groups.push({path,before:copy(before),after:copy(after),reason});set(plan,path,after)};
 const oldDir="research/ci/e8_hosted_second_shift_repair06_v1",dir="research/ci/e8_hosted_second_shift_repair07_v1",branch=a.branch,wf=".github/workflows/research-e8-hosted-second-shift-repair07.yml",prefix=root.preserved_output.path,staging=proof.second_shift_repair07_staging;
 patch(["branch"],branch,"Fresh first native07 branch, no executed ref changed");
 patch(["workflow_path"],wf,"Fresh native07 workflow identity");
 patch(["cohort_id"],"secondshiftrepair07","Fresh native cohort/result prefix");
 for(const path of [["wrapper","path"],["helpers","content_transport","path"],["helpers","delta_parts_reconstruction","path"],["helpers","packer","path"]])patch(path,get(plan,path).replace(oldDir,dir),"Same helper body at a fresh exact control alias");
 patch(["proof","plan_bytes"],root.actual_source.plan.bytes,"Actual original source07 plan length");
 patch(["proof","plan_path"],freeze.source_plan.path,"Actual original bundle plan path");
 patch(["proof","plan_sha256"],root.actual_source.plan.sha256,"Actual original source07 plan digest");
 patch(["proof","source_bundle"],{path:root.actual_source.bundle.path,sha256:root.actual_source.bundle.sha256,bytes:root.actual_source.bundle.bytes},"Actual original source07 bundle; identity only");
 patch(["proof","source_commit"],root.actual_source.commit,"Actual source07 frozen commit");
 patch(["proof","source_tree"],root.actual_source.tree,"Actual source07 frozen tree");
 patch(["scope","source_custody_publication"],{commit:a.parent.commit,tree:a.parent.tree,root:load(S+"root_source_approval").pin},"Closed root actual-source acceptance");
 patch(["scope","original_preparation"],{...cr.producer,tree:load(S+"producer_commit").tree.sha,root_review:root.source_preparation_root,original_log_permanently_consumed:true,source_packet:prep.source_packet},"Exact successful source07 producer, preserved metadata only");
 patch(["scope","original_source_control_review"],root.source_preparation_root,"Genuine executed source07 preparation review");
 patch(["scope","original_artifact_publication"],{commit:a.parent.commit,tree:a.parent.tree,publisher_head:root.original_collector.head,publisher_run_id:root.original_collector.run,publisher_job_id:root.original_collector.job,publisher_attempt:1,prefix,bundle_git_blob:root.actual_source.bundle.git_blob,source_plan_git_blob:root.actual_source.plan.git_blob,original_pair_and_log_permanently_consumed:true,original_publication_receipt:root.original_collector.receipt,output_tree:rec.output_tree},"Exact source07 original collector and rooted output; original acquisition not repeated");
 patch(["scope","original_freeze_receipt"],{path:prefix+"/original_output/freeze/FREEZE_RECEIPT.json",...load(S+"actual_freeze").pin},"Actual source07 freeze receipt, distinct from upload receipt");
 patch(["scope","prepared_source_plan"],{status:"EXACT_ORIGINAL_FROZEN_SOURCE_PLAN_CUSTODY_BOUND",path:prefix+"/original_output/freeze/second_shift_repair07_source_pins.json",...load(S+"actual_plan").pin,frozen_path:freeze.source_plan.path,reviewed_preparation_template:load(S+"actual_plan").pin},"Exact observed source07 plan at published and bundle-installed paths");
 patch(["scope","mathematical_sources"],[root.target],"One unaccepted repaired source07 module with two unchanged public endpoints");
 patch(["scope","mathematical_source_reviews"],staging.current_source_reviews,"Genuine source07 peer reused without proof replay");
 patch(["scope","source_branch"],freeze.branch,"Actual frozen source branch");
 patch(["scope","source_order"],"Only repaired SecondShiftPairRestriction source07; one proof module; no same-cohort or pending external imports. Accepted Shifted, Outer and Phase8 are excluded.","Exact one-target source07 scope");
 patch(["scope","source_staging"],staging,"Exact frozen source07 staging object; historical null slots are not rewritten");
 patch(["scope","diagnostic_display","path"],plan.scope.diagnostic_display.path.replace(oldDir,dir),"Unchanged diagnostic helper at fresh alias");
 patch(["scope","immutable_control_roles","source_bundle"],"The actual original Second07 freeze tuple and original bundle bytes are bound to the separately recorded root custody publication. No earlier bundle is substituted. The unchanged hosted native bundle validator checks the supplied commit/tree and exact plan before the gate.","Explicit actual source07 supplier role");
 patch(["scope","original_failed_native"],staging.latest_original_failed_batch,"Preserve source06 failure provenance as historical identity only");
 patch(["scope","source_custody_review"],{status:root.status,root_checks:root.root_check_count,all102_records_exact:true,full_plan_bytes_identical_to_reviewed_preparation:true,source_plan_evidence_count:proof.evidence.length,all_frozen_changed_files_exact:true,frozen_changed_files:load(S+"changed_files").json.files.length,staged_writes:load(S+"preparation_packet").json.counts.total_writes,preserved_output_files:root.preserved_output.files,original_source_commit_remote_materialization_not_assumed:true,root:load(S+"root_source_approval").pin,source_validation:load(S+"validation").pin,source_validation_role:"SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE"},"Closed actual-source custody only; zero Lean acceptance");
 const history=load(S+"changed_files").json.files.filter(f=>f.path.endsWith(".lean")&&f.path!==root.target.path);
 patch(["scope","frozen_staging_history_boundary"],"source_staging is copied byte-for-value from the immutable emitted plan. Its original null freeze/result fields record source-preparation history. The actual freeze identities and closed root source_custody_publication are bound separately. actual_native_result remains entirely null. The two unselected historical Lean files history__SecondOriginal_f633.lean and history__SecondSource06.lean are preserved in the frozen source; only the stated target is compiled.","Keep exact two unselected historical Lean files; do not narrow the actual frozen bundle");
 const planText=JSON.stringify(plan,null,2)+"\n";
 if(JSON.stringify(old.json,null,2)+"\n"!==old.text)throw Error("baseline serialization");
 let inv=copy(plan);for(const g of [...groups].reverse()){if(JSON.stringify(get(inv,g.path))!==JSON.stringify(g.after))throw Error("inverse before");set(inv,g.path,g.before);}
 if(JSON.stringify(inv,null,2)+"\n"!==old.text)throw Error("plan inverse");
 const planPin=pin(planText);
 let workflow=load(S+"baseline_workflow").text;
 const literals=[
 ["reports/research/EightSecondShiftRepair06Source01/52011232538",prefix,2,"Exact original source07 publication prefix"],
 ["SecondShiftRepair06 ","SecondShiftRepair07 ",2,"Fresh displayed title and gate-step identity, excluding the source-prefix token"],
 ["e8-hosted-second-shift-repair06","e8-hosted-second-shift-repair07",28,"Fresh branch/workflow/job-root/artifact identity"],
 ["e8_hosted_second_shift_repair06_v1","e8_hosted_second_shift_repair07_v1",9,"Fresh control path with exact original helper bodies"],
 ["second_shift_repair06_source.bundle","second_shift_repair07_source.bundle",1,"Exact original source07 bundle basename"],
 [old.pin.sha256,planPin.sha256,1,"Exact new wrapper-plan digest"]
 ].map(([before,after,occurrences,reason])=>({before,after,occurrences,reason}));
 for(const g of literals){if(workflow.split(g.before).length-1!==g.occurrences)throw Error("literal count "+g.before);workflow=workflow.split(g.before).join(g.after);}
 let oldWF=workflow;for(const g of [...literals].reverse()){if(oldWF.split(g.after).length-1!==g.occurrences)throw Error("inverse literal count");oldWF=oldWF.split(g.after).join(g.before);}
 if(oldWF!==load(S+"baseline_workflow").text)throw Error("workflow inverse");
 store(S+"plan",{text:planText,pin:planPin,json:plan});
 store(S+"workflow",{text:workflow,pin:pin(workflow)});
 store(S+"plan_groups",groups);store(S+"workflow_groups",literals);store(S+"frozen_unselected_history",history);
 return {plan:planPin,workflow:pin(workflow),JSON_groups:groups.length,workflow_groups:literals.length,history_files:history.length,control_dir:dir,branch,workflow_path:wf};
})
