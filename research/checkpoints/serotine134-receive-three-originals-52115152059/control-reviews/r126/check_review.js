function checkReceiverControl(I,H){
 const checks=[],ck=(id,v)=>checks.push({id,passed:v===true});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const S=I.source,E=I.external,j=k=>JSON.parse(S[k].content),P=j("RECEIVE_PLAN.json"),X=j("EXTRA_PROVIDER_RESTORATION_PLAN.json"),U=j("PROVIDER_UNION.json"),A=j("SAVED_PARTIAL_ACCEPTANCES.json"),G=j("SAVED_FROZEN_SCOPE.json"),L=j("SAVED_ORIGINAL_ACCESS.json"),C=JSON.parse(E.current_contract.content),Q=j("FIVE_WORKFLOW_EXCLUSION.json");
 const R=S["receive_three.py"].content,T=S["restore_received_git3.py"].content,W=S["workflow_candidate.yml.txt"].content;
 for(const[group,F]of [["source",S],["external",E]])for(const[k,v]of Object.entries(F)){
  const p=H(v.content),b=v.binding,m=I.metadata[b.commit],a=b.path.split("/");
  ck("full_bytes:"+group+"/"+k,eq(p,v.pin)&&p.git_blob===b.entry.sha&&p.bytes===b.entry.size&&b.entry.mode==="100644"&&b.entry.type==="blob");
  ck("actual_path:"+group+"/"+k,!!m&&b.parents.length===a.length&&b.parents[0].tree===m.tree.sha&&b.parents.every((r,i)=>r.entry.path===a[i]&&(i===0||r.tree===b.parents[i-1].entry.sha)&&(i===a.length-1?eq(r.entry,b.entry):r.entry.type==="tree")));
 }
 const seq=["f8ac0c32ca2881306cddde512a300860a71b674c","d99c071d729d2d467263f072e09087e0ca3ef9f8",I.config.source,"16f1180d1eb1e4bac631680f498ec4ddcdf2cb2d",I.config.final,I.config.parent];
 for(let i=1;i<seq.length;i++)ck("linear_parent:"+i,eq(I.metadata[seq[i]].parents.map(p=>p.sha),[seq[i-1]]));
 ck("initial_only14_adds",I.deltas.initial.length===14&&I.deltas.initial.every(x=>x.status==="added"&&x.path.startsWith(I.config.prefix+"/")));
 ck("source_only_plan_and_guard",eq(I.deltas.source.map(x=>[x.path.slice(I.config.prefix.length+1),x.status]),[["FIVE_WORKFLOW_EXCLUSION.json","added"],["RECEIVE_PLAN.json","modified"]]));
 ck("author_documentary_only",I.deltas.author.length===31&&I.deltas.author.filter(x=>x.status==="added").length===29&&eq(I.deltas.author.filter(x=>x.status==="modified").map(x=>x.path.slice(I.config.prefix.length+1)),["CHECKPOINT.md","REVIEW_CONTRACT.json"]));
 ck("author_receipt_only",I.deltas.final.length===1&&I.deltas.final[0].path===I.config.prefix+"/AUTHOR_PUBLICATION_READBACK.json"&&I.deltas.final[0].status==="added");
 ck("root9_review_additions",I.deltas.root.length===9&&I.deltas.root.every(x=>x.status==="added"&&x.path.startsWith(I.config.prefix+"/control-reviews/root95/")));
 const before=JSON.parse(Q.exact_before),inverse=JSON.parse(JSON.stringify(P));inverse.forbidden_active_workflows=before.forbidden_active_workflows;
 ck("exact_exclusion_inverse",JSON.stringify(inverse,null,2)+"\n"===Q.exact_before&&Q.exact_after===S["RECEIVE_PLAN.json"].content&&eq(H(Q.exact_before),Q.before_pin)&&eq(H(Q.exact_after),Q.after_pin));
 ck("five_exclusion_once",eq(P.forbidden_active_workflows,[...before.forbidden_active_workflows,".github/workflows/research-serotine95-five-exterior-union93.yml"])&&new Set(P.forbidden_active_workflows).size===5&&eq(C.forbidden_active_workflows,P.forbidden_active_workflows));
 ck("unarmed_prepared_fields",P.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 ck("current_contract",C.reviewed_source_commit===I.config.source&&C.two_distinct_non_author_reviewers_required===true&&C.independent_control_approval===false&&C.report_schema==="p196-original-three-receiver-control-review-v1"&&(I.config.review_prefix+"/CONTROL_REVIEW.json").startsWith(C.report_directory));
 for(const[k,f]of [["receiver_pin","receive_three.py"],["restorer_pin","restore_received_git3.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]])ck("contract_pin:"+k,eq(C[k],H(S[f].content)));
 for(const[k,p]of Object.entries(P.input_pins))ck("input_pin:"+k,eq(p,H(S[k].content)));
 ck("fixed_original_identity",eq(P.original,X.original)&&P.original.artifact_id===17978452969&&P.original.run_id===52115152059&&P.original.job_id===161146927915&&P.original.run_attempt===1&&P.original.head==="be21d39b4d0f935d5e909067bb3ea81df7b7e809");
 ck("two_original_archive_pins",P.original.zip_bytes===8754465&&P.original.zip_sha256==="7389ab813b1ff40455caa3b13dfc7c387c4a2caa808a83a7bd9433f78f61ed6f"&&P.original.tar_bytes===8767935&&P.original.tar_sha256==="8bae01d2005f1c7b6c119eaaaf6706f1def7266fa76ec2a82da0ae973b350ced");
 const am=j("SAVED_ARTIFACT_METADATA.json").artifacts.filter(x=>x.id===P.original.artifact_id);
 ck("saved_zip_authority",am.length===1&&am[0].digest==="sha256:"+P.original.zip_sha256&&am[0].size_in_bytes===P.original.zip_bytes&&am[0].workflow_run.head_sha===P.original.head&&!am[0].expired);
 ck("closed_log_and_parser",L.archive_requests===0&&L.original_terminal.state==="CLOSED_SPENT1"&&L.saved_parser.state==="CLOSED_SPENT1"&&eq(L.original_terminal.pin,X.original_terminal_pin));
 ck("saved_acceptance_actual_copy",S["SAVED_PARTIAL_ACCEPTANCES.json"].content===E.accepted_origin.content&&A.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&A.checks_passed===414&&A.checks_failed===0&&eq(A.partition,X.original_partition));
 ck("saved_scope_actual_copy",S["SAVED_FROZEN_SCOPE.json"].content===E.original_scope.content&&eq(H(E.original_scope.content),X.original_scope_pin)&&G.source_commit===X.original_source_packet_commit);
 ck("all_nine_source_pins",X.original_targets.length===9&&X.original_targets.every((x,i)=>x.module===G.targets[i].module&&x.source.bytes===G.targets[i].source_bytes&&x.source.sha256===G.targets[i].source_sha256));
 const mods=["P196.Actual196NongrowthAdjacency.TenEightFourObstruction","P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction","P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile"];
 ck("exact_partition",eq(A.partition.accepted,mods)&&A.partition.failed.length===1&&A.partition.unattempted.length===5&&A.partition.incomplete_unaccepted.length===0);
 ck("base91_exact_original",U.provider_count===91&&U.providers.length===91&&eq(U.order,U.providers.map(x=>x.module))&&new Set(U.order).size===91&&eq(H(S["PROVIDER_UNION.json"].content),X.base_union_pin)&&I.original_union.entry.sha===X.base_union_pin.git_blob);
 ck("182_plus6_counts",X.provider_count_before===91&&X.extra_provider_count===3&&X.provider_count_after===94&&X.source_object_files_before===182&&X.source_object_files_added===6&&X.source_object_files_after===188);
 ck("no_predicted_carrier",X.carrier===null&&X.descriptor_origin===null&&X.shared_members===null&&X.providers.every(x=>x.members===null));
 const avail=new Set(U.order),names=new Set(Object.values(X.shared_member_paths));
 for(let i=0;i<3;i++){
  const p=X.providers[i],n=i+1,r=p.accepted_record,imports=E["provider"+n+"_source"].content.split("\n").map(s=>s.trim()).filter(s=>s.startsWith("import ")).map(s=>s.slice(7));
  ck("provider"+n+":source_audit_pins",p.module===mods[i]&&eq(H(E["provider"+n+"_source"].content),p.source)&&eq(H(E["provider"+n+"_audit"].content),p.audit)&&p.source.sha256===G.targets[i].source_sha256&&p.audit.sha256===G.targets[i].audit_sha256);
  ck("provider"+n+":imports_topological",!avail.has(p.module)&&eq(imports,p.imports)&&eq(imports,G.targets[i].imports)&&imports.every(x=>avail.has(x))&&new Set(imports).size===imports.length);
  ck("provider"+n+":record_complete",eq(r,A.original_full_receipts[i])&&r.status==="STANDALONE_ACCEPTED_MODULE"&&r.source_commit===P.original.head&&r.original_source_packet_commit===X.original_source_packet_commit&&r.module===p.module&&eq(r.object,p.object));
  ck("provider"+n+":one_endpoint_axioms",r.explicit_imported_types===1&&r.endpoints.length===1&&eq(r.endpoints,p.endpoints)&&eq(r.endpoints,G.targets[i].endpoints)&&eq(Object.keys(r.observed_axioms),r.endpoints)&&Object.values(r.observed_axioms).every(v=>v.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))&&new Set(v).size===v.length));
  ck("provider"+n+":literal_null_and_zero_keys",p.accepted_key===null&&r.trace===null&&r.canonical_replay_key===null&&r.canonical_verifier_invoked===false&&r.ledger_written===false&&r.old_module_builds===0&&r.old_module_replays===0);
  ck("provider"+n+":three_pass_receipts",r.stage_receipts.length===3&&r.stage_receipts.every((x,k)=>x.name===String(n).padStart(2,"0")+"-"+["compile","replay","audit"][k]&&x.status==="PASS"&&/^[0-9a-f]{64}$/.test(x.sha256))&&r.dependency_context_sha256===X.dependency_context_sha256&&r.checker.sha256===X.runtime.checker_sha256);
  ck("provider"+n+":seven_unique_paths",Object.keys(p.member_paths).length===7&&Object.values(p.member_paths).every(x=>!names.has(x)));Object.values(p.member_paths).forEach(x=>names.add(x));avail.add(p.module);
 }
 ck("twentyfour_original_members",names.size===24&&P.selected_member_count===24&&eq(X.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 ck("offdiagonal_new_dependencies",mods.slice(0,2).every(x=>X.providers[2].imports.includes(x))&&avail.size===94);
 ck("strict_original_runtime",eq(X.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&X.runtime.address_space_limit_bytes===8589934592&&X.runtime.max_native_wall_seconds===1200);
 for(const g of I.source_flow_guards)ck("flow:"+g.id,g.fragments.every(x=>(g.program==="receiver"?R:g.program==="installer"?T:g.program==="workflow"?W:E.original_producer.content).includes(x)));
 ck("single_original_callsite",R.split('with api("actions/artifacts/17978452969/zip", original_redirect=True) as stream:').length===2&&R.split("receive(config, expected, union, validator)").length===3);
 ck("only_two_readonly_git_subprocesses",R.split("subprocess.").length===3&&R.includes('["git", "show", commit + ":" + str(relative(path))]')&&R.includes('["git", "rev-parse", "HEAD"]'));
 ck("no_installer_network_subprocess",!T.split("\n").filter(x=>/^(import|from) /.test(x)).some(x=>/\b(subprocess|urllib|requests|socket|os)\b/.test(x))&&!T.includes("__main__"));
 ck("no_ref_mutation",!R.includes('"git/refs')&&!R.includes('"PATCH"')&&!R.includes('"DELETE"')&&!R.includes('["git", "push"'));
 ck("single_exact_plan_constant",T.split("\nPLAN_PIN = ").length===2&&T.includes("PLAN_PIN = "+JSON.stringify(H(S["EXTRA_PROVIDER_RESTORATION_PLAN.json"].content)))&&T.includes("BASE_UNION_PIN = "+JSON.stringify(H(S["PROVIDER_UNION.json"].content))));
 const root=JSON.parse(E.root_report.content),author=JSON.parse(E.author_checks.content);
 ck("root_same_control_contract",root.schema===C.report_schema&&root.source_commit===I.config.source&&root.status==="PASS"&&root.checks_failed===0&&root.receiver_sha256===H(R).sha256&&root.restorer_sha256===H(T).sha256&&root.workflow_sha256===H(W).sha256&&root.prepared_plan_sha256===H(S["RECEIVE_PLAN.json"].content).sha256);
 ck("author_counts_attributed",author.current_revision_checks_passed===27&&author.current_revision_checks_failed===0&&author.inherited_implementation.checks_passed===153&&author.inherited_implementation.model_count===35);
 ck("lost_draft_not_current_approval",I.qualification.unpublished_lost_draft.independent_checks===198&&I.qualification.unpublished_lost_draft.approval===false&&I.qualification.unpublished_lost_draft.source_publication===null);
 ck("no_original_or_execution",I.qualification.original_requests===0&&I.qualification.original_payload_reads===0&&I.qualification.python_execution===false&&I.qualification.native_processes===0&&I.qualification.accepted_proof_replays===0);
 return {schema:"p196-r126-three-receiver-current-independent-checks-v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,source_commit:I.config.source};
}
