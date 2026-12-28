(function verifyFifth03Freeze(X,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ok=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 const f=X.freeze,p=X.plan,c=X.commit,m="P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound",t=p.modules[m],names=Object.keys(X.current.records);
 ok("exact local emitted source commit",f.source_commit==="6428242b7134ae9138d8f7e5ab6cb1695b6a089f"&&c.source_commit===f.source_commit);
 ok("exact local emitted source tree",f.source_tree==="2a68427d7d7c4fd7e8ea9ee1252f2f146d39e1bf"&&c.source_tree===f.source_tree);
 ok("local source identity was never requested remotely",c.status==="LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED"&&c.remote_ref_mutations===0);
 ok("exact source03 text",G.textPin(X.source).git_blob==="d8335b03e31ff6ff89d48e0dde9d3b73d2874292"&&G.textPin(X.source).bytes===18114&&t.sha256===G.textPin(X.source).sha256&&t.bytes===18114);
 ok("same two named target endpoints",eq(t.endpoints,["NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound.returning_phase_nine_suffix_predecessor","NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound.returning_phase_nine_fifth_last_le_ten"]));
 ok("only one pending new target",eq(p.target_order,[m])&&Object.keys(p.modules).length===1);
 ok("source03 source genuine reused exactly",X.genuine.source.git_blob==="d8335b03e31ff6ff89d48e0dde9d3b73d2874292"&&X.genuine.compiled===false&&X.genuine.new_accepted_modules===0);
 ok("source plan identity emitted by preparation",f.source_plan.sha256===G.textPin(X.planText).sha256&&f.source_plan.bytes===G.textPin(X.planText).bytes&&f.source_input_plan_sha256===f.source_plan.sha256);
 ok("actual input same exact Carry624",eq(f.actual_input,p.native_input)&&f.actual_input.pairs===624&&f.actual_input.modules_sha256==="798c4f16c5d4ec6457413d7e0146dd2dc5c8ab243c1dab2bb1905f08f3d3b713");
 ok("complete accepted map retains624",Object.keys(X.map).length===624&&!Object.hasOwn(X.map,m));
 ok("actual map full text pin",G.textPin(X.mapText).git_blob==="592fc2f53f830b8d4766803b9587c6ab602baf8d");
 ok("historical104 records unchanged",eq(X.required.records,X.current.records)&&X.current.historical_container.git_blob==="7baf19b8e1cdb44f46358d8558669780ff45c39e");
 ok("current target closure reused",eq(X.current.target_order,[m])&&names.length===104&&X.current.per_target[m].length===104);
 for(const name of names)ok("accepted dependency exact "+name,eq(X.current.records[name],X.map[name]));
 const seen=new Set(),active=new Set();
 function visit(name){if(!name.startsWith("P196."))return;ok("accepted supplier present "+name,!!X.map[name]);if(seen.has(name))return;ok("no accepted import cycle "+name,!active.has(name));active.add(name);for(const a of X.map[name].imports||[])visit(a);active.delete(name);seen.add(name);}
 for(const a of t.imports)visit(a);
 ok("current source import closure exactly104",seen.size===104&&eq([...seen].sort(),names.sort()));
 ok("same accepted required ordering from existing source plan",eq([...p.phase_nine_fifth_carry624_staging.accepted_dependency_names].sort(),[...seen].sort()));
 ok("no pending provider or same-cohort companion",p.phase_nine_fifth_carry624_staging.pending_external_source_dependencies.length===0&&p.phase_nine_fifth_carry624_staging.same_cohort_imports.length===0);
 ok("actual freeze and phase agree",Object.entries(f).every(([k,v])=>eq(v,X.phase[k])));
 ok("change manifest matches emitted digest",G.textPin(X.changedText).sha256===f.changed_files_sha256);
 ok("source validation matches exact reused zero-proof receipt",G.textPin(X.validationText).sha256===f.source_validation_sha256&&X.validation.builds===0&&X.validation.replays===0&&X.validation.axiom_audits===0);
 ok("preparation performed no compiler or checker action",f.compiler_invocations===0&&f.checker_invocations===0&&f.original_intake_main_invocations===0&&f.new_acceptance_claimed===false&&f.all_new_targets_uncompiled===true);
 ok("new source bundle identity in original publication",X.bundle.git_blob_sha==="89f8f55555acb0ffa2c689d1e0f37a5f9e05995f"&&X.bundle.bytes===5328691&&X.bundle.sha256===f.bundle.sha256);
 ok("collector actual original data archive matches own upload",X.upload.ACTUAL_ARTIFACT_ID==="18025835669"&&X.upload.ACTUAL_ARTIFACT_DIGEST==="667a14a761a5e4b7451dc2f63c76eb53cc99171a9740211c8441a39245fc11e8");
 ok("collector completed immutable publication",X.publication.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&X.publication.complete_member_count===381);
 ok("every original output leaf independently canonically bound",X.whole.status==="PASS"&&X.whole.checks.every(q=>q.pass)&&X.whole.file_count===381&&X.whole.output_tree===X.publication.output_tree);
 ok("compiler proof resource limits unchanged",p.limits.cpu_affinity_count===1&&p.limits.threads===1&&p.limits.address_space_bytes===8589934592&&p.limits.proof_action_cpu_seconds===1200&&p.limits.proof_action_wall_seconds===1210);
 return {schema:"p196.e8.fifth03-actual-source-admission-checks.v1",status:"PASS_SOURCE_ONLY_READY_FOR_FIRST_NATIVE03",check_count:checks.length,checks,accepted_dependency_count:104,local_source_remote_gets:0,opaque_body_reads:0,new_accepted_modules:0,new_accepted_endpoints:0};
})