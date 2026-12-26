function bindSecond(){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const r=load("SecondReceipt"),p=load("SecondPlan"),f=load("SecondFreeze"),a=load("SecondActualCommit"),c=load("SecondChanged"),s=load("SecondStaging"),v=load("SecondValidation"),d=load("SecondDescriptor"),m=load("SecondActualMap"),peer=load("SecondPeer"),pc=load("SecondPeerChecks"),w=load("SecondWholeOutput");
 const checks=[];const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};const eq=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y));const mod="P196.NeutralNineCap.EightBulkSecondShiftPairRestriction";
 const expected={source_commit:"705dd430732224c4c6c45293efdd383b722ec284",source_tree:"3e3924e7b1159802245a54d80a7695ce870d3ea5",parent_commit:"8e23fccf16d0e1326d8f7c7d0a2a8791f3c67d65"};
 for(const [k,x] of Object.entries(expected)){ck("freeze."+k,f[k]===x);ck("actual_commit."+k,a[k]===x);}
 ck("collector_identity",r.publisher_commit===peer.collector.head&&r.publisher_run===peer.collector.run&&r.base_tree===peer.collector.tree);
 ck("producer_identity",r.original_head===peer.original_source_preparation.head&&r.original_run===peer.original_source_preparation.run&&r.original_job===peer.original_source_preparation.job&&r.original_attempt===1);
 ck("collector_success",r.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&r.output_tree===peer.output_tree&&r.complete_member_count===386);
 ck("all386_unique_paths",r.files.length===386&&new Set(r.files.map(x=>x.path)).size===386);
 for(const k of ["proof_calls","source_helper_calls","intake_calls","commit_writes","ref_writes"])ck("collector_zero."+k,r[k]===0);
 ck("original_archives_exact",r.artifacts.length===2&&r.artifacts.every((x,i)=>x.artifact_id===peer.original_pair[i].id&&x.bytes===peer.original_pair[i].bytes&&x.sha256===peer.original_pair[i].sha256&&x.status==="EXACT_ARCHIVE_AND_MEMBERS_PREPARED"));
 ck("fixed_original622",Object.keys(m).length===622&&load("SecondActualMapPin").sha256==="5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0");
 ck("native_input_whole",eq(f.actual_input,p.native_input)&&eq(s.native_input,p.native_input)&&p.native_input.pairs===622);
 ck("one_target_order",eq(p.target_order,[mod])&&eq(Object.keys(p.modules),[mod]));
 ck("exact_two_endpoints",eq(p.modules[mod].endpoints,peer.scope.endpoints_in_plan_order));
 ck("source_identity",p.modules[mod].sha256===peer.scope.source.sha256&&p.modules[mod].bytes===peer.scope.source.bytes);
 ck("unchanged_native_caps",eq(p.limits,{cpu_affinity_count:1,threads:1,address_space_bytes:8589934592,proof_action_cpu_seconds:1200,proof_action_wall_seconds:1210,native_attempt_is_fresh:true}));
 ck("plan_full_identity",f.source_plan.sha256===load("SecondPlanPin").sha256&&f.source_plan.bytes===load("SecondPlanPin").bytes&&s.source_input_plan_sha256===load("SecondPlanPin").sha256&&f.source_input_plan_sha256===load("SecondPlanPin").sha256);
 const copies=r.files.filter(x=>x.sha256===load("SecondPlanPin").sha256);
 ck("three_original_plan_copies",copies.length===3&&copies.every(x=>x.git_blob_sha===load("SecondPlanPin").git_blob&&x.bytes===load("SecondPlanPin").bytes));
 for(const [k,sk] of [["changed_files_sha256","SecondChangedPin"],["source_validation_sha256","SecondValidationPin"],["staging_review_sha256","SecondStagingPin"]])ck("freeze_binds."+k,f[k]===load(sk).sha256);
 const names=Object.keys(d.records).sort();
 ck("complete102_record_names",names.length===102&&eq(Object.keys(s.accepted_dependency_bindings).sort(),names)&&eq(d.per_target[mod].names.slice().sort(),names)&&d.count===102&&s.accepted_dependency_count===102&&f.required_project_dependencies===102);
 for(const n of names){ck("record.descriptor_actual."+n,eq(d.records[n],m[n]));ck("record.staging_actual."+n,eq(s.accepted_dependency_bindings[n],m[n]));}
 ck("staged34_changed37",s.writes.length===34&&c.files.length===37&&new Set(s.writes.map(x=>x.path)).size===34&&new Set(c.files.map(x=>x.path)).size===37);
 for(const x of s.writes){const y=c.files.find(z=>z.path===x.path);ck("exact_staged_write."+x.path,!!y&&y.bytes===x.bytes&&y.sha256===x.sha256);}
 const extra=c.files.filter(x=>!s.writes.some(y=>y.path===x.path)).map(x=>x.path).sort();
 ck("only_three_generated_catalog_changes",eq(extra,["docs/FILE_INDEX.md","docs/catalog/files.csv","docs/catalog/summary.json"]));
 const historyPath="research/checkpoints/e8-prefix-certificate-recovery/evidence/second_shift_repair06_01_from_fixed622_v1/history__SecondOriginal_f633.lean";const history=c.files.find(x=>x.path===historyPath);ck("exact_active_and_preserved_historical_Lean_paths",eq(c.files.filter(x=>x.path.endsWith(".lean")).map(x=>x.path).sort(),[historyPath,p.modules[mod].path].sort())&&history.sha256==="c089f28ddcc1c6b8a919a6798addb2305c93def04cc8024f5a83064b5c69314f"&&history.bytes===81477);ck("historical_Lean_is_not_selected",Object.values(p.modules).every(x=>x.path!==historyPath));
 for(const x of c.files){const path="reports/research/EightSecondShiftRepair06Source01/52011232538/original_output/freeze/changed_files/"+x.path;const y=r.files.find(z=>z.path===path);ck("changed_original_member."+x.path,!!y&&x.bytes===y.bytes&&x.sha256===y.sha256);}
 ck("actual_bundle_identity",r.files.some(x=>x.path===peer.actual_source.bundle.path&&x.git_blob_sha===peer.actual_source.bundle.git_blob&&x.sha256===peer.actual_source.bundle.sha256&&x.bytes===peer.actual_source.bundle.bytes)&&f.bundle.sha256===peer.actual_source.bundle.sha256&&f.bundle.bytes===peer.actual_source.bundle.bytes);
 ck("full_source_body_pinned",r.files.some(x=>x.path.endsWith("/freeze/changed_files/"+p.modules[mod].path)&&x.git_blob_sha===peer.scope.source.git_blob));
 ck("frozen_source_branch",f.branch===a.local_branch&&f.branch===peer.actual_source.source_branch);
 ck("bundle_parent_context",f.bundle_base===peer.actual_source.bundle_base&&f.parent_commit===peer.actual_source.parent_commit);
 for(const k of ["checker_invocations","compiler_invocations","original_intake_main_invocations","predicate_or_graph_queries","remote_ref_mutations"])ck("freeze_zero."+k,f[k]===0);
 for(const k of ["catalog_invoked","checker_invoked","compiler_invoked","git_mutation","intake_main_invoked","new_acceptance_claimed","predicate_evaluated","source_commit_or_context_created"])ck("staging_false."+k,s[k]===false);
 for(const k of ["axiom_audits","builds","printed_endpoints","replays","selected_proof_modules"])ck("maintenance_zero_proof."+k,v[k]===0);
 ck("maintenance104_reused",v.status==="SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE"&&v.maintenance_tests==="REUSED_ORIGINAL104_PASS_UNCHANGED_TOOLS");
 ck("uncompiled_scope",f.all_new_targets_uncompiled===true&&s.all_new_targets_uncompiled===true&&f.new_acceptance_claimed===false&&f.proof_modules===1&&f.printed_endpoints===2&&f.target_count===1);
 ck("accepted_sources_preserved",f.all_preexisting_sources_preserved===true&&c.all_preexisting_sources_preserved===true&&s.all_accepted_source_files_preserved===true);
 ck("reviewed_staging_helper",s.helper_sha256==="72d31aa66a5e4bcbc17e766e275517118ae591354a6beceef9760696613b81ce");
 ck("genuine_peer_all417",pc.check_count===417&&pc.checks.length===417&&pc.checks.every(x=>x.pass===true)&&peer.checks.git_blob===load("SecondPeerChecksPin").git_blob);
 ck("peer_whole_all1595",w.check_count===1595&&w.checks.length===1595&&w.checks.every(x=>x.pass===true)&&w.base_tree===r.base_tree&&w.output_tree===r.output_tree&&w.files.length===386&&w.tree_nodes.length===42);
 ck("full_library_custody_closed",load("SecondPeerCustody").manifest.git_blob===load("SecondPeerManifestPin").git_blob);
 return{schema:"e8-second06-root-actual-source-binding-checks-v2",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",checks,check_count:checks.length,failed:checks.filter(x=>!x.pass),scope:"Actual source custody only; target remains uncompiled.",actions:{original_calls:0,opaque_reads:0,compiler_calls:0,checker_calls:0,ref_writes:0}};
}
