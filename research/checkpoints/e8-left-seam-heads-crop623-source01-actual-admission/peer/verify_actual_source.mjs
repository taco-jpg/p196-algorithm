export function verifyLeftActualSource(C, textPin, canon) {
const checks=[],eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const ck=(name,pass)=>checks.push({name,pass:!!pass}),J=k=>C.docs[k].json,T=k=>C.docs[k].text,P=k=>C.docs[k].pin;
const pub=J("publication"),whole=J("root_whole"),f=J("freeze"),plan=J("plan"),pk=J("preparer_packet"),st=J("staging"),cf=J("changed_files"),req=J("required"),old=J("original622"),crop=J("crop623");
const base=C.config.prefix+"/original_output/",files=new Map(pub.files.map(x=>[x.path,x]));
const bound=(path,p)=>{const x=files.get(path);return !!x&&x.git_blob_sha===p.git_blob&&x.sha256===p.sha256&&x.bytes===p.bytes;};
ck("exact producer and first collector",pub.original_head==="82c93e81e29381701bffa7391f63f3bb267663ab"&&pub.original_run===52169745199&&pub.original_job===161321816837&&pub.original_attempt===1&&pub.publisher_commit==="dcae5f84f4aa39e2dfa88166dd5986a3e20cd9d4"&&pub.publisher_run===52173631822);
ck("successful metadata-only collection",pub.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&pub.original_run_metadata.status==="completed"&&pub.original_run_metadata.conclusion==="success"&&pub.metadata_only===true);
for(const k of["commit_writes","ref_writes","proof_calls","source_helper_calls","intake_calls"])ck("collector zero "+k,pub[k]===0);
ck("exact original pair",eq(pub.artifacts.map(x=>[x.artifact_id,x.bytes,x.sha256]),[[17999783075,9934084,"692ac55fc5d5e1229e65d649dbcd49ab2ef62c213dd86268cb50ecd37c99f135"],[17999987665,489,"8f0231b7698a806d8b050d6c15239f8545c51ac39892102474623d93e2660a96"]]));
ck("root complete audit reused",whole.status==="PASS"&&whole.check_count===4867&&whole.checks.length===4867&&whole.checks.every(x=>x.pass===true)&&whole.failures.length===0&&whole.entries.length===429&&whole.tree===pub.output_tree&&whole.base_tree===pub.base_tree&&whole.overwrites===0&&whole.deletions===0&&whole.opaque_reads===0);
ck("root audit exact publication file set",eq(whole.entries.map(x=>[x.path,x.sha,x.bytes]).sort(),pub.files.map(x=>[x.path,x.git_blob_sha,x.bytes]).sort()));
ck("physical ROOT144 exact subtree",C.physicalRoot.sha===C.config.physical_root&&C.physicalBinding.exists&&C.physicalBinding.entry.sha===C.config.subtree&&C.physicalBinding.path===C.config.prefix);
ck("unique confined 429 paths",new Set(pub.files.map(x=>x.path)).size===429&&pub.files.every(x=>x.path.startsWith(C.config.prefix+"/")));
ck("exact local source tuple",f.source_commit===C.config.local_source&&f.source_tree===C.config.local_tree&&f.parent_commit==="8e23fccf16d0e1326d8f7c7d0a2a8791f3c67d65");
ck("actual local commit record",["source_commit","source_tree","parent_commit"].every(k=>J("actual_commit")[k]===f[k])&&J("actual_commit").local_branch===f.branch&&J("actual_commit").status==="LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED");
ck("validated commit intent",J("intent").tree===f.source_tree&&J("intent").parent===f.parent_commit&&J("intent").local_branch===f.branch&&eq(J("intent").source_plan,f.source_plan));
ck("successful saved commit command",J("evidence/freeze-commit.json").exit_code===0&&J("evidence/freeze-commit.json").status==="PASS"&&T("evidence/freeze-commit.stdout.log").startsWith("["+f.branch+" "+f.source_commit.slice(0,10)+"]"));
for(const[n,v]of[["head",f.source_commit],["parent",f.parent_commit],["tree",f.source_tree]])ck("local git observation "+n,T("evidence/freeze-new-"+n+".stdout.log").trim()===v);
ck("bundle head observation",T("evidence/freeze-new-bundle-heads.stdout.log").trim()===f.source_commit+" refs/heads/"+f.branch);
ck("bundle base observation",T("evidence/freeze-new-bundle-verify.stdout.log").includes(f.bundle_base)&&f.bundle_base===pk.source_base.base_commit);
ck("opaque bundle identity only",bound(base+"freeze/"+f.bundle.path,{git_blob:C.config.bundle,sha256:f.bundle.sha256,bytes:f.bundle.bytes})&&f.bundle.bytes===5616423);
for(const[k,path]of[["freeze","freeze/FREEZE_RECEIPT.json"],["plan","freeze/left_seam_heads_crop623_source_pins.json"],["changed_files","freeze/CHANGED_FILES.json"],["intent","freeze/COMMIT_INTENT.json"],["actual_commit","freeze/ACTUAL_SOURCE_COMMIT.json"],["validation","evidence/SOURCE_VALIDATION.json"],["staging","evidence/staging/STAGING_REVIEW.json"]])ck("collected full body "+k,bound(base+path,P(k)));
ck("actual plan equals reviewed planned bytes",eq(P("plan"),pk.controls.proof_plan)&&P("plan").sha256===f.source_input_plan_sha256&&P("plan").sha256===f.source_plan.sha256&&P("plan").bytes===f.source_plan.bytes);
ck("staging exact freeze cross-reference",P("staging").sha256===f.staging_review_sha256&&P("staging").sha256===C.config.staging_review_sha256);
ck("changed and validation cross-references",f.changed_files_sha256===P("changed_files").sha256&&f.source_validation_sha256===P("validation").sha256&&J("intent").changed_files_sha256===P("changed_files").sha256&&eq(J("intent").source_validation,J("validation")));
const delta=files.get(base+"freeze/SOURCE_DELTA.patch");ck("preserved full delta metadata",!!delta&&delta.sha256===f.source_delta_sha256&&delta.bytes===8012020);
ck("freeze source-only",f.all_new_targets_uncompiled===true&&f.new_acceptance_claimed===false&&f.status==="LEFT_SEAM_HEADS_CROP623_FROZEN_NOT_COMPILED");
for(const k of["compiler_invocations","checker_invocations","original_intake_main_invocations","predicate_or_graph_queries","remote_ref_mutations"])ck("freeze zero "+k,f[k]===0);
ck("maintenance zero proof scope",J("validation").selected_proof_modules===0&&J("validation").builds===0&&J("validation").replays===0&&J("validation").axiom_audits===0&&J("validation").printed_endpoints===0&&J("validation").status==="SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE");
ck("maintenance exact reuse",J("evidence/MAINTENANCE_TESTS_REUSE.json").new_test_invocations===0&&J("evidence/MAINTENANCE_TESTS_REUSE.json").proof_invocations===0&&J("evidence/MAINTENANCE_TESTS_REUSE.json").status==="REUSED_ORIGINAL104_PASS_UNCHANGED_TOOLS_NO_NEW_TEST_EXECUTION");
ck("actual upload successful stages",["RESTORE_OUTCOME","PREPARE_OUTCOME","FREEZE_OUTCOME","ARCHIVE_OUTCOME"].every(k=>J("actual_upload")[k]==="success")&&J("actual_upload").ACTUAL_ARTIFACT_ID==="17999783075"&&J("actual_upload").ACTUAL_ARTIFACT_DIGEST===pub.artifacts[0].sha256);
ck("no original proof replay or new credit",J("actual_upload").original_accepted_proofs_retried===false&&J("actual_upload").proof_actions===0&&J("actual_upload").new_targets_uncompiled===true&&J("actual_upload").new_acceptance_claimed===false);
const input=pk.actual_accepted_input;
for(const[label,value]of[["freeze",f.actual_input],["plan",plan.native_input],["staging",st.native_input],["required",req.input],["restoration",J("accepted_crop623/RESTORATION_ACTION.json").accepted_input],["recovered",J("evidence/ORIGINAL_RECOVERED.json").accepted_input],["bindings",J("evidence/ACTUAL_INTAKE_BINDINGS.json")]])ck("exact actual Crop623 "+label,eq(value,input));
ck("actual full map receipt plan pins",P("crop623").sha256===input.modules_sha256&&P("crop_receipt").sha256===input.intake_receipt_sha256&&P("crop_plan").sha256===input.source_plan_sha256&&input.pairs===623);
ck("original622 plus exact Crop only",Object.keys(old).length===622&&Object.keys(crop).length===623&&Object.keys(crop).filter(k=>!old[k]).join()==="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock");
for(const[m,r]of Object.entries(old))ck("preserved complete original "+m,eq(r,crop[m]));
ck("required100 counts and no accepted pending",req.count===100&&Object.keys(req.records).length===100&&req.original_record_count===100&&req.accepted_crop_count===0&&req.preserved_accepted_crop_count===1&&req.no_pending_provider_accepted===true);
for(const[m,r]of Object.entries(req.records)){ck("same complete original/Crop/staging "+m,eq(r,old[m])&&eq(r,crop[m])&&eq(r,st.accepted_dependency_bindings[m]));for(const d of r.imports.filter(x=>x.startsWith("P196.")))ck("required import closure "+m+" -> "+d,!!req.records[d]);}
ck("exact staging/input closure records",Object.keys(st.accepted_dependency_bindings).length===100&&st.accepted_dependency_count===100&&eq(J("input_closure").records,req.records));
ck("exact three target order/counts",eq(plan.target_order,pk.target_order)&&eq(Object.keys(plan.modules),pk.target_order)&&eq(plan.scope.endpoint_counts,[5,3,3])&&f.target_count===3&&f.proof_modules===3&&f.printed_endpoints===11&&f.required_project_dependencies===100&&st.selected_target_count===3&&st.selected_endpoint_count===11);
ck("failed235 absent and Crop input-only",plan.scope.pending_external_source_dependencies.length===0&&!plan.target_order.some(x=>/SevenEightPrefixExclusion/.test(x))&&plan.scope.accepted_Crop_dependency_count===0&&plan.scope.accepted_Crop_is_preserved_input_only===true);
const ancestors=[[],[pk.target_order[0]],[pk.target_order[0],pk.target_order[1]]];
for(let i=0;i<3;i++){
 const m=pk.target_order[i],src=pk.source_files[i],a=C.docs["source_"+i],api=J("source_"+i+"_api"),peer=J("source_"+i+"_peer"),deps=J("source_"+i+"_dependencies"),desc=J("source_descriptor").targets[i];
 ck("exact reviewed source "+m,a.pin.git_blob===C.config.expected_sources[i]&&a.pin.sha256===src.sha256&&a.pin.bytes===src.bytes&&eq(api.source,a.pin)&&eq(peer.source,a.pin));
 ck("actual source installation "+m,bound(base+"freeze/changed_files/"+src.path,a.pin));
 ck("exact plan target descriptor "+m,plan.modules[m].path===src.path&&plan.modules[m].sha256===a.pin.sha256&&plan.modules[m].bytes===a.pin.bytes&&eq(plan.modules[m].imports,src.imports)&&eq(plan.modules[m].endpoints,src.endpoints));
 ck("closed descriptor tuple "+m,desc.git_blob===a.pin.git_blob&&desc.sha256===a.pin.sha256&&desc.bytes===a.pin.bytes&&eq(desc.endpoints,src.endpoints));
 ck("literal imports "+m,eq([...a.text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),src.imports));
 ck("literal options "+m,eq(a.text.match(/^set_option .+$/gm)||[],src.options));
 let ns=null;const prints=[];for(const line of a.text.split("\n")){const n=line.match(/^namespace\s+(\S+)\s*$/);if(n)ns=n[1];if(/^end(?:\s+\S+)?\s*$/.test(line))ns=null;const x=line.match(/^#print axioms\s+(\S+)\s*$/);if(x)prints.push(x[1].includes(".")?x[1]:(ns?ns+".":"")+x[1]);}
 ck("literal ordered print endpoints "+m,eq(prints,src.endpoints));
 ck("exact pending ancestors "+m,eq(plan.scope.exact_pending_ancestors[m],ancestors[i])&&eq(desc.pending_same_cohort,ancestors[i]));
 ck("genuine review exact current binding "+m,peer.status===pk.current_source_reviews[m].peer_status&&(peer.compiled===false||peer.scope?.compiled===false)&&eq(peer.packet??peer.source_packet,C.docs["source_"+i+"_packet"].pin));
 ck("complete accepted source dependency records "+m,eq(deps.records??deps.original622_records,req.records));
 ck("complete target required names "+m,req.per_target[m].count===100&&eq([...req.per_target[m].names].sort(),Object.keys(req.records).sort())&&eq([...desc.required_project_dependency_names].sort(),Object.keys(req.records).sort()));
 for(const ty of pk.public_types.filter(x=>x.module===m)){ck("exact public type "+ty.endpoint,a.text.includes(ty.statement+" :=")&&eq(textPin(ty.statement),ty.statement_pin));const row=(api.public_types??api.public_endpoints).find(x=>x.name===ty.endpoint||x.qualified_name===ty.endpoint);ck("public API statement "+ty.endpoint,!!row&&(row.type??row.header)===ty.statement);}
 const accepted=new Set(),seen=new Set();const walk=x=>{if(seen.has(x))return;seen.add(x);const t=pk.source_files.find(y=>y.module===x);if(t){t.imports.forEach(walk);return;}if(!x.startsWith("P196."))return;if(!crop[x])throw Error("unresolved import "+x);accepted.add(x);crop[x].imports.forEach(walk);};walk(m);ck("independent exact100 import walk "+m,eq([...accepted].sort(),Object.keys(req.records).sort()));
}
ck("eleven complete public types",pk.public_types.length===11);
ck("54 writes and57 unique changed files",st.writes.length===54&&cf.files.length===57&&new Set(cf.files.map(x=>x.path)).size===57);
ck("saved staged path set exact",eq(T("evidence/freeze-staged-names.stdout.log").split("\0").filter(Boolean).sort(),cf.files.map(x=>x.path).sort()));
for(const x of cf.files){const y=files.get(base+"freeze/changed_files/"+x.path);ck("preserved frozen changed file "+x.path,!!y&&y.sha256===x.sha256&&y.bytes===x.bytes);}
for(const x of st.writes){const y=cf.files.find(y=>y.path===x.path);ck("staged write frozen exact "+x.path,!!y&&y.sha256===x.sha256&&y.bytes===x.bytes);}
ck("only three catalog changes beyond staged writes",eq(cf.files.filter(x=>!st.writes.some(y=>y.path===x.path)).map(x=>x.path),["docs/FILE_INDEX.md","docs/catalog/files.csv","docs/catalog/summary.json"]));
ck("only three active Lean source changes",eq(cf.files.filter(x=>x.path.startsWith("research/checkpoints/e8-prefix-certificate-recovery/sources/")&&x.path.endsWith(".lean")).map(x=>x.path).sort(),pk.source_files.map(x=>x.path).sort()));
for(const x of plan.left_seam_heads_crop623_staging.source_control_installations){const y=st.writes.find(y=>y.path===x.path);ck("exact control installation "+x.role,!!y&&y.sha256===x.sha256&&y.bytes===x.bytes);}
ck("staging source-only guards",["compiler_invoked","checker_invoked","intake_main_invoked","predicate_evaluated","source_commit_or_context_created","git_mutation","new_acceptance_claimed"].every(k=>st[k]===false)&&st.all_new_targets_uncompiled===true&&st.all_accepted_source_files_preserved===true);
for(const path of C.commandReceipts){const a=J(path);ck("saved command success "+path,a.status==="PASS"&&a.exit_code===0);for(const stream of["stdout.log","stderr.log"]){const b=a[stream],x=files.get(base+path.replace(/\.json$/,"."+stream));ck("saved command stream identity "+path+" "+stream,!!b&&!!x&&x.bytes===b.bytes&&x.sha256===b.sha256);}}
ck("final checkout clean",T("evidence/freeze-final-source-clean.stdout.log")===""&&T("evidence/freeze-frozen-source-clean.stdout.log")==="");
ck("no accepted proof repetition or new acceptance",plan.scope.accepted_sources_recompiled===false&&plan.scope.accepted_sources_replayed===false&&plan.scope.mathematical_acceptance_claimed===false&&plan.scope.P196_status==="UNDECIDED");
return{schema:"p196.e8-left-seam-heads-actual-source-semantic-checks.v1",checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),root_whole_audit_reused:{pin:P("root_whole"),checks:4867,not_repeated:true},compiled:false,accepted_new_endpoints:0};
}
