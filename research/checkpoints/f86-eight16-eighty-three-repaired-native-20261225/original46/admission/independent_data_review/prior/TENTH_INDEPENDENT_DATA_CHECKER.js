/* INACTIVE DATA-only acceptance checker prepared for original TenthR3.
 * Pure data functions: no network, filesystem, subprocess, Lean, model,
 * collector/controller/helper invocation, original endpoint or ref mutation.
 * Load exact ARCHIVE_DATA_CHECKER.js for pins/bytePin/treeFromFiles helpers.
 * Actual custody and root-approved activation inputs are mandatory.
 * Root alone can issue a separate acceptance record after successful review.
 */
function canon(v){if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}

function verifyActualTenthR3Custody(input) {
  const checks=[];
  function ck(check,passed){checks.push({check,passed:!!passed});if(!passed)throw Error(check);}
  function eq(a,b){return canon(a)===canon(b);}
  const b=input.bodies, rows=input.bindings, byPath=Object.fromEntries(rows.map(x=>[x.path,x]));
  const j=p=>JSON.parse(b[p]), target=j("TARGET_BINDINGS.json"), v=j("DATA_VERIFICATION.json");
  const native=j("selected_originals/r64-eight18-tenth-native/evidence/run.json");
  const root="research/checkpoints/f86-tenth44-retry3-original-archive-custody-20261225/actual_51925860684_1";
  const commit=input.custody_commit;
  ck("actual immutable custody supplied before review",input.phase==="ACTUAL_OUTPUT_READY_FOR_DATA_REVIEW"&&typeof commit==="string"&&/^[0-9a-f]{40}$/.test(commit)&&typeof input.custody_tree==="string"&&/^[0-9a-f]{40}$/.test(input.custody_tree)&&typeof input.custody_packet_tree==="string"&&/^[0-9a-f]{40}$/.test(input.custody_packet_tree));
  ck("actual root-approved activation supplied",typeof input.collector_activation_commit==="string"&&/^[0-9a-f]{40}$/.test(input.collector_activation_commit)&&typeof input.collector_review_commit==="string"&&/^[0-9a-f]{40}$/.test(input.collector_review_commit));
  ck("every current body independently hashed",rows.every(r=>{const raw=input.binary_bodies&&input.binary_bodies[r.path];const p=raw?bytePin(raw):typeof b[r.path]==="string"?pins(b[r.path]):null;return !!p&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1&&r.mode==="100644";}));
  ck("actual packet reconstructed directly from exact rows",treeFromFiles(rows).sha===input.custody_packet_tree);
  ck("43 distinct whole current file reads",rows.length===43&&Object.keys(byPath).length===43);
  ck("complete current subtree nontruncated",input.tree.truncated===false&&input.tree.sha===input.custody_packet_tree);
  ck("independently reconstructed43-body raw Git subtree",input.reconstructed.computed_tree===input.tree.sha&&input.reconstructed.files===43);
  for(const r of rows){const t=input.tree.tree.find(x=>x.path===r.path);ck("current whole blob identity "+r.path,!!t&&t.type==="blob"&&t.mode===r.mode&&t.sha===r.git_blob_sha1&&t.size===r.bytes);}
  for(const g of [input.raw_commit,input.normal_commit])ck("exact custody raw/normal commit parent "+g.sha,g.sha===commit&&g.parents.length===1&&g.parents[0].sha===target.head);
  ck("exact custody raw tree",input.raw_commit.tree.sha===input.custody_tree);
  ck("exact43 additions only",input.normal_commit.files.length===43&&input.normal_commit.files.every(f=>f.status==="added"&&f.filename.startsWith(root+"/")&&byPath[f.filename.slice(root.length+1)]?.git_blob_sha1===f.sha));
  ck("actual collector source is exact approved whole code",b["COLLECTOR_SOURCE.py"]===input.approved_code);
  ck("actual collector inputs exact final reviewed activation",b["COLLECTOR_INPUTS.json"]===input.approved_inputs);
  ck("actual collector review exact genuine approval",b["COLLECTOR_REVIEW.json"]===input.approved_review);
  ck("actual target binding exact reviewed body",b["TARGET_BINDINGS.json"]===input.approved_target);
  ck("actual root joblog exact already spent original",b["ROOT_ORIGINAL_JOB_LOG.txt"]===input.approved_log);
  const current=j("COLLECTOR_INPUTS.json"), report=j("COLLECTOR_REVIEW.json");
  ck("enabled current collector exact source commit",current.enabled===true&&v.collector_source_commit===input.collector_activation_commit);
  ck("one original artifact attempt without retries",eq(j("ACQUISITION_ATTEMPT.json"),{artifact_id:17904115978,automatic_retries:0,job_log_requests:0,requests_attempted:1,run_id:51925860684}));
  const transfer=j("TRANSFER_RECEIPT.json");
  ck("one completed original transfer",transfer.original_artifact_requests===1&&transfer.completed_transfers===1&&transfer.job_log_requests===0);
  ck("transfer exact independently hashed original ZIP",eq(transfer.outer,input.outer.full_original));
  ck("outer contains exact inner member",input.outer.members.length===1&&input.outer.members[0].path===target.inner_member&&input.outer.members[0].bytes===input.inner.full_original.bytes&&input.outer.members[0].crc32===input.inner.full_original.crc32);
  ck("complete current inner1599 map",v.inner_members===1599&&input.inner.member_count===1599&&v.original_archive_member_map.length===1599);
  ck("independently hashed original inner/outer",eq(v.inner,input.inner.full_original)&&eq(v.outer,input.outer.full_original));
  ck("reviewed collector performed full member decompression and CRC checks",v.all_member_hashes_and_CRCs_checked===true);
  const savedChecks=j("DATA_CHECKS.json");
  ck("authentic complete prepublication DATA snapshot",Array.isArray(savedChecks.checks)&&savedChecks.checks.length>0&&savedChecks.passed===savedChecks.checks.length&&savedChecks.failed.length===0&&savedChecks.checks.every(x=>x.passed===true));
  ck("actual terminal checks include publication checks",Number.isSafeInteger(input.outcome.check_count)&&input.outcome.check_count>=savedChecks.checks.length&&input.outcome.failed_checks===0&&input.outcome.exit_code===0&&input.outcome.publication.complete_blob_readbacks===43);
  ck("actual collector network operations remain bounded",eq(input.outcome.network,{metadata_requests:3,original_artifact_requests:1,original_artifact_completed_transfers:1,job_log_requests:0,git_reads:47,git_object_writes:63,ref_requests:0}));
  ck("no new proof/model or source process by collector",v.new_Lean_checker_controller_helper_model_processes===0&&input.outcome.new_Lean_checker_controller_helper_model_processes===0&&v.new_proof_acceptance_claimed===false&&v.native_acceptance===null);
  const ar=j("PROVIDER_ARTIFACT.json"),pr=j("PROVIDER_RUN.json"),pj=j("PROVIDER_JOB.json");
  ck("original provider artifact exact identity",ar.id===17904115978&&ar.workflow_run.id===51925860684&&ar.workflow_run.head_sha===target.head&&ar.size_in_bytes===input.outer.full_original.bytes&&ar.digest==="sha256:"+input.outer.full_original.sha256&&ar.expired===false);
  ck("original provider run actual terminal success",pr.id===51925860684&&pr.run_attempt===1&&pr.head_sha===target.head&&pr.status==="completed"&&pr.conclusion==="success");
  ck("original provider job actual terminal success",pj.id===160543566460&&pj.run_id===pr.id&&pj.run_attempt===1&&pj.head_sha===target.head&&pj.status==="completed"&&pj.conclusion==="success");
  const members=Object.fromEntries(v.original_archive_member_map.map(x=>[x.path,x]));
  for(const r of rows.filter(x=>x.path.startsWith("selected_originals/"))){const m=members[r.path.slice(19)];ck("selected exact original member "+r.path,!!m&&r.bytes===m.bytes&&r.sha256===m.sha256&&r.git_blob_sha1===m.git_blob_sha1);}
  const exported=j("selected_originals/"+target.export_member);
  ck("complete1598 exported rows and one manifest member",Object.keys(exported.members).length===1598&&v.manifest_members===1598&&members[target.export_member]);
  for(const [path,row] of Object.entries(exported.members)){const m=members[path];ck("original export member pin "+path,!!m&&m.bytes===row.bytes&&m.sha256===row.sha256);}
  ck("single original accepted-object omission remains explicit",exported.omitted_regular_files.length===1&&v.retained_omissions.length===1&&v.omitted_objects_reacquired===0&&v.original_bootstrap_files===1507&&v.exported_bootstrap_files===1506);
  ck("old physical roots were not newly rehashed",v.old_physical_roots_rehashed===false&&exported.old_import_roots_exported===false&&exported.runtime_binary_archive_exported===false);
  const readbacks=j("BLOB_READBACKS.json").completed_original_and_receipt_blob_readbacks;
  ck("42 pre-self readbacks, final43 explicit",readbacks.length===42&&input.outcome.publication.complete_blob_readbacks===43);
  for(const x of readbacks){const path=x.path.startsWith(root+"/")?x.path.slice(root.length+1):x.path;const r=byPath[path];ck("collector readback record "+path,!!r&&r.git_blob_sha1===(x.git_blob_sha1||x.sha));}
  for(const [p,f] of Object.entries(input.previous_projection)){const r=byPath["selected_originals/"+p];ck("archive equals previously independently recovered console "+p,!!r&&["bytes","sha256","git_blob_sha1"].every(k=>r[k]===f.identity[k]));}
  ck("native original status and precise44/1/1/3 scope",native.status==="passed"&&native.source_commit===target.head&&eq(native.scope,{accepted_inputs:44,new_modules:1,new_endpoints:1,native_stages:3}));
  ck("only three new original native invocations",native.native_processes_started===3&&native.native_launch_attempts===3&&native.version_probes===0&&native.old_source_compilations===0&&native.old_replays===0&&native.canonical_key_updates===0&&native.canonical_activation===false);
  ck("exact target row",native.targets.length===1&&eq(native.targets[0],target.expected_success.target_record));
  ck("exact full source/audit pins",byPath["selected_originals/"+target.native_prefix+"lean/"+target.target.module.replaceAll(".","/")+".lean"].sha256===target.target.source_sha256&&byPath["selected_originals/"+target.native_prefix+"lean/Audits/OuterElevenTenEightEighteenTenthSupport.lean"].sha256===target.target.audit_sha256);
  ck("same original object decoded from current custody",eq(input.object,{bytes:2828440,sha256:"ccc8fe55290b887ff464d02516c394dc522d755379d8bc5c6d1c409cc0b6638e",git_blob_sha1:"898ec78c7ea88aa3a354d0004eb296a8a08e380d",crc32:"006759ef"}));
  ck("exact original stage order",eq(native.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
  const objPath="P196/Actual196NongrowthAdjacency/OuterElevenTenEightEighteenTenthSupport.olean";
  function runtime(x,label){ck(label+" complete5151 receipt",x.status==="passed"&&x.actual_entries===5151&&x.declared_records===5145&&x.declared_regular_files===4672&&x.expected_records_sha256===x.actual_records_sha256&&x.expected_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&x.missing.length===0&&x.extra.length===0&&x.changed.length===0);}
  runtime(native.runtime_inventory_before_native,"before native");
  for(let i=0;i<3;i++){const s=native.stages[i],expected=target.expected_success.stages[i],post=s.postcheck;ck("actual original successful stage "+s.stage,s.status==="passed"&&s.returncode===0&&s.seconds<1200&&eq(s.command,expected.command)&&s.log_sha256===expected.log_sha256);ck("same object after "+s.stage,post.new_object_hashes[objPath]===input.object.sha256&&Object.keys(post.new_object_hashes).length===1);ck( "all44 existing inputs exact after "+s.stage,post.status==="passed"&&post.accepted_import_count===44&&post.actual_link_count===44&&post.restored_objects.status==="passed"&&post.restored_objects.count===44&&post.failures.length===0&&post.mode_failures.length===0);runtime(post.runtime,s.stage);}
  ck("final complete guard exact",eq(native.latest_postcheck,native.stages[2].postcheck));
  ck("accepted44 original snapshots and links",Object.keys(native.accepted_import_snapshot).length===44&&Object.keys(native.accepted_import_links).length===44&&Object.entries(native.accepted_import_snapshot).every(([p,h])=>native.accepted_import_links[p].object_sha256===h));
  const intake=j("selected_originals/"+target.native_prefix+"evidence/imports/intake.json");
  ck("intake matches original44 snapshot, no native commands",intake.status==="passed"&&intake.modules.length===44&&intake.native_commands_run===0&&eq(intake.object_snapshot,native.accepted_import_snapshot));
  ck("full unchanged45-node source graph",Object.keys(native.source_graph).length===45&&eq(native.source_graph,target.expected_success.source_graph));
  ck("Lean4.19 and exact bounded resource contract",native.runtime.compiler_version.startsWith("Lean (version 4.19.0,")&&eq(target.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
  ck("unknown original compiler field retained as null",native.original_compiler_binary_sha256===null&&native.original_unknown_runtime_fields_preserved===true);
  ck("exact standard endpoint axioms",eq(native.targets[0].endpoint_axioms[target.endpoints.endpoint],["propext","Classical.choice","Quot.sound"]));
  const source=b["selected_originals/"+target.native_prefix+"lean/"+target.target.module.replaceAll(".","/")+".lean"],audit=b["selected_originals/"+target.native_prefix+"lean/Audits/OuterElevenTenEightEighteenTenthSupport.lean"];
  ck("complete17/14 original declaration retained",target.endpoints.original_binders===17&&target.endpoints.original_premises===14&&source.includes(target.endpoints.full_declaration+" := by"));
  ck("complete full literal33-tuple imported audit retained",target.endpoints.literal_support.length===33&&audit.includes("example\n"+target.endpoints.audit_literal_type+" := by\n")&&audit.includes("#print axioms "+target.endpoints.endpoint));
  ck("current target is exact frozen candidate authority",pins(b["TARGET_BINDINGS.json"]).sha256==="7fe6e05d7efcfe7136c272dd34bfbf7887f28bdc2c24fd2fcfad495a704db030");
  ck("current collector code exact reviewed candidate",pins(b["COLLECTOR_SOURCE.py"]).sha256==="52d2eb4da55ef228b8b0fd07305efa1fc0d1c23602464bcee770329c19d8e018");
  ck("current saved joblog exact already spent original",pins(b["ROOT_ORIGINAL_JOB_LOG.txt"]).bytes===4474067&&pins(b["ROOT_ORIGINAL_JOB_LOG.txt"]).sha256==="67fcf1a5f92cde5fb1e1eaf35b79839f07709c6a6d5e22edabd07d8818d913a4");
  ck("current full 44 accepted authority exact",pins(input.accepted_manifest_text).sha256==="e4c5bdbf5e6524503f98e69bd08d3a8f2ebf604e9a1b857cbac5cde47df10e83");
  ck("current genuine collector approval",report.status==="PASS_TENTH44_R3_ORIGINAL_DATA_COLLECTOR_INACTIVE"&&current.review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&current.review.sha256===pins(b["COLLECTOR_REVIEW.json"]).sha256&&eq(Object.keys(current.review).sort(),["file","sha256"]));
  ck("source hash original full body",pins(source).bytes===30956&&pins(source).sha256==="90df13a6de2a0190e8cff95acaef0c49ccae284e26ae318b1ae7b115e6e07c7d");
  ck("audit hash original full body",pins(audit).bytes===2432&&pins(audit).sha256==="c6b889bb36ffe82e1c16823c37cdf30dfa5f021b1f51c971940841930330c7ea");
  ck("outer exact root metadata",input.outer.full_original.bytes===18736177&&input.outer.full_original.sha256==="7c2acc4dd548c5d8ac56906e15aa5f11aa1c6d2b55abe4614562e3e22dac76a6");
  ck("inner exact root console metadata",input.inner.full_original.bytes===19161446&&input.inner.full_original.sha256==="7b130aad23017a6604c16c9b630f852fcf92d796b37b666bb908169424306eec");
  ck("no extra source/object acquisition by custody",v.omitted_objects_reacquired===0&&v.original_joblog_provider_requests_by_collector===0&&v.old_physical_roots_rehashed===false);
  ck("publication exact actual input identities",input.outcome.publication.commit===commit&&input.outcome.publication.tree===input.custody_tree&&input.outcome.publication.subtree===input.custody_packet_tree&&input.outcome.publication.output_root===root&&input.outcome.publication.sole_parent===target.head&&input.outcome.publication.files===43&&input.outcome.publication.ref_updates===0);
  ck("successful current custody is not a partial transfer",v.status==="PASS_ORIGINAL_SUCCESSFUL_RUN_ARCHIVE_CUSTODY_DATA_ONLY"&&input.outcome.status===v.status&&v.partial_transfer_only!==true&&v.collector_error===undefined&&j("ARCHIVE_CHUNKS.json").outer_transfer_complete===true&&j("ARCHIVE_CHUNKS.json").partial_transfer_qualification===false);
  ck("both independently checked complete raw ZIP families",input.outer.status==="PASS_SAVED_RAW_ARCHIVE_HASH_AND_CENTRAL_DIRECTORY"&&input.inner.status==="PASS_SAVED_RAW_ARCHIVE_HASH_AND_CENTRAL_DIRECTORY"&&input.outer.chunks.length===5&&input.inner.chunks.length===5&&input.outer.member_count===1&&input.inner.member_count===1599);
  ck("full current console coverage exactly nine members",Object.keys(input.previous_projection).length===9);
  const memberKeys=Object.keys(members),exportKeys=Object.keys(exported.members);
  ck("no unexpected original ZIP member",memberKeys.length===1599&&eq(memberKeys.slice().sort(),exportKeys.concat([target.export_member]).sort()));
  ck("exact historical accepted-object omission",exported.omitted_regular_files.length===1&&eq(exported.omitted_regular_files[0],{path:target.expected_omissions[0].export_path,reason:target.expected_omissions[0].reason})&&!members[target.expected_omissions[0].export_path]);
  const exportedBootstrap=memberKeys.filter(p=>p.startsWith(target.bootstrap_prefix));
  ck("complete exported bootstrap extent",target.bootstrap_files.length===1507&&exportedBootstrap.length===1506);
  for(const r of target.bootstrap_files){const p=target.bootstrap_prefix+r.path,m=members[p];if(p===target.expected_omissions[0].export_path){ck("historical omitted body identity exact",r.sha256===target.expected_omissions[0].original_provider.sha256&&r.bytes===target.expected_omissions[0].original_provider.bytes&&r.git_blob_sha1===target.expected_omissions[0].original_provider.git_blob);}else ck("every original bootstrap body exact "+r.path,!!m&&m.bytes===r.bytes&&m.sha256===r.sha256&&m.git_blob_sha1===r.git_blob_sha1&&m.zip_unix_mode===420&&r.mode==="100644");}
  const accepted=JSON.parse(input.accepted_manifest_text);
  ck("exact current accepted-input count",Array.isArray(accepted.imports)&&accepted.imports.length===44);
  for(const r of accepted.imports){const p=r.module.replaceAll(".","/")+".olean";ck("original accepted object receipt "+r.module,native.accepted_import_snapshot[p]===r.object.sha256&&native.accepted_import_links[p].object_sha256===r.object.sha256);}
  ck("native entire recorded runtime equals original contract",eq(native.runtime,target.runtime)&&eq(native.project_lean_roots,target.expected_success.project_lean_roots)&&eq(native.lean_path,target.expected_success.lean_path));
  ck("trace and canonical key nulls preserved",native.targets[0].trace_sha256===null&&native.targets[0].canonical_replay_key===null);
  const actualSourceMember=members[target.native_prefix+"lean/"+target.target.module.replaceAll(".","/")+".lean"],actualAuditMember=members[target.native_prefix+"lean/Audits/OuterElevenTenEightEighteenTenthSupport.lean"],actualObjectMember=members[target.expected_success.object.path];
  ck("new original source/audit/object exact modes",actualSourceMember.zip_unix_mode===420&&actualAuditMember.zip_unix_mode===420&&actualObjectMember.zip_unix_mode===420);
  ck("exact native stage durations preserved",native.stages.every((s,i)=>s.seconds===target.expected_success.stages[i].seconds));
  const allowed=["propext","Classical.choice","Quot.sound"];
  for(const kind of ["compile","imported_audit"]){const log=b["selected_originals/"+target.expected_success.logs[kind].path],start=log.indexOf("depends on axioms: ["),end=log.indexOf("]",start);ck("one complete original axiom report "+kind,start>=0&&end>start&&log.indexOf("depends on axioms: [",start+1)<0&&!/sorryAx|\\badmit\\b/.test(log));const axioms=log.slice(start+"depends on axioms: [".length,end).split(",").map(x=>x.trim());ck("actual logged allowed axioms "+kind,eq(axioms,allowed));}
  ck("review has no automatic acceptance authority",input.acceptance_owner==="root64");
  ck("P196 remains undecided",v.P196_status==="UNDECIDED");
  return{status:"PASS_CURRENT_ACTUAL_ARCHIVE_AND_ORIGINAL_THREE_STAGE_EVIDENCE",checks,check_count:checks.length,failed_checks:0,candidate_original_endpoint:target.endpoints.endpoint,native_acceptance:null,acceptance_authorized:false,local_native_executions:0,original_endpoint_calls:0,new_models:0,qualifications:["Raw full archive hashes and central/local directory structures independently checked; full decompression/individual expanded-member CRCs attributed to the exact approved executed collector.","Physical old object/runtime roots are not exported; original complete guard receipts are authenticated without claiming fresh physical rehashes.","Exact original successful proof may be accepted separately; the archive collector itself did not admit a theorem.","Original null compiler-provenance field is preserved; actual runtime compiler SHA remains separately pinned."]};
}
