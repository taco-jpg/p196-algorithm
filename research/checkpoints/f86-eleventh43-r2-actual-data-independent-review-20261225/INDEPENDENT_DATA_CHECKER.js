function canon(v){if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}

function verifyActualCustody(input) {
  const checks=[];
  function ck(check,passed){checks.push({check,passed:!!passed});if(!passed)throw Error(check);}
  function eq(a,b){return canon(a)===canon(b);}
  const b=input.bodies, rows=input.bindings, byPath=Object.fromEntries(rows.map(x=>[x.path,x]));
  const j=p=>JSON.parse(b[p]), target=j("TARGET_BINDINGS.json"), v=j("DATA_VERIFICATION.json");
  const native=j("selected_originals/r64-eight17-eleventh-native/evidence/run.json");
  const root="research/checkpoints/f86-eleventh43-retry2-original-archive-custody-20261225/actual_51916256586_1";
  const commit="f4ff8a053b57dd1362899579f9dc40cc27cca0ae";
  ck("43 distinct whole current file reads",rows.length===43&&Object.keys(byPath).length===43);
  ck("complete current subtree nontruncated",input.tree.truncated===false&&input.tree.sha==="e2356173017d3c28a46d9966aae8ece2a7409e4b");
  ck("independently reconstructed43-body raw Git subtree",input.reconstructed.computed_tree===input.tree.sha&&input.reconstructed.files===43);
  for(const r of rows){const t=input.tree.tree.find(x=>x.path===r.path);ck("current whole blob identity "+r.path,!!t&&t.type==="blob"&&t.mode===r.mode&&t.sha===r.git_blob_sha1&&t.size===r.bytes);}
  for(const g of [input.raw_commit,input.normal_commit])ck("exact custody raw/normal commit parent "+g.sha,g.sha===commit&&g.parents.length===1&&g.parents[0].sha===target.head);
  ck("exact custody raw tree",input.raw_commit.tree.sha==="3c720e9150c7ae432be0d6f149ac4864bba898d0");
  ck("exact43 additions only",input.normal_commit.files.length===43&&input.normal_commit.files.every(f=>f.status==="added"&&f.filename.startsWith(root+"/")&&byPath[f.filename.slice(root.length+1)]?.git_blob_sha1===f.sha));
  ck("actual collector source is exact approved whole code",b["COLLECTOR_SOURCE.py"]===input.approved_code);
  ck("actual collector inputs exact final reviewed activation",b["COLLECTOR_INPUTS.json"]===input.approved_inputs);
  ck("actual collector review exact genuine approval",b["COLLECTOR_REVIEW.json"]===input.approved_review);
  ck("actual target binding exact reviewed body",b["TARGET_BINDINGS.json"]===input.approved_target);
  ck("actual root joblog exact already spent original",b["ROOT_ORIGINAL_JOB_LOG.txt"]===input.approved_log);
  const current=j("COLLECTOR_INPUTS.json"), report=j("COLLECTOR_REVIEW.json");
  ck("enabled current collector exact source commit",current.enabled===true&&v.collector_source_commit==="f261c75befefe44785507ef7156c180777f371ac");
  ck("one original artifact attempt without retries",eq(j("ACQUISITION_ATTEMPT.json"),{artifact_id:17899850844,automatic_retries:0,job_log_requests:0,requests_attempted:1,run_id:51916256586}));
  const transfer=j("TRANSFER_RECEIPT.json");
  ck("one completed original transfer",transfer.original_artifact_requests===1&&transfer.completed_transfers===1&&transfer.job_log_requests===0);
  ck("transfer exact independently hashed original ZIP",eq(transfer.outer,input.outer.full_original));
  ck("outer contains exact inner member",input.outer.members.length===1&&input.outer.members[0].path===target.inner_member&&input.outer.members[0].bytes===input.inner.full_original.bytes&&input.outer.members[0].crc32===input.inner.full_original.crc32);
  ck("complete current inner1421 map",v.inner_members===1421&&input.inner.member_count===1421&&v.original_archive_member_map.length===1421);
  ck("independently hashed original inner/outer",eq(v.inner,input.inner.full_original)&&eq(v.outer,input.outer.full_original));
  ck("reviewed collector performed full member decompression and CRC checks",v.all_member_hashes_and_CRCs_checked===true);
  const savedChecks=j("DATA_CHECKS.json");
  ck("authentic prepublication28658-row snapshot",savedChecks.passed===28658&&savedChecks.checks.length===28658&&savedChecks.failed.length===0&&savedChecks.checks.every(x=>x.passed===true));
  ck("terminal28855 checks include publication checks",input.outcome.check_count===28855&&input.outcome.failed_checks===0&&input.outcome.exit_code===0&&input.outcome.publication.complete_blob_readbacks===43);
  ck("actual collector network operations remain bounded",eq(input.outcome.network,{metadata_requests:3,original_artifact_requests:1,original_artifact_completed_transfers:1,job_log_requests:0,git_reads:47,git_object_writes:63,ref_requests:0}));
  ck("no new proof/model or source process by collector",v.new_Lean_checker_controller_helper_model_processes===0&&input.outcome.new_Lean_checker_controller_helper_model_processes===0&&v.new_proof_acceptance_claimed===false&&v.native_acceptance===null);
  const ar=j("PROVIDER_ARTIFACT.json"),pr=j("PROVIDER_RUN.json"),pj=j("PROVIDER_JOB.json");
  ck("original provider artifact exact identity",ar.id===17899850844&&ar.workflow_run.id===51916256586&&ar.workflow_run.head_sha===target.head&&ar.size_in_bytes===input.outer.full_original.bytes&&ar.digest==="sha256:"+input.outer.full_original.sha256&&ar.expired===false);
  ck("original provider run actual terminal success",pr.id===51916256586&&pr.run_attempt===1&&pr.head_sha===target.head&&pr.status==="completed"&&pr.conclusion==="success");
  ck("original provider job actual terminal success",pj.id===160512746735&&pj.run_id===pr.id&&pj.run_attempt===1&&pj.head_sha===target.head&&pj.status==="completed"&&pj.conclusion==="success");
  const members=Object.fromEntries(v.original_archive_member_map.map(x=>[x.path,x]));
  for(const r of rows.filter(x=>x.path.startsWith("selected_originals/"))){const m=members[r.path.slice(19)];ck("selected exact original member "+r.path,!!m&&r.bytes===m.bytes&&r.sha256===m.sha256&&r.git_blob_sha1===m.git_blob_sha1);}
  const exported=j("selected_originals/"+target.export_member);
  ck("complete1420 exported rows and one manifest member",Object.keys(exported.members).length===1420&&v.manifest_members===1420&&members[target.export_member]);
  for(const [path,row] of Object.entries(exported.members)){const m=members[path];ck("original export member pin "+path,!!m&&m.bytes===row.bytes&&m.sha256===row.sha256);}
  ck("single original accepted-object omission remains explicit",exported.omitted_regular_files.length===1&&v.retained_omissions.length===1&&v.omitted_objects_reacquired===0&&v.original_bootstrap_files===1330&&v.exported_bootstrap_files===1329);
  ck("old physical roots were not newly rehashed",v.old_physical_roots_rehashed===false&&exported.old_import_roots_exported===false&&exported.runtime_binary_archive_exported===false);
  const readbacks=j("BLOB_READBACKS.json").completed_original_and_receipt_blob_readbacks;
  ck("42 pre-self readbacks, final43 explicit",readbacks.length===42&&input.outcome.publication.complete_blob_readbacks===43);
  for(const x of readbacks){const path=x.path.startsWith(root+"/")?x.path.slice(root.length+1):x.path;const r=byPath[path];ck("collector readback record "+path,!!r&&r.git_blob_sha1===(x.git_blob_sha1||x.sha));}
  for(const [p,f] of Object.entries(input.previous_projection)){const r=byPath["selected_originals/"+p];ck("archive equals previously independently recovered console "+p,!!r&&["bytes","sha256","git_blob_sha1"].every(k=>r[k]===f.identity[k]));}
  ck("native original status and precise43/1/1/3 scope",native.status==="passed"&&native.source_commit===target.head&&eq(native.scope,{accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3}));
  ck("only three new original native invocations",native.native_processes_started===3&&native.native_launch_attempts===3&&native.version_probes===0&&native.old_source_compilations===0&&native.old_replays===0&&native.canonical_key_updates===0&&native.canonical_activation===false);
  ck("exact target row",native.targets.length===1&&eq(native.targets[0],target.expected_success.target_record));
  ck("exact full source/audit pins",byPath["selected_originals/"+target.native_prefix+"lean/"+target.target.module.replaceAll(".","/")+".lean"].sha256===target.target.source_sha256&&byPath["selected_originals/"+target.native_prefix+"lean/Audits/OuterElevenTenEightSeventeenEleventhSupport.lean"].sha256===target.target.audit_sha256);
  ck("same original object decoded from current custody",eq(input.object,{bytes:2818176,sha256:"1d977dd0906bbb2c2635ebfed096ce875222b129c3bc331bd9b5abc369d8b55a",git_blob_sha1:"79074d2332667e534c8d45304dbb251188c78acc",crc32:"49e25e67"}));
  ck("exact original stage order",eq(native.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
  const objPath="P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenEleventhSupport.olean";
  function runtime(x,label){ck(label+" complete5151 receipt",x.status==="passed"&&x.actual_entries===5151&&x.declared_records===5145&&x.declared_regular_files===4672&&x.expected_records_sha256===x.actual_records_sha256&&x.expected_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&x.missing.length===0&&x.extra.length===0&&x.changed.length===0);}
  runtime(native.runtime_inventory_before_native,"before native");
  for(let i=0;i<3;i++){const s=native.stages[i],expected=target.expected_success.stages[i],post=s.postcheck;ck("actual original successful stage "+s.stage,s.status==="passed"&&s.returncode===0&&s.seconds<1200&&eq(s.command,expected.command)&&s.log_sha256===expected.log_sha256);ck("same object after "+s.stage,post.new_object_hashes[objPath]===input.object.sha256&&Object.keys(post.new_object_hashes).length===1);ck("all43 existing inputs exact after "+s.stage,post.status==="passed"&&post.accepted_import_count===43&&post.actual_link_count===43&&post.restored_objects.status==="passed"&&post.restored_objects.count===43&&post.failures.length===0&&post.mode_failures.length===0);runtime(post.runtime,s.stage);}
  ck("final complete guard exact",eq(native.latest_postcheck,native.stages[2].postcheck));
  ck("accepted43 original snapshots and links",Object.keys(native.accepted_import_snapshot).length===43&&Object.keys(native.accepted_import_links).length===43&&Object.entries(native.accepted_import_snapshot).every(([p,h])=>native.accepted_import_links[p].object_sha256===h));
  const intake=j("selected_originals/"+target.native_prefix+"evidence/imports/intake.json");
  ck("intake matches original43 snapshot, no native commands",intake.status==="passed"&&intake.modules.length===43&&intake.native_commands_run===0&&eq(intake.object_snapshot,native.accepted_import_snapshot));
  ck("full unchanged44-node source graph",Object.keys(native.source_graph).length===44&&eq(native.source_graph,target.expected_success.source_graph));
  ck("Lean4.19 and exact bounded resource contract",native.runtime.compiler_version.startsWith("Lean (version 4.19.0,")&&eq(target.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
  ck("unknown original compiler field retained as null",native.original_compiler_binary_sha256===null&&native.original_unknown_runtime_fields_preserved===true);
  ck("exact standard endpoint axioms",eq(native.targets[0].endpoint_axioms[target.endpoints.endpoint],["propext","Classical.choice","Quot.sound"]));
  const source=b["selected_originals/"+target.native_prefix+"lean/"+target.target.module.replaceAll(".","/")+".lean"],audit=b["selected_originals/"+target.native_prefix+"lean/Audits/OuterElevenTenEightSeventeenEleventhSupport.lean"];
  ck("complete17/14 original declaration retained",target.endpoints.original_binders===17&&target.endpoints.original_premises===14&&source.includes(target.endpoints.full_declaration+" := by"));
  ck("complete full literal33-tuple imported audit retained",target.endpoints.literal_support.length===33&&audit.includes("example\n"+target.endpoints.audit_literal_type+" :=\n")&&audit.includes("#print axioms "+target.endpoints.endpoint));
  ck("P196 remains undecided",v.P196_status==="UNDECIDED");
  return{status:"PASS_CURRENT_ACTUAL_ARCHIVE_AND_ORIGINAL_THREE_STAGE_EVIDENCE",checks,check_count:checks.length,failed_checks:0,accepted_original_endpoint:target.endpoints.endpoint,local_native_executions:0,original_endpoint_calls:0,new_models:0,qualifications:["Raw full archive hashes and central/local directory structures independently checked; full decompression/individual expanded-member CRCs attributed to the exact approved executed collector.","Physical old object/runtime roots are not exported; original complete guard receipts are authenticated without claiming fresh physical rehashes.","Exact original successful proof may be accepted separately; the archive collector itself did not admit a theorem.","Original null compiler-provenance field is preserved; actual runtime compiler SHA remains separately pinned."]};
}
