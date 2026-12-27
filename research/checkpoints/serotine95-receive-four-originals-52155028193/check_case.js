function checkFourReceivingCase(I,c,H) {
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const read=n=>JSON.parse(I.files[n].text),s=read("scope"),f=read("full_types"),u=read("union"),a=read("acceptance"),compact=read("compact_acceptance"),o=read("outcome"),b=read("bundle"),m=read("original_metadata"),t=read("template_case");
 const selected=["ThreeTenFourteenAcceptedContinuations","ThreeTenFourteenClockCompleteContinuations","ThreeTenFourteenFiveNineContinuations","SixteenNineSmallClockCompleteProfile"].map(n=>"P196.Actual196NongrowthAdjacency."+n);
 for(const [name,r] of Object.entries(I.files)){
  add("complete-input."+name,eq(H(r.text),r.pin));
  if(r.path_binding)add("actual-input-leaf."+name,r.path_binding.entry.sha===r.pin.git_blob&&r.path_binding.entry.size===r.pin.bytes&&r.path_binding.entry.mode==="100644"&&r.path_binding.entry.type==="blob"&&r.commit_metadata.sha===r.origin.commit);
 }
 add("exact-selection",eq(c.providers.map(p=>p.module),selected)&&eq(I.selection,selected));
 add("existing-case-schema",c.schema==="p196-original-group-receiving-case-v1"&&eq(Object.keys(c),Object.keys(t)));
 add("actual-retirement-parent",I.publication_parent.sha==="78d99ec0b534e8baaa4700620bbc76601a7a73ea");
 add("actual-original-identity",eq(a.identity,{head:"5201625dff12264b6dfcd178062872187a4351bf",run_id:52155028193,job_id:161274610555,run_attempt:1})&&c.case_id==="run-52155028193");
 add("ordinary-identity-agreement",eq(compact.identity,a.identity)&&o.head===a.identity.head&&o.run_id===a.identity.run_id&&o.job_id===a.identity.job_id&&o.attempt===a.identity.run_attempt);
 add("completed-original-metadata",m.run.id===a.identity.run_id&&m.run.head_sha===a.identity.head&&m.run.run_attempt===1&&m.run.status==="completed"&&m.run.conclusion==="failure"&&m.job.id===a.identity.job_id&&m.job.run_id===a.identity.run_id&&m.job.status==="completed"&&m.job.conclusion==="failure");
 add("saved-461-valid-partial",a.checks_passed===461&&a.checks_failed===0&&a.transcript_valid===true&&a.partial_acceptance_verified===true&&a.full_cohort_native_acceptance===false);
 add("complete-literal-acceptance",eq(compact.accepted,a.accepted)&&eq(c.original_accepted_records,a.accepted)&&a.accepted.length===4);
 add("exact-partition",eq(c.original_partition,a.partition)&&eq(a.partition.accepted,selected)&&eq(a.partition.failed,["P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineGrowthRefinement"])&&a.partition.incomplete_unaccepted.length===0&&a.partition.unattempted.length===0);
 add("failed-module-not-promoted",c.providers.every(p=>!a.partition.failed.includes(p.module))&&c.original_conclusion==="failure"&&c.full_cohort_acceptance_present===false);
 add("original-five-full8-15-104",s.targets.length===5&&s.new_module_count===5&&s.new_endpoint_count===8&&s.new_native_stages===15&&s.old_module_count===104&&f.new_module_count===5&&f.new_endpoint_count===8);
 add("complete-frozen-scope",eq(c.original_scope,s)&&eq(c.original_scope_pin,I.files.scope.pin)&&H(JSON.stringify(s)).sha256===a.supplied_scope_compact_json_sha256);
 add("complete-frozen-types",H(JSON.stringify(f)).sha256===a.supplied_full_types_compact_json_sha256&&f.modules.length===5);
 add("actual-original-source-core",c.original_source_packet_commit==="fee4c03eaaafd5f37adf4ff46402364a8a9239e5"&&c.original_source_packet_commit===s.source_commit&&o.source_commit===s.source_commit);
 add("original104-preserved",u.provider_count===104&&u.providers.length===104&&c.original_old_module_count===104&&eq(c.expected_old_objects,Object.fromEntries(u.providers.map(p=>[p.module,pair(p.object)]))));
 add("exact-original-context",c.dependency_context_sha256==="d259e84800d8bff7efa3aa897d60008e2e51975c9cee962dbe3ce0553831e7ff"&&a.accepted.every(r=>r.dependency_context_sha256===c.dependency_context_sha256));
 add("terminal-and-parser-closed",c.original_terminal_latch===c.saved_parser_latch&&c.saved_parser_latch==="CLOSED_SPENT1"&&o.original_terminal_latch==="CLOSED_SPENT1"&&o.original_parser_latch==="CLOSED_SPENT1");
 add("unrequested-owner-latch",c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1&&b.status==="UNREQUESTED0"&&b.owner==="Root95"&&b.original_requests===0&&b.maximum_original_requests===1&&o.original_bundle_latch==="UNREQUESTED0");
 add("zip-exact",c.original.artifact_id===17994600286&&c.original.zip_bytes===10672807&&c.original.zip_sha256==="93a744590200cb8e2200d9b7120ac6070daa1fe33e2e93e724c346360842b233"&&b.artifact.id===c.original.artifact_id&&b.artifact.digest==="sha256:"+c.original.zip_sha256&&b.artifact.size_in_bytes===c.original.zip_bytes);
 add("raw-tar-exact",c.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz"&&c.original.tar_bytes===10721914&&c.original.tar_sha256==="db58f242bca206cfaf5b575ad0041058f99a8744fe365e735a1e3e4680999861");
 add("terminal-body-excluded",!Object.values(I.files).some(r=>r.origin.path.endsWith(".log"))&&I.process_boundary.original_endpoint_requests===0&&I.process_boundary.original_parser_invocations===0);
 add("literal-validator",I.files.validator.pin.git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 add("literal-official-runtime",eq(c.runtime,t.runtime)&&c.runtime.address_space_limit_bytes===8589934592&&c.runtime.max_native_wall_seconds===1200&&c.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&c.runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 add("strict-source-runtime-unchanged",I.files.controller.text.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&I.files.controller.text.includes("CAP=8*1024**3")&&I.files.controller.text.includes("BUDGET=1200"));
 const available=new Map(u.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}])),sourceMap=Object.fromEntries(s.targets.map(p=>[p.module,p.source_sha256])),paths=Object.values(c.shared_member_paths);
 for(const [i,p] of c.providers.entries()){
  const target=s.targets[i],record=a.accepted[i],number=String(i+1).padStart(2,"0"),stem=p.module.replace(/\./g,"/"),tag="provider"+(i+1)+".";
  add(tag+"original-position",p.module===selected[i]&&target.module===p.module&&p.original_target_index===i+1);
  add(tag+"source-pin",eq(p.source,I.files["source_"+(i+1)].pin)&&p.source.bytes===target.source_bytes&&p.source.sha256===target.source_sha256&&p.source.git_blob===target.source_git_blob);
  add(tag+"audit-pin",eq(p.audit,I.files["audit_"+(i+1)].pin)&&p.audit.bytes===target.audit_bytes&&p.audit.sha256===target.audit_sha256&&p.audit.git_blob===target.audit_git_blob);
  add(tag+"source-authority",eq(p.source_authority,{commit:target.source_origin_commit,path:target.source_origin_path,...p.source}));
  add(tag+"audit-authority",eq(p.audit_authority,{commit:target.audit_origin_commit,path:target.audit_origin_path,...p.audit}));
  add(tag+"literal-accepted-record",eq(record,p.accepted_record)&&record.status==="STANDALONE_ACCEPTED_MODULE"&&record.source_commit===a.identity.head&&record.original_source_packet_commit===s.source_commit);
  add(tag+"source-object-acceptance",record.source_bytes===p.source.bytes&&record.source_sha256===p.source.sha256&&eq(record.object,p.object));
  add(tag+"complete-public-types",eq(p.full_type,f.modules[i])&&eq(p.endpoints,target.endpoints)&&eq(p.endpoints,record.endpoints)&&p.endpoints.length===[1,2,1,2][i]&&record.explicit_imported_types===p.endpoints.length);
  add(tag+"all-axioms",eq(Object.keys(record.observed_axioms),p.endpoints)&&Object.values(record.observed_axioms).every(xs=>xs.length===new Set(xs).size&&xs.every(x=>["Classical.choice","Quot.sound","propext"].includes(x))));
  add(tag+"source-imports",eq(p.imports,[...I.files["source_"+(i+1)].text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))&&eq(p.imports,target.imports));
  add(tag+"topological-dependency-tuples",eq(Object.keys(p.direct_dependency_pins),p.imports)&&p.imports.every(dep=>available.has(dep)&&eq(p.direct_dependency_pins[dep],available.get(dep))));
  add(tag+"no-synthetic-canonical-authority",p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&record.canonical_replay_key===null&&record.trace===null&&record.canonical_verifier_invoked===false&&record.ledger_written===false&&record.old_module_builds===0&&record.old_module_replays===0&&record.old_mathematical_credit===0);
  const expectedPaths={source:"actual-target-files/"+stem+".lean",object:"actual-target-files/"+stem+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json",compile_receipt:"stages/"+number+"-compile.json",replay_receipt:"stages/"+number+"-replay.json",audit_receipt:"stages/"+number+"-audit.json"};
  add(tag+"exact-seven-member-paths",eq(p.member_paths,expectedPaths));paths.push(...Object.values(p.member_paths));
  add(tag+"no-parser-added-name-in-raw-receipts",eq(p.saved_stage_records,[]));
  add(tag+"three-pinned-receipts",record.stage_receipts.length===3&&record.stage_receipts.every((r,j)=>r.name===number+"-"+["compile","replay","audit"][j]&&r.status==="PASS"&&/^[0-9a-f]{64}$/.test(r.sha256)));
  const before=Object.fromEntries(s.targets.map((row,j)=>[row.module,j<i?a.accepted.find(x=>x.module===row.module)?.object??null:null])),after={...before,[p.module]:p.object};
  for(const kind of ["compile","replay","audit"]){
   const stage=a.stages.find(x=>x.name===number+"-"+kind),st=tag+kind+".";
   add(st+"pass",stage?.status==="PASS"&&stage.module===p.module&&stage.kind===kind&&stage.returncode===0&&stage.failure===null&&stage.warning_seen===false&&stage.timed_out===false&&stage.interrupted===false);
   add(st+"all-five-source-hashes",eq(stage.source_hashes_before,sourceMap)&&eq(stage.source_hashes_after,sourceMap));
   add(st+"same-original-object",eq(stage.object_hashes_before,kind==="compile"?before:after)&&eq(stage.object_hashes_after,after));
   add(st+"exact-context-and-direct-objects",stage.dependency_context_sha256===c.dependency_context_sha256&&eq(stage.direct_dependency_bindings,Object.fromEntries(p.imports.map(dep=>[dep,available.get(dep).object]))));
   const lean="/home/runner/work/_temp/r95-affine-nine-consumers-work/runtime-extraction/runtime/toolchain/bin/lean";
   const command=kind==="compile"?[lean,...c.runtime.flags,"-o",stem+".olean",stem+".lean"]:kind==="replay"?[record.checker.path,"-v",p.module]:[lean,...c.runtime.flags,"ImportedAudit"+(i+1)+".lean"];
   add(st+"official-command-and-cap",eq(stage.command,command)&&stage.cwd===c.runtime.context_path&&stage.address_space_limit_bytes===c.runtime.address_space_limit_bytes&&stage.cpu_affinity.length===1);
   add(st+"original-thread-and-time-caps",stage.environment.LEAN_NUM_THREADS==="1"&&stage.environment.KERNEL_REPLAY_JOBS==="1"&&stage.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&["elapsed_seconds","aggregate_wall_seconds"].every(k=>Number.isFinite(stage[k])&&stage[k]>=0&&stage[k]<=c.runtime.max_native_wall_seconds)&&/^[0-9a-f]{64}$/.test(stage.log_sha256));
  }
  available.set(p.module,{source:pair(p.source),object:pair(p.object)});
 }
 add("exact-six-full-original-endpoints",c.providers.reduce((n,p)=>n+p.endpoints.length,0)===6);
 add("exact31-safe-selected-members",c.selected_member_count===31&&paths.length===31&&new Set(paths).size===31&&paths.every(p=>!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>!x||x==="."||x==="..")));
 add("shared-member-names-literal",eq(c.shared_member_paths,t.shared_member_paths));
 add("exact-archive-byte-caps",c.limits.max_zip_bytes===10672807&&c.limits.max_zip_uncompressed_bytes===10721914&&c.limits.max_tar_gzip_bytes===10721914);
 add("measured-object-bound-above4MiB",c.limits.max_object_bytes===4572216&&c.limits.max_object_bytes>4194304&&c.limits.max_object_bytes===Math.max(...c.providers.map(p=>p.object.bytes)));
 add("exact-bounded-selected-aggregate",c.limits.max_selected_total_bytes===28959822&&c.limits.max_selected_total_bytes===c.providers.reduce((n,p)=>n+p.source.bytes+p.audit.bytes+p.object.bytes,0)+19*1048576);
 add("metadata-and-decompression-guards-literal",c.limits.max_metadata_bytes===1048576&&c.limits.max_zip_members===32&&c.limits.max_tar_members===4096&&c.limits.max_total_uncompressed_bytes===134217728);
 add("own-separate-output-prefix",c.output_prefix===I.output_prefix&&I.output_prefix==="research/checkpoints/serotine95-received-four-originals-52155028193");
 add("author-operations-zero",Object.values(I.process_boundary).every(v=>v===0));
 return {schema:"p196-four-originals-case-author-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,qualification:"Saved ordinary metadata and exact source/audit bindings only; no original acquisition, original parser replay, native or accepted-proof execution."};
}