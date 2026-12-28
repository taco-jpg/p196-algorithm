function verifySeventhResultCollector(i,H,G,parse,derive){
const checks=[];const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const ck=(label,ok,evidence=null)=>checks.push({label,pass:!!ok,evidence});
const cfg=i.config,d=i.derived,inv=i.inverse;
ck("fixed.parent",i.parent.sha===cfg.fixed_parent.commit&&i.parent.tree.sha===cfg.fixed_parent.tree);
ck("generator.full_reconstruction",eq(derive(i.generator_inputs,G),d));
for(const role of ["publisher","workflow"]){
 let text=i.generator_inputs["baseline_"+role];
 ck(role+".baseline_identity",eq(G.textPin(text),inv.baseline[role]));
 for(let n=0;n<inv.groups[role].length;n++){
  const x=inv.groups[role][n],positions=[];let at=0;
  while((at=text.indexOf(x.before,at))>=0){positions.push(at);at+=x.before.length;}
  ck(role+".group."+n+".positions",eq(positions,x.positions_utf16)&&positions.length===x.count&&x.count>0);
  ck(role+".group."+n+".before_hash",eq(G.textPin(text),x.before_source));
  for(let z=positions.length-1;z>=0;z--)text=text.slice(0,positions[z])+x.after+text.slice(positions[z]+x.before.length);
  ck(role+".group."+n+".after_hash",eq(G.textPin(text),x.after_source));
 }
 ck(role+".forward",text===d[role]&&eq(G.textPin(text),inv.current[role]));
 for(let n=inv.groups[role].length-1;n>=0;n--){
  const x=inv.groups[role][n],positions=x.positions_utf16.map((p,j)=>p+j*(x.after.length-x.before.length));
  ck(role+".reverse."+n+".before_hash",eq(G.textPin(text),x.after_source));
  for(let z=positions.length-1;z>=0;z--){const p=positions[z];ck(role+".reverse."+n+"."+z+".literal",text.slice(p,p+x.after.length)===x.after);text=text.slice(0,p)+x.before+text.slice(p+x.after.length);}
  ck(role+".reverse."+n+".after_hash",eq(G.textPin(text),x.before_source));
 }
 ck(role+".reverse_complete",text===i.generator_inputs["baseline_"+role]);
}
ck("literal.group_counts",inv.groups.publisher.length===9&&inv.groups.workflow.length===5);
ck("literal.publisher_regions",inv.groups.publisher.reduce((s,g)=>s+g.count,0)===11);
ck("literal.workflow_regions",inv.groups.workflow.reduce((s,g)=>s+g.count,0)===14);
const old=parse(i.generator_inputs.baseline_publisher,G),cur=parse(d.publisher,G);
ck("API.complete_count",old.length===11&&cur.length===11&&i.api.complete_declarations.length===11);
for(let n=0;n<11;n++){const a=old[n],b=cur[n],r=i.api.complete_declarations[n];
 ck("API."+b.name+".complete_baseline",eq(a,r.baseline));ck("API."+b.name+".complete_current",eq(b,r.current));
 ck("API."+b.name+".header",a.header===b.header&&r.headers_equal);
 ck("API."+b.name+".containment",b.start_utf16<b.header_end_utf16&&b.header_end_utf16<=b.end_utf16);
 ck("API."+b.name+".body_identity",b.name==="main"?!r.complete_body_equal:a.definition===b.definition&&r.complete_body_equal);
}
ck("API.main_only_changed",eq(i.api.declaration_summary,{definitions:11,unchanged_headers:11,unchanged_complete_bodies:10,changed_bodies:["main"]}));
for(const [role,text]of[["baseline",i.generator_inputs.baseline_publisher],["current",d.publisher]]){
 const r=i.api.complete_archive_loop[role];ck("archive."+role+".span",text.slice(r.start_utf16,r.end_utf16)===r.text&&eq(G.textPin(r.text),r.pin));
}
ck("archive.whole_loop_unchanged",i.api.complete_archive_loop.baseline.text===i.api.complete_archive_loop.current.text);
ck("archive.receipt_first",cfg.archives.length===2&&cfg.archives[0].id===18058317775&&cfg.archives[1].id===18059406111&&cfg.archives[0].id<cfg.archives[1].id&&d.publisher.includes("for aid in sorted(EXPECTED):"));
const guards=[
'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
'assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"',
'assert original["status"] == "completed" and original["conclusion"] == "success"',
'assert jobs["jobs"][0]["conclusion"] == "success"',
'assert path in ("/git/blobs", "/git/trees")',
'assert path.startswith(("/actions/", "/git/commits/"))',
'assert len(data) == size and sha(data) == digest',
'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
'signal.setitimer(signal.ITIMER_REAL, 1200)',
'assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED',
'assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1',
'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
'assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts',
'assert name not in names and "\\\\" not in name and "\\0" not in name',
'if origin.get("opaque_original_zip"): text = None',
'FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY','"commit_writes": 0, "ref_writes": 0',
'"proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0',
'TOKEN = os.environ.pop("GH_TOKEN")','finally:\n        TOKEN = None'
];for(const s of guards)ck("guard."+s,d.publisher.includes(s)&&i.generator_inputs.baseline_publisher.includes(s));
ck("archive.first_flush_before_parse",d.publisher.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<d.publisher.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
const wfGuards=["permissions:\n  contents: write\n  actions: read","cancel-in-progress: false","timeout-minutes: 30","fetch-depth: 1","persist-credentials: false","sparse-checkout-cone-mode: false","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","timeout --signal=TERM --kill-after=30s 1260s","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']"];
for(const s of wfGuards)ck("workflow.guard."+s,d.workflow.includes(s)&&i.generator_inputs.baseline_workflow.includes(s));
ck("workflow.publisher_byte_guard",d.workflow.includes("assert p.stat().st_size == "+d.pins.publisher.bytes));
ck("workflow.publisher_SHA_guard",d.workflow.includes("'"+d.pins.publisher.sha256+"'"));
ck("workflow.only_sparse_publisher",d.workflow.match(/sparse-checkout: \|\n\s+([^\n]+)\n\s+sparse-checkout-cone-mode: false/)?.[1]==="/"+cfg.control_directory+"/publish_original_artifacts.py");
const t=i.terminal;
for(const [key,val]of[["id",cfg.producer.run],["head_sha",cfg.producer.head],["head_branch",cfg.producer.branch],["path",cfg.producer.workflow],["run_attempt",1],["status","completed"],["conclusion","success"]])ck("producer.run."+key,t.run[key]===val);
ck("producer.commit",i.producer_commit.sha===cfg.producer.head&&i.producer_commit.tree.sha===cfg.producer.tree);
ck("producer.job",t.jobs.jobs.length===1&&t.jobs.jobs[0].id===cfg.producer.job&&t.jobs.jobs[0].conclusion==="success");
for(const name of ["PhaseNineSeventh and two endpoints through the unchanged strict gate","Preserve original successful or failed native result","Upload complete new gate and preservation evidence","Preserve small actual upload receipt","Require gate, preservation and both archive actions"])ck("producer.step."+name,t.jobs.jobs[0].steps.some(s=>s.name===name&&s.conclusion==="success"));
for(let n=0;n<2;n++){const a=cfg.archives[n],z=t.selected[n];for(const key of ["id","bytes","sha256","name","order"])ck("archive."+n+"."+key,z[key]===a[key]);
 ck("archive."+n+".original_exclusive",z.request_state==="UNREQUESTED_ROOT_EXCLUSIVE");
 ck("archive."+n+".metadata",z.metadata.id===a.id&&z.metadata.size_in_bytes===a.bytes&&z.metadata.digest==="sha256:"+a.sha256&&!z.metadata.expired&&z.metadata.workflow_run.id===cfg.producer.run&&z.metadata.workflow_run.head_sha===cfg.producer.head);
 ck("archive."+n+".literal",d.publisher.includes(a.id+": ("+a.bytes+', "'+a.sha256+'", "'+a.label+'")'));
 ck("archive."+n+".producer_name",i.producer_workflow.includes("name: "+a.name.replace("-"+cfg.producer.run+"-1","-${{ github.run_id }}-${{ github.run_attempt }}")));
}
ck("producer.ownlog_consumed",t.ownlog_status==="CONSUMED_FOREVER"&&i.contract.producer_ownlog==="CONSUMED_FOREVER");
ck("producer.receipt_span",i.producer_workflow.slice(i.api.producer_receipt_contract.start_utf16,i.api.producer_receipt_contract.end_utf16)===i.api.producer_receipt_contract.text);
for(const s of ["VERIFIED_NEW_GATE_RETAINED","GATE_OUTCOME","PACKAGE_OUTCOME","ARCHIVE_OUTCOME","ACTUAL_ARTIFACT_ID","ACTUAL_ARTIFACT_DIGEST","original622_recompiled=False","original622_replayed=False"])ck("producer.receipt_field."+s,i.api.producer_receipt_contract.text.includes(s));
ck("baseline.executed_success",i.baseline_terminal.run.id===cfg.baseline.run&&i.baseline_terminal.run.head_sha===cfg.baseline.head&&i.baseline_terminal.run.conclusion==="success"&&i.baseline_terminal.run.run_attempt===1);
ck("baseline.commit",i.baseline_commit.sha===cfg.baseline.head&&i.baseline_commit.tree.sha===cfg.baseline.tree);
for(const [role,binding,expect]of [["baseline",i.baseline_binding,{[cfg.baseline.publisher_path]:cfg.baseline.publisher,[cfg.baseline.workflow_path]:cfg.baseline.workflow}],["producer",i.producer_binding,{[cfg.producer.workflow]:G.textPin(i.producer_workflow).git_blob,"research/ci/e8_phase_nine_seventh_carry625_native02_v1/wrapper_plan.json":G.textPin(i.producer_outer_text).git_blob,"research/ci/e8_phase_nine_seventh_carry625_native02_v1/run_native.py":"7cd1024cf4de871257d48297e7b4b18151a69415"}]]){
 ck(role+".deployed.no_missing",binding.missing.length===0);
 for(const[path,sha]of Object.entries(expect))ck(role+".deployed."+path,binding.leaves[path]?.sha===sha&&binding.leaves[path]?.mode==="100644");
 for(const[sha,node]of Object.entries(binding.nodes))ck(role+".canonical_node."+sha,node.sha===sha&&!node.truncated&&G.treeHash(node.tree)===sha);
}
const o=JSON.parse(i.producer_outer_text),r=i.required105,p=i.frozen_plan;
ck("scope.one_module_two_endpoints",o.proof.target_count===1&&o.proof.endpoint_count===2&&eq(o.proof.endpoint_counts,[2])&&Object.keys(p.modules).length===1);
ck("scope.target_order",eq(o.proof.target_order,p.target_order)&&p.target_order[0]==="P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile");
ck("scope.exact_source",G.textPin(i.source_text).git_blob===cfg.scope.source&&o.scope.mathematical_sources[0].git_blob===cfg.scope.source);
ck("scope.endpoints",eq(i.contract.new_targets.endpoints,o.scope.mathematical_sources[0].endpoints)&&i.contract.new_targets.endpoints.length===2);
ck("scope.current_plan_identity",eq(G.textPin(i.frozen_plan_text),i.contract.new_targets.actual_source_plan)&&o.proof.plan_sha256===G.textPin(i.frozen_plan_text).sha256);
ck("scope.Sixth625",o.accepted_input.pairs===625&&eq(o.accepted_input,i.contract.accepted_input.contract));
ck("scope.required105.identity",eq(G.textPin(i.required105_text),i.contract.required_records));
ck("scope.required105.count",r.count===105&&Object.keys(r.records).length===105);
const names=Object.keys(r.records).sort();
ck("scope.required105.exact_names",eq(names,[...o.scope.required_project_dependency_names].sort())&&eq(names,[...p.phase_nine_seventh_carry625_staging.accepted_dependency_names].sort()));
for(const name of names){const v=r.records[name];ck("record."+name+".full_fields",typeof v.source==="string"&&typeof v.object==="string"&&/^[0-9a-f]{64}$/.test(v.source_sha256)&&/^[0-9a-f]{64}$/.test(v.object_sha256)&&Array.isArray(v.imports)&&!!v.provenance);ck("record."+name+".import_closure",v.imports.every(x=>!x.startsWith("P196.")||Object.hasOwn(r.records,x)));}
ck("scope.inventory_order_qualified",i.contract.accepted_input.inventory_order_qualification.includes("alphabetical"));
ck("scope.no_map_union",!r.input_union&&!r.canonical_map_created&&o.scope.other_distinct_input_maps_not_merged===true);
ck("scope.no_accepted_reproof",r.accepted_sources_recompiled===false&&r.accepted_sources_replayed===false&&o.scope.accepted_sources_recompiled===false&&o.scope.accepted_objects_replayed===false);
ck("scope.no_pending_provider",r.pending_external_source_dependencies.length===0&&p.scope.pending_external_source_dependencies.length===0);
ck("scope.only_preservation",i.contract.new_theorem_admission===null&&i.contract.new_runtime_map===null&&i.contract.result_tree===null&&i.contract.original_downloads_by_author===0);
const failed=checks.filter(x=>!x.pass);return{schema:"p196.e8-seventh-native02-first-result-collector01.static-checks.v1",status:failed.length?"FAIL":"PASS",checks,summary:{passed:checks.length-failed.length,failed:failed.length,total:checks.length},source_proof_repeated:false,compiler_invoked:false,originals_requested:false,opaque_bodies_read:false,refs_written:false};
}
