function verifyCollectorPacket(files, cfg, H) {
  const checks=[];
  const ck=(label,value,detail)=>{checks.push({check:label,passed:!!value,...(detail===undefined?{}:{detail})});if(!value)throw new Error(label);};
  const parse=p=>JSON.parse(files[p]);
  const cache=new Map(),pin=s=>{if(!cache.has(s))cache.set(s,H.textPin(s));return cache.get(s);};
  const canon=x=>JSON.stringify(x&&typeof x==="object"?(Array.isArray(x)?x.map(v=>JSON.parse(canon(v))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))]))):x);
  const eq=(a,b)=>canon(a)===canon(b);
  const source=files["collect_original.py"],workflow=files["WORKFLOW.yml"];
  const prior="prior/eleventh_r2_design/";
  const oldcfg=parse(prior+"INPUTS.json"),target=parse("TARGET_BINDINGS.json");
  const pins=parse("authority/TARGET_ACTUAL_PINS.json"),tree=parse("authority/TARGET_ACTUAL_PACKET_TREE.json");
  const oldreview=parse("prior/eleventh_r2_review/INDEPENDENT_CONTROL_REVIEW.json");
  const currentNativeReview=parse("authority/TARGET_CONTROL_REVIEW.json");
  const ex=parse("authority/PROJECTED_EXPORT.json"),run=parse("authority/PROJECTED_RUN.json");
  const imports=parse("authority/TARGET_ACCEPTED_IMPORTS.json"),runtime=parse("authority/TARGET_RUNTIME_MANIFEST.json");
  const r=parse("authority/ROOT_ACTUAL_RUN.json"),wrapper=parse("authority/ROOT_ACTUAL_JOBS.json"),artifacts=parse("authority/ROOT_ARTIFACT_METADATA.json");
  ck("inactive current contract",cfg.enabled===false&&cfg.schema==="p196-tenth44-r3-original-data-collector-v1");
  ck("honest current independent review pending",parse("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_INDEPENDENT_CONTROL_REVIEW"&&parse("INDEPENDENT_CONTROL_REVIEW.json").data_only_intake_approved===false);
  ck("two-field operative review descriptor",eq(Object.keys(cfg.review).sort(),["file","sha256"])&&cfg.review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&cfg.review.sha256===pin(files[cfg.review.file]).sha256);
  ck("exact fixed original run job artifact",cfg.original.run_id===51925860684&&cfg.original.job_id===160543566460&&cfg.original.attempt===1&&cfg.original.artifact_id===17904115978);
  ck("exact current original head and scope",cfg.original.head==="c6de548c2a708b6396e4b6ad13a557afb29feaf6"&&target.head===cfg.original.head&&eq(target.scope,{accepted_inputs:44,new_modules:1,new_endpoints:1,native_stages:3}));
  ck("root original log spent and artifact unacquired",eq(cfg.root_counters,{new_artifact_requests_before_collector:0,new_joblog_requests_before_collector:1,new_joblog_requests_by_collector:0}));
  ck("only one original artifact attempt and zero proof/log execution",eq(cfg.acquisition,oldcfg.acquisition)&&cfg.acquisition.artifact_endpoint_invocations===1&&cfg.acquisition.automatic_retries===0&&cfg.acquisition.job_log_requests===0&&cfg.acquisition.proof_execution===0);
  ck("all original DATA bounds unchanged",eq(cfg.bounds,oldcfg.bounds));
  ck("prior forbidden originals unchanged",eq(cfg.prior_originals,oldcfg.prior_originals));
  ck("all other originals forbidden",cfg.additional_scope_exclusions.all_original_runs_artifacts_and_logs_except_selected_artifact_forbidden===true);
  ck("same review finalization contract",eq(cfg.activation,oldcfg.activation));
  ck("current target descriptor exact",cfg.target_bindings.file==="TARGET_BINDINGS.json"&&cfg.target_bindings.sha256===pin(files["TARGET_BINDINGS.json"]).sha256);
  ck("workflow exact new route and packet",workflow.includes("branches: ["+cfg.proposed_branch+"]")&&workflow.includes("P196_DATA_PACKET: "+cfg.packet_root)&&cfg.workflow===".github/workflows/research-f86-tenth44-retry3-original-data-20261225.yml");
  ck("genuine baseline independent source/control approval",oldreview.status==="PASS_ELEVENTH43_R2_ORIGINAL_DATA_COLLECTOR_INACTIVE"&&oldreview.candidate.commit==="518b7b4b5a7b731d7a253a7c61aed3e842aa2234"&&oldreview.approved_code_sha256["collect_original.py"]===pin(files[prior+"collect_original.py"]).sha256);
  for(const [p,sha]of Object.entries(oldcfg.immutable_files))ck("exact preserved baseline immutable "+p,pin(files[prior+p]).sha256===sha);
  ck("complete90 historical baseline files",Object.keys(files).filter(p=>p.startsWith(prior)).length===90);
  ck("complete7 genuine baseline review files",Object.keys(files).filter(p=>p.startsWith("prior/eleventh_r2_review/")).length===7);
  const delta=parse("SOURCE_AND_WORKFLOW_DELTA.json");
  const forward=(s,groups)=>{for(const g of groups){ck("forward occurrence count "+g.label,g.occurrences.length===g.count);for(const q of [...g.occurrences].reverse()){ck("forward exact old span "+g.label+" "+q.before_offset,s.slice(q.before_offset,q.before_offset+g.before.length)===g.before);s=s.slice(0,q.before_offset)+g.after+s.slice(q.before_offset+g.before.length);}}return s;};
  const inverse=(s,groups)=>{for(const g of [...groups].reverse())for(const q of [...g.occurrences].reverse()){ck("inverse exact new span "+g.label+" "+q.after_offset,s.slice(q.after_offset,q.after_offset+g.after.length)===g.after);s=s.slice(0,q.after_offset)+g.before+s.slice(q.after_offset+g.after.length);}return s;};
  ck("exact45 collector groups",delta.source_groups.length===45);
  ck("exact2 workflow groups",delta.workflow_groups.length===2);
  ck("whole collector forward equality",forward(files[prior+"collect_original.py"],delta.source_groups)===source);
  ck("whole collector inverse equality",inverse(source,delta.source_groups)===files[prior+"collect_original.py"]);
  ck("whole workflow forward equality",forward(files[prior+"WORKFLOW.yml"],delta.workflow_groups)===workflow);
  ck("whole workflow inverse equality",inverse(workflow,delta.workflow_groups)===files[prior+"WORKFLOW.yml"]);
  ck("source import allowlist unchanged",eq(source.split("\n").filter(x=>/^(import|from) /.test(x)),files[prior+"collect_original.py"].split("\n").filter(x=>/^(import|from) /.test(x))));
  const expectedSentinels=[
    'with latch.open("xb") as stream:', 'os.fsync(stream.fileno())',
    'NETWORK["original_artifact_requests"] = 1', 'original_artifact_requests"] == 0',
    'headers = {"User-Agent": "p196-tenth44-data-custody", "Accept-Encoding": "identity"}',
    'and all(p.upper() != "TRANSFER_PRIVATE.JSON" for p in path.parts)',
    'and not (info.flag_bits & 1)', 'stat.S_IFMT(mode) in (0, stat.S_IFREG)',
    'check("full original member CRC"', 'data == files[path] and modes[path] == row["original_zip_mode"]',
    'path in ("/git/blobs", "/git/trees", "/git/commits")',
    'readback == data', 'all(row["type"] in ("blob", "tree") for row in tree["tree"])',
    'cfg["publication"]["ref_updates"] == 0', 'and review["native_proof_execution_approved"] is False',
    'saved_root_job=True', 'job["head_sha"] == ORIGINAL_HEAD and job["head_branch"] == o["branch"]',
    'and job["run_attempt"] == 1', 'set(original[kind]) == {"jobs"} and len(original[kind]["jobs"]) == 1'
  ];
  for(const value of expectedSentinels)ck("preserved or explicit current guard "+value,source.includes(value));
  ck("no collector subprocess import",!source.split("\n").some(x=>/^(import|from) subprocess\b/.test(x)));
  ck("no ref API",!source.includes('"/git/refs')&&!source.includes('"/git/ref/'));
  ck("exclusive latch precedes artifact request",source.indexOf('with latch.open("xb")')<source.indexOf('url = API + "/actions/artifacts/"'));
  ck("attempt counter precedes artifact request",source.indexOf('NETWORK["original_artifact_requests"] = 1')<source.indexOf('url = API + "/actions/artifacts/"'));
  ck("review requirement matches both executable sources",source.includes('REQUIRED_REVIEW = "PASS_TENTH44_R3_ORIGINAL_DATA_COLLECTOR_INACTIVE"')&&workflow.includes('review["status"] == "PASS_TENTH44_R3_ORIGINAL_DATA_COLLECTOR_INACTIVE"')&&parse("CONTROL_REVIEW_REQUIREMENTS.json").required_review.status==="PASS_TENTH44_R3_ORIGINAL_DATA_COLLECTOR_INACTIVE");
  ck("exact3 root finalization changes",workflow.includes('str(packet/"INPUTS.json"):"M",str(packet/"INDEPENDENT_CONTROL_REVIEW.json"):"M",cfg["workflow"]:"A"'));
  ck("future preflight does not execute proof source",workflow.includes('python3 -I -B "$P196_DATA_PACKET/collect_original.py"')&&!workflow.includes("run_gate.py\"")&&!workflow.includes("lake build"));
  ck("DATA workflow bounds unchanged",workflow.includes("timeout-minutes: 20")&&workflow.includes("actions: read")&&workflow.includes("contents: write")&&workflow.includes("cancel-in-progress: false"));
  ck("exact saved jobs wrapper",eq(Object.keys(wrapper),["jobs"])&&wrapper.jobs.length===1);
  const job=wrapper.jobs[0],artifact=artifacts.artifacts[0];
  ck("exact compact saved job keys",eq(Object.keys(job).sort(),["id","name","status","conclusion","run_id","logs_url","steps"].sort())&&job.logs_url===null);
  ck("saved terminal identities",r.id===cfg.original.run_id&&r.head_sha===cfg.original.head&&r.head_branch===cfg.original.branch&&r.workflow_id===cfg.original.workflow_id&&r.run_attempt===1&&r.event==="push"&&r.status==="completed"&&r.conclusion==="success"&&job.run_id===r.id&&job.id===cfg.original.job_id&&job.name==="verify"&&job.status==="completed"&&job.conclusion==="success");
  ck("saved artifact exact bound",artifact.id===cfg.original.artifact_id&&artifact.name===cfg.original.artifact_name&&artifact.size_in_bytes===cfg.original.outer.bytes&&artifact.digest==="sha256:"+cfg.original.outer.sha256&&artifact.expired===false&&artifact.workflow_run.id===r.id&&artifact.workflow_run.head_sha===r.head_sha);
  ck("exact9 successful original job steps",job.steps.length===9&&new Set(job.steps.map(x=>x.number)).size===9&&job.steps.every(x=>x.status==="completed"&&x.conclusion==="success"));
  for(const [kind,spec]of Object.entries(cfg.original.terminal_metadata_files))ck("exact saved metadata binding "+kind,eq(pin(files[spec.file]),Object.fromEntries(Object.entries(spec).filter(([k])=>k!=="file"))));
  ck("saved root log identity",pin(files["authority/ROOT_ORIGINAL_JOB_LOG.txt"]).sha256===cfg.original.root_joblog.sha256&&pin(files["authority/ROOT_ORIGINAL_JOB_LOG.txt"]).bytes===4474067);
  ck("complete actual native tree",tree.sha===target.packet_tree&&tree.truncated===false&&tree.tree.filter(x=>x.type==="blob").length===1507);
  const treeRows=Object.fromEntries(tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),rows=Object.fromEntries(target.bootstrap_files.map(x=>[x.path,x]));
  ck("complete1507 target body map",Object.keys(rows).length===1507&&Object.keys(treeRows).length===1507);
  const omission=target.expected_omissions[0];
  ck("one exact historical omission",target.expected_omissions.length===1&&eq(ex.omitted_regular_files,[{path:omission.export_path,reason:"not_the_new_object"}]));
  ck("omission exact accepted provider",eq(omission.original_provider,imports.imports.at(-1).object)&&omission.original_provider.original_mode===420);
  for(const [p,row]of Object.entries(rows)){
    ck("native actual blob size mode "+p,treeRows[p]?.sha===row.git_blob_sha1&&treeRows[p]?.size===row.bytes&&treeRows[p]?.mode===row.mode&&row.mode==="100644");
    const spec=ex.members[target.bootstrap_prefix+p];
    if(p===omission.packet_path)ck("omitted original identity "+p,!spec&&row.bytes===omission.original_provider.bytes&&row.sha256===omission.original_provider.sha256&&row.git_blob_sha1===omission.original_provider.git_blob);
    else ck("complete original exported bootstrap binding "+p,spec?.bytes===row.bytes&&spec?.sha256===row.sha256);
    ck("exact operative native pin "+p,p==="gate_pins.json"?row.sha256===pin(files["authority/TARGET_ACTUAL_PINS.json"]).sha256:pins.files[p]===row.sha256);
  }
  ck("actual export census1598 plus self",Object.keys(ex.members).length===1598&&Object.keys(ex.members).filter(x=>x.startsWith(target.bootstrap_prefix)).length===1506&&ex.schema===target.export_schema&&ex.job_status==="success");
  ck("old physical roots were not exported",ex.old_import_roots_exported===false&&ex.provider_cache_exported===false&&ex.runtime_binary_archive_exported===false);
  ck("only new object allowed",eq(ex.allowed_new_objects,[target.expected_success.object.path]));
  ck("native enabled44 exact pins",pins.enabled===true&&Object.keys(pins.files).length===1506&&eq(pins.new_scope,target.scope)&&eq(pins.limits,target.limits));
  const immutable=Object.fromEntries(Object.entries(pins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
  ck("genuine actual1505 native immutable approval",Object.keys(immutable).length===1505&&eq(currentNativeReview.approved_immutable_input_sha256,immutable)&&eq(currentNativeReview.approved_scope,target.scope)&&eq(currentNativeReview.approved_limits,target.limits));
  ck("actual current native review descriptor",eq(pins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pin(files["authority/TARGET_CONTROL_REVIEW.json"]).sha256})&&currentNativeReview.status===target.control_review.status);
  for(const[p,sha]of Object.entries(currentNativeReview.approved_code_sha256))ck("genuine current reviewed code pin "+p,pins.files[p]===sha&&rows[p].sha256===sha);
  ck("whole source and audit identities",pin(files["authority/TARGET_SOURCE.lean.txt"]).bytes===30956&&pin(files["authority/TARGET_SOURCE.lean.txt"]).sha256===target.target.source_sha256&&pin(files["authority/TARGET_AUDIT.lean.txt"]).bytes===2432&&pin(files["authority/TARGET_AUDIT.lean.txt"]).sha256===target.target.audit_sha256);
  ck("exact full17/14 declaration and literal audit",files["authority/TARGET_SOURCE.lean.txt"].includes(target.endpoints.full_declaration+" := by")&&files["authority/TARGET_AUDIT.lean.txt"].includes(target.endpoints.audit_literal_type)&&target.endpoints.original_binders===17&&target.endpoints.original_premises===14&&target.endpoints.literal_support.length===33);
  ck("exact literal type hashes",H.sha256(H.utf8(target.endpoints.literal_type))===target.endpoints.literal_type_sha256&&H.sha256(H.utf8(target.endpoints.audit_literal_type))===target.endpoints.audit_literal_type_sha256);
  ck("source and audit same root verified projection",files["authority/TARGET_SOURCE.lean.txt"]===files["authority/root_projection/projected_original/"+target.native_prefix+"lean/"+target.target.module.replaceAll(".","/")+".lean"]&&files["authority/TARGET_AUDIT.lean.txt"]===files["authority/root_projection/projected_original/"+target.native_prefix+"lean/Audits/"+target.target.module.split(".").at(-1)+".lean"]);
  ck("exact original successful native receipt",run.schema==="p196-r64-eight18-tenth-native-v1-receipt"&&run.status==="passed"&&run.source_commit===cfg.original.head&&run.pins_sha256===target.pins_sha256&&eq(run.scope,target.scope)&&run.native_processes_started===3&&run.native_launch_attempts===3&&run.targets.length===1&&run.stages.length===3);
  ck("old proofs and ledgers untouched",run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.version_probes===0&&run.canonical_activation===false);
  ck("actual original same source/audit/object target",eq(run.targets,[target.expected_success.target_record])&&run.targets[0].source_sha256===target.target.source_sha256&&run.targets[0].audit_sha256===target.target.audit_sha256&&run.targets[0].object_sha256===target.expected_success.object.sha256&&run.targets[0].trace_sha256===null&&run.targets[0].canonical_replay_key===null);
  ck("exact three standard original axioms",eq(run.targets[0].endpoint_axioms[target.endpoints.endpoint],["propext","Classical.choice","Quot.sound"]));
  ck("original object exact2828440 identity",target.expected_success.object.bytes===2828440&&target.expected_success.object.sha256==="ccc8fe55290b887ff464d02516c394dc522d755379d8bc5c6d1c409cc0b6638e"&&target.expected_success.object.git_blob_sha1==="898ec78c7ea88aa3a354d0004eb296a8a08e380d"&&target.expected_success.object.crc32==="006759ef"&&target.expected_success.object_mode===420);
  ck("complete44 original input snapshots",imports.imports.length===44&&new Set(imports.imports.map(x=>x.module)).size===44&&Object.keys(run.accepted_import_snapshot).length===44&&Object.keys(run.accepted_import_links).length===44&&run.accepted_import_count===44);
  for(const row of imports.imports){const p=row.module.replaceAll(".","/")+".olean";ck("exact original accepted object and link "+row.module,run.accepted_import_snapshot[p]===row.object.sha256&&run.accepted_import_links[p].object_sha256===row.object.sha256);}
  ck("all actual accepted cohorts unchanged",eq([run.original35_count,run.accepted91_count,run.accepted_prior_ten_count,run.accepted_boundary_count,run.accepted_eight_count,run.accepted_eight49_count,run.accepted_eight18_count],[35,3,2,1,1,1,1]));
  ck("original unknown fields retained",run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true&&eq(run.original_acceptance_authority,imports.authority));
  ck("runtime exact manifest identity",pin(files["authority/TARGET_RUNTIME_MANIFEST.json"]).sha256===target.runtime.inventory.sha256&&eq(run.runtime,target.runtime));
  const counts={file:0,directory:0,symlink:0};for(const row of runtime.files){counts[row.type]++;ck("original runtime record preserved "+row.path,typeof row.path==="string"&&(row.type!=="symlink"||!Object.hasOwn(row,"mode")));}
  ck("exact5145 runtime census and12 unknown symlink modes",runtime.files.length===5145&&eq(counts,{file:4672,directory:461,symlink:12}));
  const expectedRuntime=H.sha256(H.utf8(canon(Object.fromEntries(runtime.files.map(x=>[x.path,x])))));
  const runtimeGuard=(label,g)=>ck("original5151 runtime guard "+label,g.status==="passed"&&g.manifest_sha256===target.runtime.inventory.sha256&&g.declared_records===5145&&g.actual_entries===5151&&g.declared_regular_files===4672&&g.expected_records_sha256===expectedRuntime&&g.actual_records_sha256===expectedRuntime&&eq(g.missing,[])&&eq(g.extra,[])&&eq(g.changed,[])&&Object.keys(g.hydrator_parent_directories).length===6);
  runtimeGuard("before native",run.runtime_inventory_before_native);
  ck("exact compile replay audit ordering",eq(run.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
  for(let i=0;i<3;i++){
    const st=run.stages[i],expected=target.expected_success.stages[i],g=st.postcheck;
    ck("exact saved original stage "+st.stage,eq(Object.fromEntries(Object.entries(st).filter(([k])=>k!=="postcheck")),expected)&&st.status==="passed"&&st.returncode===0&&st.seconds>0);
    ck("full44 postcheck "+st.stage,g.status==="passed"&&g.accepted_import_count===44&&g.actual_link_count===44&&eq(g.new_object_hashes,{[target.target.module.replaceAll(".","/")+".olean"]:target.expected_success.object.sha256})&&eq(g.failures,[])&&eq(g.mode_failures,[])&&eq(g.restored_objects,{status:"passed",count:44}));
    runtimeGuard(st.stage,g.runtime);
    const file={"compile":"PROJECTED_COMPILE.log","official_replay":"PROJECTED_REPLAY.log","imported_audit":"PROJECTED_AUDIT.log"}[st.stage];
    ck("original stage log "+st.stage,pin(files["authority/"+file]).sha256===st.log_sha256&&!files["authority/"+file].includes("sorryAx"));
  }
  ck("zero-byte original replay log preserved",files["authority/PROJECTED_REPLAY.log"]==="");
  ck("original compile and full imported audit exact endpoint axioms",files["authority/PROJECTED_COMPILE.log"]===files["authority/PROJECTED_AUDIT.log"]&&files["authority/PROJECTED_AUDIT.log"].includes(target.endpoints.endpoint)&&files["authority/PROJECTED_AUDIT.log"].trim().replace(/\s+/g," ")==="\'"+target.endpoints.endpoint+"\' depends on axioms: [propext, Classical.choice, Quot.sound]");
  ck("latest postcheck is actual audit postcheck",eq(run.latest_postcheck,run.stages[2].postcheck));
  ck("complete saved byte verification receipt",parse("SAVED_CONSOLE_DATA_CHECKS.json").check_count===502&&parse("SAVED_CONSOLE_DATA_CHECKS.json").checks.every(x=>x.passed)&&parse("SAVED_CONSOLE_DATA_CHECKS.json").archive_crc_and_custody_still_pending===true);
  const trees=parse("PARENT_TREES.json");
  function treeSha(rows){const ordered=rows.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});let bytes=[];for(const r of ordered)bytes=bytes.concat(H.utf8((r.type==="tree"?"40000":r.mode)+" "+r.path+"\0"),r.sha.match(/../g).map(v=>parseInt(v,16)));return H.sha1(H.utf8("tree "+bytes.length+"\0").concat(bytes));}
  for(const k of ["root","research","checkpoints"])ck("exact preserved publication parent tree "+k,trees[k].truncated===false&&treeSha(trees[k].tree)===trees[k].sha);
  ck("publication tied to original native head",cfg.publication.parent_commit===cfg.original.head&&cfg.publication.parent_tree===trees.root.sha&&trees.root.sha===target.tree&&cfg.publication.ref_updates===0&&cfg.publication.raw_archive_chunks===true&&cfg.publication.full_blob_readbacks===true);
  ck("only unused output checkpoint subtree",!trees.checkpoints.tree.some(x=>x.path===cfg.publication.output_root.split("/")[2]));
  for(const [path,body]of Object.entries(files)){ck("safe current packet path "+path,!path.startsWith("/")&&!path.includes("\\")&&!path.includes(":")&&!path.split("/").some(x=>x===".."||x==="."||x===""||x.toUpperCase()==="TRANSFER_PRIVATE.JSON"));ck("complete UTF8 current DATA body "+path,typeof body==="string"&&pin(body).bytes>=0);}
  return{schema:1,status:"PASS_AUTHOR_DATA_ONLY_CURRENT_COLLECTOR_CHECKS",check_count:checks.length,checks,failed:checks.filter(x=>!x.passed),input_body_count:Object.keys(files).length,input_body_bindings:Object.fromEntries(Object.entries(files).map(([p,b])=>[p,pin(b)])),scope:"Complete supplied packet bodies and saved native/console DATA only. This report predates its own serialization, final manifest and INPUTS closure. The final readback sidecar verifies those complete final bindings.",current_approvals:{independent_source_control:false,native:false},execution:{collector:0,Python_AST:0,Lean:0,checker:0,controller:0,project_helper:0,model:0,original_artifact:0,original_joblog:0,ref_updates:0}};
}
