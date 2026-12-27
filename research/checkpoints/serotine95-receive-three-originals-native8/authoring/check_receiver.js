function checkNative8ThreeReceiver(I,B,H){
 const checks=[],add=(label,pass,detail)=>checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const F=B.files,R=F["receive_originals.py"],V=F["validate_originals.py"],W=F["workflow_candidate.yml.txt"];
 const P=JSON.parse(F["RECEIVE_PLAN.json"]),C=JSON.parse(F["REVIEW_CONTRACT.json"]),D=JSON.parse(F["CONTROL_DELTA.json"]),FB=JSON.parse(F["FUNCTION_BINDINGS.json"]);
 add("literal complete validator",V===I.baseline.validator.text&&eq(H(V),I.baseline.validator.pin));
 for(const name of["receive_originals.py","workflow_candidate.yml.txt"]){
  const old=name==="receive_originals.py"?I.baseline.receiver.text:I.baseline.workflow.text;
  let forward=old,inverse=F[name];const frames=D.frames.filter(f=>f.file===name);
  for(const f of frames){add("forward frame "+f.label,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}
  for(const f of [...frames].reverse()){add("inverse frame "+f.label,inverse.split(f.after).length-1===f.count);inverse=inverse.split(f.after).join(f.before);}
  add("whole forward "+name,forward===F[name]);add("whole inverse "+name,inverse===old);
 }
 add("31 explicit source and workflow frames",D.frames.length===31);
 add("five changed functions only",eq(FB.receiver.filter(x=>x.status==="CHANGED").map(x=>x.name),["review_gate","receive","publish_group","publish_batch","main"]));
 add("21 complete literal functions",FB.receiver.filter(x=>x.status==="UNCHANGED").length===21);
 for(const row of FB.receiver)add("complete callable "+row.name,eq(H(row.before),row.before_pin)&&eq(H(row.after),row.after_pin)&&(row.status!=="UNCHANGED"||row.before===row.after));
 const descriptor=s=>s.slice(s.indexOf("    descriptor = {"),s.indexOf("    raw = json_bytes(descriptor)"));
 add("complete group-v2 descriptor construction literal",descriptor(R)===descriptor(I.baseline.receiver.text));
 add("exact one-original ID tuple",R.includes("ORIGINAL_IDS = ((52170111601, 17999184046),)"));
 add("all old original IDs absent from executable",![52148455639,17991352850,52155028193,17994600286].some(n=>R.includes(String(n))));
 add("request hard cap1",R.includes('STATE["original_download_requests"] <= 1')&&R.includes('STATE["original_download_requests"] == 1 and len(STATE["published_groups"]) == 1'));
 add("latch saved before sole ZIP call",R.includes('record_state()\n    archive_path = work / "ORIGINAL_ARTIFACT.zip"')&&R.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')<R.indexOf('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"'));
 add("one ZIP call site",(R.match(/with api\("actions\/artifacts\/" \+ str\(original\["artifact_id"\]\) \+ "\/zip"/g)||[]).length===1);
 add("R134 author excluded and distinct current controls",R.includes('report["reviewer"] != "R134 /root/verification_access"')&&R.includes('len(reviewers) == 2')&&!R.includes('report["reviewer"] != "Incoming'));
 add("all five current report bindings",['report["source_commit"] == source','report["receiver_sha256"] == sha(receiver_raw)','report["validator_sha256"] == sha(validator_raw)','report["workflow_sha256"] == sha(workflow_raw)','report["prepared_plan_sha256"] == sha(prepared)'].every(x=>R.includes(x)));
 add("six freeze fields only",R.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 add("push attempt1 and exact direct activation parent",R.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&R.includes('[row["sha"] for row in commit["parents"]] == [config["activation_base"]]'));
 add("guard helpers unchanged",["relative","bounded_read","api","verify_original_metadata","copy_bounded","tree_lookup","publish_blob","publish_files"].every(n=>FB.receiver.find(x=>x.name===n)?.status==="UNCHANGED"));
 add("old result markers absent; four new markers",!R.includes("R95_RECEIVE6_")&&(R.match(/R95_RECEIVE3_NATIVE8_/g)||[]).length===4);
 add("batch schema and counts",R.includes('"p196-verified-one-original-native8-bundle-batch-v1"')&&R.includes('"group_count": 1, "selected_module_count": 3, "selected_member_count": 24')&&R.includes('"original_stage_receipts": 9'));
 add("only actual native8 subgroup label",R.includes('"native8_accepted_provider_modules"')&&!R.includes('"five95_accepted_provider_modules"')&&!R.includes('"five104_accepted_provider_modules"'));
 add("workflow permissions",W.includes("permissions:\n  contents: write\n  actions: read\n"));
 add("workflow serial and no cancellation",W.includes("cancel-in-progress: false"));
 add("workflow resource limits literal",["timeout-minutes: 12","ulimit -v 1048576","ulimit -s 65536","ulimit -t 180","timeout --signal=TERM --kill-after=10s 600"].every(x=>W.includes(x)));
 add("full-history sparse checkout with credentials disabled",W.includes("fetch-depth: 0")&&W.includes("persist-credentials: false")&&W.includes("sparse-checkout: |\n            .github/workflows\n            "+I.prefix));
 add("both syntax checks precede original access",W.indexOf("python3 -m py_compile")<W.indexOf("python3 -u")&&W.includes(I.prefix+"/validate_originals.py"));
 add("failure artifacts retained",W.includes("if: always()")&&W.includes("include-hidden-files: true")&&W.includes("retention-days: 90"));
 add("no active workflow file authored",!Object.keys(F).some(p=>p.startsWith(".github/")));
 add("inactive plan five null bindings",P.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 add("plan fixed1/3/4/24",P.group_count===1&&P.selected_module_count===3&&P.full_endpoint_count===4&&P.selected_member_count===24);
 add("Root owns the sole request",P.owner==="Root95"&&P.original_download_limit===1&&P.per_original_download_limit===1&&!P.automatic_retry&&P.forbidden_ref_mutation);
 add("current source author and exact input parent",P.source_author===C.author&&C.author==="R134 /root/verification_access"&&P.prepared_input_parent===I.input_commit&&P.last_known_inactive_parent===null);
 add("all historical forbidden workflows preserved",JSON.parse(I.baseline.plan.text).forbidden_active_workflows.every(p=>P.forbidden_active_workflows.includes(p))&&I.additional_forbidden_workflows.every(p=>P.forbidden_active_workflows.includes(p))&&!P.forbidden_active_workflows.includes(P.workflow_path));
 add("whole current contract pins",eq(C.receiver_pin,H(R))&&eq(C.validator_pin,H(V))&&eq(C.workflow_pin,H(W))&&eq(C.prepared_plan_pin,H(F["RECEIVE_PLAN.json"])));
 add("current contract schema and pending identity",R.includes('"'+C.report_schema+'"')&&C.report_schema==="p196-one-bundle-three-native8-receiver-control-review-v1"&&C.reviewed_source_commit===null&&C.two_distinct_non_author_reviewers_required);
 const c=B.cases[0],a=JSON.parse(F["INPUT_AUTHORITY.json"]),paths=new Set(Object.values(c.shared_member_paths));
 const sourceMap=Object.fromEntries(c.original_scope.targets.map(t=>[t.module,t.source_sha256]));
 const originalAccepted=Object.fromEntries(c.original_accepted_records.map(x=>[x.module,x]));
 const available=new Map(Object.entries(c.expected_old_objects).map(([m,o])=>[m,{object:o}]));
 add("literal complete corrected Root inputs",Object.keys(I.input_files).length===I.input_file_count&&I.input_file_count>=9&&Object.entries(I.input_files).every(([p,b])=>F[p]===b));
 for(const[p,b]of Object.entries(I.input_files))add("complete runtime input pin "+p,eq(H(b),P.input_pins[p]));
 add("Root input authority pins unchanged",Object.entries(a.input_pins).every(([p,pin])=>eq(H(F[p]),pin)));
 add("complete scope literal",eq(H(F["cases/"+c.case_id+"/ORIGINAL_SCOPE.json"]),c.original_scope_pin)&&eq(JSON.parse(F["cases/"+c.case_id+"/ORIGINAL_SCOPE.json"]),c.original_scope));
 add("case output prefix",c.output_prefix===I.output_prefix+"/"+c.case_id);
 add("original terminal and parser remain closed",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1");
 add("Root-owned unrequested archive latch",c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1);
 add("actual original run/job/head/attempt",c.original.run_id===52170111601&&c.original.job_id===161323008323&&c.original.run_attempt===1&&c.original.head==="c1171a2fb06d9f0f8daaef49935abb94e5849a06");
 add("exact original ZIP pin",c.original.artifact_id===17999184046&&c.original.zip_bytes===13318917&&c.original.zip_sha256==="b70f860f4accff29bda48d6963319dc15dbf4c928e887ecdc93f904430921c57");
 add("exact original raw tar pin",c.original.tar_bytes===13409119&&c.original.tar_sha256==="4ff96e0315ab525ee04259445d37ba7b79f91b1cfae9d9af89de3846b6fa603d"&&c.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz");
 add("measured ZIP/raw caps",c.limits.max_zip_bytes===c.original.zip_bytes&&c.limits.max_tar_gzip_bytes===c.original.tar_bytes&&c.limits.max_zip_uncompressed_bytes===c.original.tar_bytes);
 add("fixed archive count and uncompressed bounds",c.limits.max_zip_members===32&&c.limits.max_tar_members===4096&&c.limits.max_total_uncompressed_bytes===134217728&&c.limits.max_metadata_bytes===1048576);
 add("exact measured maximum object",c.limits.max_object_bytes===6170680&&c.limits.max_object_bytes===Math.max(...c.providers.map(p=>p.object.bytes)));
 const selected=c.providers.reduce((n,p)=>n+p.source.bytes+p.audit.bytes+p.object.bytes,0)+(4*c.providers.length+3)*1048576;
 add("exact selected aggregate bound",selected===31732907&&c.limits.max_selected_total_bytes===selected);
 add("historical114 context preserved",Object.keys(c.expected_old_objects).length===c.original_old_module_count&&c.original_old_module_count===114&&c.original_scope.old_module_count===114);
 add("full original eight-target scope preserved",c.original_scope.targets.length===8&&c.original_scope.new_module_count===8&&c.original_scope.new_endpoint_count===11&&c.original_scope.new_native_stages===24);
 add("partial original partition",eq(c.original_partition.accepted,P.module_order)&&c.original_partition.failed.length===1&&c.original_partition.unattempted.length===4&&c.original_partition.incomplete_unaccepted.length===0&&c.full_cohort_acceptance_present===false);
 add("unchanged original strict proof resources",c.runtime.address_space_limit_bytes===8589934592&&c.runtime.max_native_wall_seconds===1200&&eq(c.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
 add("CASE source packet is actual executed core",c.original_source_packet_commit==="a29933ff421ee4ba7b4a0bf741cd5237b72789d8");
 let endpoints=0;
 for(const[pindex,p]of c.providers.entries()){
  const mod=p.module,short=mod.split(".").pop()+".lean.txt",t=c.original_scope.targets[pindex],rec=p.accepted_record;
  add("selected original order "+mod,p.original_target_index===pindex+1&&t.module===mod);
  for(const[role,folder]of[["source","sources"],["audit","audits"]]){
   const b=F["cases/"+c.case_id+"/"+folder+"/"+short];
   add("accepted "+role+" bytes "+mod,eq(H(b),p[role]));
   add("original "+role+" authority "+mod,p[role+"_authority"].commit===t[role+"_origin_commit"]&&p[role+"_authority"].path===t[role+"_origin_path"]&&["bytes","sha256","git_blob"].every(k=>p[role+"_authority"][k]===p[role][k]));
  }
  const imports=F["cases/"+c.case_id+"/sources/"+short].split("\n").map(s=>s.trim()).filter(s=>s.startsWith("import ")).map(s=>s.slice(7));
  add("exact imports "+mod,eq(imports,p.imports)&&eq([...imports].sort(),Object.keys(p.direct_dependency_pins).sort()));
  add("direct dependencies available in original topological order "+mod,imports.every(d=>available.has(d)&&eq(available.get(d).object,p.direct_dependency_pins[d].object)&&(!available.get(d).source||eq(available.get(d).source,p.direct_dependency_pins[d].source))));
  add("literal selected accepted record "+mod,eq(rec,originalAccepted[mod])&&rec.status==="STANDALONE_ACCEPTED_MODULE"&&rec.module===mod);
  add("source/object record pins "+mod,rec.source_bytes===p.source.bytes&&rec.source_sha256===p.source.sha256&&eq(rec.object,p.object));
  add("accepted original identity "+mod,rec.source_commit===c.original.head&&rec.original_source_packet_commit===c.original_source_packet_commit&&rec.dependency_context_sha256===c.dependency_context_sha256);
  add("no canonical promotion "+mod,p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&rec.trace===null&&rec.canonical_replay_key===null&&!rec.canonical_verifier_invoked&&!rec.ledger_written);
  add("no accepted mathematical replay "+mod,rec.old_module_builds===0&&rec.old_module_replays===0&&rec.old_mathematical_credit===0);
  add("whole full type inventory "+mod,eq(p.endpoints,p.full_type.endpoints)&&eq([...p.endpoints].sort(),Object.keys(p.full_type.full_public_types).sort())&&rec.explicit_imported_types===p.endpoints.length&&eq(rec.endpoints,p.endpoints));
  add("all allowed original axioms "+mod,eq(Object.keys(rec.observed_axioms).sort(),[...p.endpoints].sort())&&Object.values(rec.observed_axioms).every(v=>v.length===new Set(v).size&&v.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  endpoints+=p.endpoints.length;
  const mp=mod.replace(/\./g,"/"),expectedPaths={source:"actual-target-files/"+mp+".lean",object:"actual-target-files/"+mp+".olean",audit:"original-target-inputs/"+mod+"/audit.lean.txt",accepted_record:"accepted-modules/"+mod+".json"};
  for(const kind of["compile","replay","audit"])expectedPaths[kind+"_receipt"]="stages/"+String(pindex+1).padStart(2,"0")+"-"+kind+".json";
  add("seven exact unique member paths "+mod,eq(p.member_paths,expectedPaths)&&Object.values(expectedPaths).every(x=>!paths.has(x)));
  Object.values(expectedPaths).forEach(x=>paths.add(x));
  add("three saved stages and receipt pins "+mod,p.saved_stage_records.length===3&&rec.stage_receipts.length===3&&rec.stage_receipts.every((s,n)=>s.name===String(pindex+1).padStart(2,"0")+"-"+["compile","replay","audit"][n]&&s.status==="PASS"&&/^[0-9a-f]{64}$/.test(s.sha256)));
  const before=Object.fromEntries(c.original_scope.targets.map((t,n)=>[t.module,n<pindex?originalAccepted[t.module]?.object??null:null])),after={...before,[mod]:p.object};
  for(const[sindex,s]of p.saved_stage_records.entries()){
   const kind=["compile","replay","audit"][sindex],label=mod+"/"+kind;
   add("saved PASS stage "+label,!("name" in s)&&s.kind===kind&&s.module===mod&&s.status==="PASS"&&s.returncode===0&&s.failure===null&&!s.warning_seen&&!s.timed_out&&!s.interrupted);
   add("exact producer receipt serialization "+label,H(JSON.stringify(norm(s),null,2)+"\n").sha256===rec.stage_receipts[sindex].sha256);
   add("saved whole source map "+label,eq(s.source_hashes_before,sourceMap)&&eq(s.source_hashes_after,sourceMap));
   add("saved same-object stage map "+label,eq(s.object_hashes_before,kind==="compile"?before:after)&&eq(s.object_hashes_after,after));
   add("saved direct objects and context "+label,eq(s.direct_dependency_bindings,Object.fromEntries(imports.map(d=>[d,p.direct_dependency_pins[d].object])))&&s.dependency_context_sha256===c.dependency_context_sha256);
   add("saved official runtime and resource "+label,s.cwd===c.runtime.context_path&&s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1&&s.environment.LEAN_NUM_THREADS==="1"&&s.environment.KERNEL_REPLAY_JOBS==="1"&&s.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&s.command[0].endsWith(kind==="replay"?"/lean4checker":"/bin/lean")&&(kind==="replay"||eq(s.command.slice(1,5),c.runtime.flags)));
  }
  available.set(mod,{source:pair(p.source),object:p.object});
 }
 add("exact module/full/member totals",c.providers.length===3&&new Set(P.module_order).size===3&&endpoints===4&&paths.size===24);
 const protocol=JSON.parse(F["DESCRIPTOR_PROTOCOL.json"]);
 add("32 append-only output files",protocol.expected_output_additions===paths.size+6+1+1&&protocol.total_descriptor_plus_member_addresses===25);
 add("current future carrier identities null",protocol.groups.every(g=>g.actual_descriptor_origin===null&&g.actual_carrier_commit===null));
 add("no prohibited access or execution in author inputs",Object.values(I.boundary).every(v=>v===0));
 return{schema:"p196-native8-three-receiver-author-static-checks-v1",status:checks.every(r=>r.pass)?"PASS":"FAIL",checks_passed:checks.filter(r=>r.pass).length,checks_failed:checks.filter(r=>!r.pass).length,checks,
 qualification:"Pure JavaScript source/metadata checks. No Python execution, original terminal/parser/archive/object access, accepted proof replay or ref mutation."};
}

