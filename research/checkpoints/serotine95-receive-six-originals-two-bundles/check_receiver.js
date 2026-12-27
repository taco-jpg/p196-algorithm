function checkSixReceiver(I,B,H){
 const checks=[],add=(label,pass,detail)=>checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x));
 const F=B.files,R=F["receive_originals.py"],V=F["validate_originals.py"],W=F["workflow_candidate.yml.txt"],P=JSON.parse(F["RECEIVE_PLAN.json"]),C=JSON.parse(F["REVIEW_CONTRACT.json"]),D=JSON.parse(F["CONTROL_DELTA.json"]),FB=JSON.parse(F["FUNCTION_BINDINGS.json"]);
 add("literal complete validator",V===I.baseline.validator.text&&eq(H(V),I.baseline.validator.pin));
 for(const name of["receive_originals.py","workflow_candidate.yml.txt"]){
  const before=name==="receive_originals.py"?I.baseline.receiver.text:I.baseline.workflow.text;let forward=before,inverse=F[name];const frames=D.frames.filter(f=>f.file===name);
  for(const f of frames){add("forward frame "+f.label,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}
  for(const f of [...frames].reverse()){add("inverse frame "+f.label,inverse.split(f.after).length-1===f.count);inverse=inverse.split(f.after).join(f.before);}
  add("whole forward "+name,forward===F[name]);add("whole inverse "+name,inverse===before);
 }
 add("29 bounded code/workflow frames",D.frames.length===29);
 add("five changed functions only",eq(FB.receiver.filter(x=>x.status==="CHANGED").map(x=>x.name),["review_gate","receive","publish_group","publish_batch","main"]));
 add("21 literal functions",FB.receiver.filter(x=>x.status==="UNCHANGED").length===21);
 for(const row of FB.receiver)add("complete callable "+row.name,eq(H(row.before),row.before_pin)&&eq(H(row.after),row.after_pin)&&(row.status!=="UNCHANGED"||row.before===row.after));
 const slice=s=>s.slice(s.indexOf("    descriptor = {"),s.indexOf("    raw = json_bytes(descriptor)"));
 add("complete descriptor construction literal",slice(R)===slice(I.baseline.receiver.text));
 add("new exact original IDs",R.includes("ORIGINAL_IDS = ((52148455639, 17991352850), (52155028193, 17994600286))"));
 add("request hard cap2",R.includes('STATE["original_download_requests"] <= 2'));
 add("latch recorded before only ZIP call",R.includes('record_state()\n    archive_path = work / "ORIGINAL_ARTIFACT.zip"\n    # This single /zip call')&&R.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')<R.indexOf('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"'));
 add("publish first group before next original",R.includes('members, verified, work = receive(case, validator)\n            parent = publish_group(config, case, members, verified, work, parent)'));
 add("two distinct nonauthor controls",R.includes('len(reviewers) == 2')&&R.includes('report["reviewer"] != "Incoming / incoming_repair_gate"'));
 add("complete source-plan-workflow report pins",['report["source_commit"] == source','report["receiver_sha256"] == sha(receiver_raw)','report["validator_sha256"] == sha(validator_raw)','report["workflow_sha256"] == sha(workflow_raw)','report["prepared_plan_sha256"] == sha(prepared)'].every(x=>R.includes(x)));
 add("only six activation fields mutable",R.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 add("push attempt1 and exact direct parent",R.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&R.includes('[row["sha"] for row in commit["parents"]] == [config["activation_base"]]'));
 add("whole archive/API/publication guards unchanged",["relative","bounded_read","api","verify_original_metadata","copy_bounded","tree_lookup","publish_blob","publish_files"].every(n=>FB.receiver.find(x=>x.name===n)?.status==="UNCHANGED"));
 add("old markers absent; four new markers",!R.includes("R95_RECEIVE7_")&&(R.match(/R95_RECEIVE6_/g)||[]).length===4);
 add("batch schema/counts exact",R.includes('"p196-verified-two-original-bundle-batch-v1"')&&R.includes('"group_count": 2, "selected_module_count": 6, "selected_member_count": 48')&&R.includes('"original_stage_receipts": 18'));
 add("two subgroup lists use actual case identities",R.includes('"five95_accepted_provider_modules"')&&R.includes('"five104_accepted_provider_modules"')&&!R.includes('"remaining_five_provider_modules"'));
 add("workflow permissions",W.includes("permissions:\n  contents: write\n  actions: read\n"));
 add("workflow serial and no cancellation",W.includes("cancel-in-progress: false"));
 add("receiver resources unchanged",["timeout-minutes: 12","ulimit -v 1048576","ulimit -s 65536","ulimit -t 180","timeout --signal=TERM --kill-after=10s 600"].every(x=>W.includes(x)));
 add("candidate workflow not active",!Object.keys(F).some(p=>p.startsWith(".github/")));
 add("inactive plan five null bindings",P.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 add("fixed plan2/6/8/48",P.group_count===2&&P.selected_module_count===6&&P.full_endpoint_count===8&&P.selected_member_count===48);
 add("fixed one-shot owner and no retries",P.owner==="Root95"&&P.original_download_limit===2&&P.per_original_download_limit===1&&P.automatic_retry===false&&P.forbidden_ref_mutation===true);
 add("no future proof-scope claim",!("future_composition_scope"in P)&&!("accepted174_scope"in P));
 add("all known forbidden workflows",I.additional_forbidden_workflows.every(p=>P.forbidden_active_workflows.includes(p))&&!P.forbidden_active_workflows.includes(P.workflow_path));
 add("current contract complete pins",eq(C.receiver_pin,H(R))&&eq(C.validator_pin,H(V))&&eq(C.workflow_pin,H(W))&&eq(C.prepared_plan_pin,H(F["RECEIVE_PLAN.json"])));
 add("current report schema and author boundary",C.report_schema==="p196-two-bundle-six-receiver-control-review-v1"&&R.includes('"'+C.report_schema+'"')&&C.two_distinct_non_author_reviewers_required===true&&C.reviewed_source_commit===null);

 const modules=[],pathsAll=[],runtimeInputs=new Set();let full=0;
 for(let g=0;g<I.groups.length;g++){
  const group=I.groups[g],original=JSON.parse(group.case.text),id=original.case_id,c=JSON.parse(F["cases/"+id+"/CASE.json"]),back=clone(c);back.output_prefix=original.output_prefix;
  add("CASE whole inverse "+id,eq(back,original));add("published CASE pin "+id,eq(H(group.case.text),group.case.pin));
  add("group output path "+id,c.output_prefix===I.output_prefix+"/"+id);
  add("complete original scope bytes "+id,F["cases/"+id+"/ORIGINAL_SCOPE.json"]===group.inputs.files.scope.text&&eq(H(group.inputs.files.scope.text),c.original_scope_pin));
  add("closed terminal/parser latches "+id,c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1");
  add("Root-owned unrequested archive "+id,c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1);
  add("exact measured ZIP/raw caps "+id,c.limits.max_zip_bytes===c.original.zip_bytes&&c.limits.max_tar_gzip_bytes===c.original.tar_bytes&&c.limits.max_zip_uncompressed_bytes===c.original.tar_bytes);
  add("exact maximum object cap "+id,c.limits.max_object_bytes===Math.max(...c.providers.map(p=>p.object.bytes)));
  const selected=c.providers.reduce((n,p)=>n+p.source.bytes+p.audit.bytes+p.object.bytes,0)+(4*c.providers.length+3)*1048576;
  add("selected aggregate bound "+id,c.limits.max_selected_total_bytes===selected);
  add("unchanged original proof resources "+id,c.runtime.address_space_limit_bytes===8589934592&&c.runtime.max_native_wall_seconds===1200);
  add("original complete context count "+id,Object.keys(c.expected_old_objects).length===c.original_old_module_count&&c.original_old_module_count===[95,104][g]);
  add("partial acceptance partition "+id,c.original_partition.accepted.length===[2,4][g]&&c.original_partition.failed.length===1&&c.original_partition.unattempted.length===[2,0][g]);
  const paths=new Set(Object.values(c.shared_member_paths));let previous=0;
  for(const p of c.providers){
   const short=p.module.split(".").pop()+".lean.txt";modules.push(p.module);full+=p.endpoints.length;
   add("original selected order "+p.module,p.original_target_index>previous&&c.original_scope.targets[p.original_target_index-1].module===p.module);previous=p.original_target_index;
   for(const[role,folder]of[["source","sources"],["audit","audits"]]){const name="cases/"+id+"/"+folder+"/"+short;add("accepted "+role+" bytes "+p.module,eq(H(F[name]),p[role]));runtimeInputs.add(name);}
   add("full accepted type inventory "+p.module,eq(p.endpoints,p.full_type.endpoints)&&eq([...p.endpoints].sort(),Object.keys(p.full_type.full_public_types).sort())&&p.accepted_record.explicit_imported_types===p.endpoints.length);
   add("accepted object and null canonical keys "+p.module,eq(p.object,p.accepted_record.object)&&p.accepted_record.status==="STANDALONE_ACCEPTED_MODULE"&&p.accepted_key===null&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.trace===null);
   add("three PASS original receipts "+p.module,p.accepted_record.stage_receipts.length===3&&p.accepted_record.stage_receipts.every((r,n)=>r.status==="PASS"&&r.name===String(p.original_target_index).padStart(2,"0")+"-"+["compile","replay","audit"][n]&&/^[0-9a-f]{64}$/.test(r.sha256)));
   add("no parser-added original stage fields "+p.module,p.saved_stage_records.length===0);
   const imports=F["cases/"+id+"/sources/"+short].split("\n").map(s=>s.trim()).filter(s=>s.startsWith("import ")).map(s=>s.slice(7));
   add("exact accepted imports "+p.module,eq(imports,p.imports)&&eq([...imports].sort(),Object.keys(p.direct_dependency_pins).sort()));
   const memberPaths=Object.values(p.member_paths);add("seven distinct original member paths "+p.module,memberPaths.length===7&&memberPaths.every(path=>!paths.has(path)&&!path.startsWith("/")&&!path.split("/").includes("..")));
   for(const path of memberPaths)paths.add(path);
  }
  add("complete selected member set "+id,paths.size===c.selected_member_count&&paths.size===3+7*c.providers.length);pathsAll.push(...paths);runtimeInputs.add("cases/"+id+"/CASE.json");runtimeInputs.add("cases/"+id+"/ORIGINAL_SCOPE.json");
 }
 add("exact6 module order",modules.length===6&&new Set(modules).size===6&&eq(modules,P.module_order));add("full8 and48 members",full===8&&pathsAll.length===48);
 add("all16 runtime input pins",runtimeInputs.size===16&&eq([...runtimeInputs].sort(),Object.keys(P.input_pins).sort()));
 for(const[p,pin]of Object.entries(P.input_pins))add("runtime file pin "+p,eq(H(F[p]),pin));
 add("largest measured object exceeds4MiB explicitly",B.cases[1].limits.max_object_bytes===4572216&&B.cases[1].limits.max_object_bytes>4194304);
 add("complete inputs exclude original bodies",I.boundary.original_terminal_bodies===0&&I.boundary.original_archive_or_object_bodies===0&&I.boundary.original_parser_invocations===0&&I.boundary.native_processes===0&&I.boundary.ref_mutations===0);
 return{schema:"p196-two-original-receiver-author-static-checks-v1",status:checks.every(r=>r.pass)?"PASS":"FAIL",checks_passed:checks.filter(r=>r.pass).length,checks_failed:checks.filter(r=>!r.pass).length,checks,qualification:"Pure-JavaScript static source/metadata checks. No Python, original terminal/parser/archive/object, native proof or ref operation is executed."};
}
