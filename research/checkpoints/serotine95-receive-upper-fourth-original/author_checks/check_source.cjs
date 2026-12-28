module.exports = function checkSource(I,H){
 const out=[], ck=(id,pass)=>out.push({id,pass:!!pass});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pair=x=>({bytes:x.bytes,sha256:x.sha256}),triple=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const refs=Object.fromEntries(I.references.map(r=>[r.role,r])),f=I.files,C=I.config;
 const ref=r=>refs[r].text,read=p=>JSON.parse(f[p]),R=JSON.parse(ref("actual:NATIVE_RESULT.json")),A=JSON.parse(ref("actual:NATIVE_ACCEPTANCE.json")),U=JSON.parse(ref("native:PROVIDER_UNION129.json")),P=read("RECEIVE_PLAN.json"),K=read("cases/run-"+C.run_id+"/CASE.json"),D=read("CONTROL_DELTA.json"),T=read("STAGE_RECORD_BINDINGS.json"),Q=read("REVIEW_CONTRACT.json"),M=read("CORE_MANIFEST.json"),B=read("binding/ACTUAL_SOURCE_BINDING.json"),BQ=read("binding/REVIEW_CONTRACT.json"),IA=read("INPUT_AUTHORITY.json");
 const coreFiles=Object.keys(M.files).concat("CORE_MANIFEST.json");
 for(const r of I.references)ck("reference/"+r.role,eq(H(r.text),triple(r)));
 ck("refs/unique",new Set(I.references.map(r=>r.role)).size===I.references.length);
 ck("actual/core",I.actual_core.sha===I.source_commit&&I.actual_core.tree.sha===I.source_tree&&I.actual_core.parents.length===1&&I.actual_core.parents[0].sha===C.acceptance_commit);
 ck("actual/subtree",I.actual_source_tree.truncated===false&&I.actual_source_tree.sha===I.source_subtree);
 for(const n of coreFiles){const leaf=I.actual_source_tree.tree.find(e=>e.path===n),pin=H(f[n]);ck("actual/leaf/"+n,!!leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.size===pin.bytes&&leaf.sha===pin.git_blob);}
 ck("actual/exact-leaves",I.actual_source_tree.tree.filter(e=>e.type==="blob").length===coreFiles.length);
 ck("actual/manifest",M.actual_parent===C.acceptance_commit&&M.actual_parent_tree===I.actual_parent.tree.sha);
 for(const[n,p]of Object.entries(M.files))ck("manifest/"+n,eq(H(f[n]),p));
 for(const[n,p]of Object.entries(P.input_pins))ck("input-pin/"+n,eq(H(f[n]),p));
 ck("binding/identity",B.source_commit===I.source_commit&&B.source_tree===I.source_tree&&B.source_subtree===I.source_subtree&&B.parent_commit===C.acceptance_commit);
 ck("binding/all-files",B.files.length===coreFiles.length&&B.files.every(r=>eq(H(f[r.name]),triple(r))));
 ck("binding/contract",BQ.reviewed_source_commit===I.source_commit&&BQ.actual_source_tree===I.source_tree&&BQ.actual_source_subtree===I.source_subtree);
 ck("plan/status",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING");
 ck("plan/unarmed",["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 ck("plan/owner",P.owner==="Root95"&&P.source_author==="Native117 /root/native117_retry"&&P.forbidden_ref_mutation===true&&P.automatic_retry===false);
 ck("plan/data-only",P.native_processes===0&&P.accepted_proof_replays===0&&P.original_download_limit===1&&P.per_original_download_limit===1);
 ck("plan/mutations",eq(P.allowed_api_mutations,["git/blobs","git/trees","git/commits"]));
 ck("plan/counts",P.group_count===1&&P.selected_module_count===3&&P.full_endpoint_count===9&&P.selected_member_count===24);
 ck("plan/order",eq(P.module_order,R.verified_accepted_modules)&&eq(P.module_order,K.providers.map(p=>p.module)));
 ck("plan/casepin",P.cases.length===1&&P.cases[0].case_id===K.case_id&&eq(P.cases[0].pin,H(f[P.cases[0].path])));
 ck("plan/current-paths",P.output_prefix==="research/checkpoints/serotine95-received-upper-fourth-original"&&P.workflow_path===".github/workflows/research-serotine95-receive-upper-fourth.yml"&&K.output_prefix===P.output_prefix+"/"+K.case_id);
 ck("plan/old-workflows",P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-three-fourth-four.yml")&&P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml"));
 ck("contract/pins",eq(Q.prepared_plan_pin,H(f["RECEIVE_PLAN.json"]))&&eq(Q.receiver_pin,H(f["receive_originals.py"]))&&eq(Q.validator_pin,H(f["validate_originals.py"]))&&eq(Q.workflow_pin,H(f["workflow_candidate.yml.txt"])));
 ck("contract/bound-literal",Object.keys(Q).filter(k=>k!=="reviewed_source_commit").every(k=>eq(Q[k],BQ[k])));
 ck("contract/independence",Q.two_distinct_non_author_reviewers_required===true&&Q.author==="Native117 /root/native117_retry"&&Q.report_directory===C.prefix+"/control-reviews/");
 const receiver=f["receive_originals.py"],baseline=ref("baseline:receive_originals.py");
 ck("guard/plan-schema",receiver.includes('config["schema"] == "'+P.schema+'"'));
 ck("guard/report-schema",receiver.includes('report["schema"] == "'+Q.report_schema+'"'));
 ck("guard/frozen-first",receiver.indexOf('config["status"] == "FROZEN_ONE_ORIGINAL_RECEIVE"')<receiver.indexOf('commit = api_json("git/commits/" + head)'));
 ck("guard/current-prefix",receiver.includes('PREFIX = "'+C.prefix+'"')&&!receiver.includes(C.baseline_prefix));
 ck("guard/original-ids",receiver.includes("ORIGINAL_IDS = ((52362779322, 18077828936),)")&&!receiver.includes("18072411689"));
 ck("guard/author-excluded",receiver.includes('report["reviewer"] != "Native117 /root/native117_retry"')&&receiver.includes('require(len(reviewers) == 2'));
 ck("guard/six-freeze-fields",receiver.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 ck("guard/multipliers",(receiver.match(/3 \* len\(verified\)/g)||[]).length===2&&receiver.includes('"original_stage_receipts": 9,\n        "received_original_requests": 1,'));
 for(const[role,baseName,currentName]of[["receiver","baseline:receive_originals.py","receive_originals.py"],["workflow","baseline:workflow_candidate.yml.txt","workflow_candidate.yml.txt"]]){
  let s=ref(baseName);const delta=D[role];ck("delta/"+role+"/before",eq(H(s),delta.before));
  for(let i=0;i<delta.frames.length;i++){const g=delta.frames[i];ck("delta/"+role+"/"+i+"/occurrences",s.split(g.before).length-1===g.count);s=s.split(g.before).join(g.after);}
  ck("delta/"+role+"/forward",s===f[currentName]&&eq(H(s),delta.after));
  for(const g of [...delta.frames].reverse())s=s.split(g.after).join(g.before);
  ck("delta/"+role+"/inverse",s===ref(baseName));
 }
 ck("delta/counts",D.receiver.frames.length===8&&D.receiver.frames.reduce((n,x)=>n+x.count,0)===17&&D.workflow.frames.length===2);
 function blocks(s){const a=[...s.matchAll(/^(def|class) ([A-Za-z_]\w*)[(:]/gm)];return Object.fromEntries(a.map((m,i)=>[m[2],s.slice(m.index,i+1<a.length?a[i+1].index:s.indexOf("\nif __name__",m.index)>=0?s.indexOf("\nif __name__",m.index):s.length)]));}
 const oldBlocks=blocks(baseline),newBlocks=blocks(receiver);
 for(const x of D.receiver.callable_ledger)ck("block/"+x.name,eq(H(oldBlocks[x.name]),x.before)&&eq(H(newBlocks[x.name]),x.after)&&x.literal===(oldBlocks[x.name]===newBlocks[x.name]));
 ck("blocks/exact",D.receiver.callable_ledger.length===26&&D.receiver.callable_ledger.filter(x=>x.literal).length===22&&eq(D.receiver.callable_ledger.filter(x=>!x.literal).map(x=>x.name),["review_gate","publish_group","publish_batch","main"]));
 ck("literal/validator",f["validate_originals.py"]===ref("baseline:validate_originals.py")&&H(f["validate_originals.py"]).bytes===14690);
 ck("literal/stage",f["NativeGate.stage.py.txt"]===ref("baseline:NativeGate.stage.py.txt")&&H(f["NativeGate.stage.py.txt"]).bytes===5290&&ref("native:prepare_next_history_gate.py").includes(f["NativeGate.stage.py.txt"]));
 ck("literal/serializer",ref("native:prepare_next_history_gate.py").includes(T.original_record_function.text)&&eq(H(T.original_record_function.text),T.original_record_function.pin));
 ck("literal/runtime-intake",ref("intake:current")===ref("intake:baseline"));
 ck("literal/runtime-expectation",eq(K.runtime,JSON.parse(ref("baseline:cases/run-52347558013/CASE.json")).runtime));
 ck("runtime/checker-current",K.runtime.checker_sha256===R.declared_checker_sha256&&R.accepted.every(a=>a.checker.sha256===K.runtime.checker_sha256));
 ck("workflow/current",f["workflow_candidate.yml.txt"].includes(C.prefix+"/receive_originals.py")&&f["workflow_candidate.yml.txt"].includes(C.prefix+"/validate_originals.py")&&!f["workflow_candidate.yml.txt"].includes(C.baseline_prefix));
 ck("workflow/candidate-only",coreFiles.every(n=>!n.startsWith(".github/")));

 ck("result/status",R.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&R.transcript_valid===true&&R.full_cohort_native_acceptance===true&&R.checks_failed===0&&R.checks_passed===354);
 ck("result/counts",R.native_stage_count===9&&R.accepted_module_count===3&&R.accepted_endpoint_count===9&&R.retained_provider_count===129);
 ck("result/identity",eq(R.identity,{run_id:C.run_id,job_id:C.job_id,run_attempt:1,head:C.head})&&R.source_core===C.native_core);
 ck("result/terminal",R.original_metadata.run.status==="completed"&&R.original_metadata.run.conclusion==="success"&&R.original_metadata.job.status==="completed"&&R.original_metadata.job.conclusion==="success");
 ck("result/no-reexecution",R.native_processes===0&&R.artifact_requests===0&&R.opaque_body_reads===0&&R.ref_mutations===0);
 ck("acceptance/identity",A.run_id===C.run_id&&A.job_id===C.job_id&&A.run_attempt===1&&A.activation_commit===C.head&&A.runtime_source===C.native_core);
 ck("acceptance/latches",A.original_requests===1&&A.wrapper_invocations===1&&A.generic_invocations===1&&A.original_closed&&A.parser_closed&&A.archive_requests===0);
 ck("acceptance/records",eq(A.accepted,R.accepted)&&eq(A.accepted_authority,R.accepted_authority)&&eq(A.full_type_inventory,R.full_type_inventory));
 ck("acceptance/context",A.retained_provider_count===129&&A.prospective_provider_count_after_receiving===132&&A.receiving_complete===false);
 const arts=read("ARTIFACT_METADATA.json"),selected=arts.artifacts.filter(a=>a.id===C.artifact_id);
 ck("artifact/unique",selected.length===1);const art=selected[0];
 ck("artifact/id-head",art.workflow_run.id===C.run_id&&art.workflow_run.head_sha===C.head&&art.expired===false&&art.name===K.original.artifact_name);
 ck("artifact/outer",art.size_in_bytes===C.outer_zip_bytes&&art.digest==="sha256:"+C.outer_zip_sha256&&K.original.zip_bytes===C.outer_zip_bytes&&K.original.zip_sha256===C.outer_zip_sha256);
 ck("artifact/inner",R.original_inner_bundle.bytes===C.inner_tar_bytes&&R.original_inner_bundle.sha256===C.inner_tar_sha256&&K.original.tar_bytes===C.inner_tar_bytes&&K.original.tar_sha256===C.inner_tar_sha256&&K.original.tar_member===R.original_inner_bundle.member);
 ck("case/original-identity",K.original.run_id===C.run_id&&K.original.job_id===C.job_id&&K.original.head===C.head&&K.original.run_attempt===1&&K.original.artifact_id===C.artifact_id);
 ck("case/latches",K.archive_latch.state==="UNREQUESTED0"&&K.archive_latch.requests===0&&K.archive_latch.maximum_requests===1&&K.archive_latch.owner==="Root95"&&K.original_terminal_latch==="CLOSED_SPENT1"&&K.saved_parser_latch==="CLOSED_SPENT1");
 ck("case/accounting",K.original_parser_entry_accounting.original_acquisitions===1&&K.original_parser_entry_accounting.wrapper_entries===1&&K.original_parser_entry_accounting.generic_validator_entries===1&&K.original_parser_entry_accounting.rejected_before_generic===0);
 ck("case/scope",f["cases/"+K.case_id+"/ORIGINAL_SCOPE.json"]===ref("actual:ORIGINAL_SCOPE.json")&&eq(K.original_scope,JSON.parse(ref("actual:ORIGINAL_SCOPE.json")))&&eq(K.original_scope_pin,H(ref("actual:ORIGINAL_SCOPE.json"))));
 ck("case/accepted",eq(K.original_accepted_records,R.accepted)&&eq(K.original_partition,R.partition)&&K.full_cohort_acceptance_present===true&&K.original_conclusion==="success");
 ck("case/inventory",f["FULL_TYPE_INVENTORY.json"]===ref("native:FULL_TYPE_INVENTORY.json")&&eq(read("FULL_TYPE_INVENTORY.json"),R.full_type_inventory));
 ck("case/context129",K.original_old_module_count===129&&U.providers.length===129&&Object.keys(K.expected_old_objects).length===129&&eq(K.expected_old_objects,R.complete_expected_old_objects));
 for(const p of U.providers)ck("old129/"+p.module,eq(K.expected_old_objects[p.module],pair(p.object)));
 ck("case/shared",eq(K.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 const available=new Map(U.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}])),sourceMap=Object.fromEntries(K.providers.map(p=>[p.module,p.source.sha256])),before=Object.fromEntries(K.providers.map(p=>[p.module,null])),members=new Set(Object.values(K.shared_member_paths)),allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 function pyJson(value,level=0){
  const ascii=s=>JSON.stringify(s).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0")),indent=n=>" ".repeat(n*2);
  if(value===null)return"null";if(typeof value==="string")return ascii(value);if(typeof value==="boolean")return value?"true":"false";if(typeof value==="number"){if(!Number.isFinite(value))throw Error("Nonfinite");return JSON.stringify(value);}
  if(Array.isArray(value))return value.length?"[\n"+value.map(v=>indent(level+1)+pyJson(v,level+1)).join(",\n")+"\n"+indent(level)+"]":"[]";
  const keys=Object.keys(value).sort();return keys.length?"{\n"+keys.map(k=>indent(level+1)+ascii(k)+": "+pyJson(value[k],level+1)).join(",\n")+"\n"+indent(level)+"}":"{}";
 }
 let known=0,receiptCount=0;
 for(let i=0;i<K.providers.length;i++){
  const p=K.providers[i],a=R.accepted_authority[i],rec=p.accepted_record,id="provider/"+(i+1),short=p.module.split(".").pop()+".lean.txt",src=f["cases/"+K.case_id+"/sources/"+short],aud=f["cases/"+K.case_id+"/audits/"+short],index=i+1,path=p.module.replaceAll(".","/");
  ck(id+"/index",p.original_target_index===index&&a.module===p.module&&K.original_scope.targets[i].module===p.module);
  ck(id+"/source",eq(H(src),p.source)&&eq(p.source_authority,a.source_origin)&&eq(p.source,triple(a.source_origin))&&src===ref("native:sources/"+short));
  ck(id+"/audit",eq(H(aud),p.audit)&&eq(p.audit_authority,a.audit_origin)&&eq(p.audit,triple(a.audit_origin))&&aud===ref("native:sources/ImportedAudit"+index+".lean.txt"));
  ck(id+"/record",eq(rec,R.accepted[i])&&eq(rec,a.accepted_record));
  ck(id+"/origin",rec.source_commit===C.head&&rec.original_source_packet_commit===C.native_core&&rec.source_bytes===p.source.bytes&&rec.source_sha256===p.source.sha256&&eq(rec.object,p.object));
  ck(id+"/standalone",p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&p.accepted_key===null&&rec.trace===null&&rec.canonical_replay_key===null&&rec.canonical_verifier_invoked===false&&rec.ledger_written===false);
  ck(id+"/no-old-credit",rec.old_module_builds===0&&rec.old_module_replays===0&&rec.old_mathematical_credit===0);
  ck(id+"/full-type",eq(p.full_type,R.full_type_inventory.modules[i])&&eq(p.full_type,a.full_type_inventory)&&eq(p.endpoints,rec.endpoints)&&rec.explicit_imported_types===p.endpoints.length);
  for(const name of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck(id+"/"+name,eq(Object.keys(p.full_type[name]).sort(),p.endpoints.slice().sort()));
  for(const ep of p.endpoints)ck(id+"/axioms/"+ep,Array.isArray(rec.observed_axioms[ep])&&new Set(rec.observed_axioms[ep]).size===rec.observed_axioms[ep].length&&rec.observed_axioms[ep].every(x=>allowed.has(x)));
  const imports=src.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));ck(id+"/imports",eq(imports,p.imports)&&eq(imports,a.imports));
  ck(id+"/direct-keys",eq(Object.keys(p.direct_dependency_pins).sort(),imports.slice().sort()));
  for(const dep of imports)ck(id+"/direct/"+dep,available.has(dep)&&eq(available.get(dep),p.direct_dependency_pins[dep]));
  const paths={source:"actual-target-files/"+path+".lean",object:"actual-target-files/"+path+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json"};
  for(const kind of["compile","replay","audit"])paths[kind+"_receipt"]="stages/"+String(index).padStart(2,"0")+"-"+kind+".json";
  ck(id+"/member-paths",eq(paths,p.member_paths));for(const name of Object.values(paths)){ck(id+"/unique/"+name,!members.has(name)&&!name.startsWith("/")&&!name.split("/").some(x=>x===".."||x==="."));members.add(name);}
  const after={...before,[p.module]:p.object};
  ck(id+"/context",rec.dependency_context_sha256===K.dependency_context_sha256&&a.dependency_context_sha256===K.dependency_context_sha256);
  for(let j=0;j<3;j++){
   const kind=["compile","replay","audit"][j],name=String(index).padStart(2,"0")+"-"+kind,s=p.saved_stage_records[j],original=a.original_stage_records[j],{name:ignored,...raw}=original,pin=H(pyJson(raw)+"\n"),receipt=rec.stage_receipts[j],bound=T.serialized_record_pins.find(x=>x.name===name);
   receiptCount++;known+=pin.bytes;
   ck(id+"/"+kind+"/record",ignored===name&&eq(s,raw)&&eq(s,Object.fromEntries(Object.entries(R.stages[i*3+j]).filter(([k])=>k!=="name"))));
   ck(id+"/"+kind+"/receipt",receipt.name===name&&receipt.status==="PASS"&&receipt.sha256===pin.sha256&&eq(pin,triple(bound))&&a.original_stage_record_bindings[j].receipt_sha256===pin.sha256);
   ck(id+"/"+kind+"/pass",s.module===p.module&&s.kind===kind&&s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.warning_seen===false&&s.interrupted===false&&s.timed_out===false);
   ck(id+"/"+kind+"/source-map",eq(s.source_hashes_before,sourceMap)&&eq(s.source_hashes_after,sourceMap));
   ck(id+"/"+kind+"/object-map",eq(s.object_hashes_before,j===0?before:after)&&eq(s.object_hashes_after,after));
   ck(id+"/"+kind+"/context",s.dependency_context_sha256===K.dependency_context_sha256);
   ck(id+"/"+kind+"/direct",eq(s.direct_dependency_bindings,Object.fromEntries(imports.map(d=>[d,available.get(d).object]))));
   const lean=p.saved_stage_records[0].command[0],checker=rec.checker.path,expected=kind==="compile"?[lean,...K.runtime.flags,"-o",path+".olean",path+".lean"]:kind==="replay"?[checker,"-v",p.module]:[lean,...K.runtime.flags,"ImportedAudit"+index+".lean"];
   ck(id+"/"+kind+"/command",eq(s.command,expected)&&s.cwd===K.runtime.context_path);
   const env=s.environment,keys=["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE","TMPDIR"];
   ck(id+"/"+kind+"/env",eq(Object.keys(env).filter(k=>k!=="RUNNER_TRACKING_ID").sort(),keys.sort())&&env.LEAN_PATH===K.runtime.context_path&&env.LEAN_SYSROOT===lean.split("/").slice(0,-2).join("/")&&env.LC_ALL==="C"&&env.LEAN_NUM_THREADS===env.KERNEL_REPLAY_JOBS&&env.LEAN_NUM_THREADS===env.KERNEL_REPLAY_BATCH_SIZE&&env.LEAN_NUM_THREADS==="1");
   ck(id+"/"+kind+"/resources",s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1&&Number.isInteger(s.cpu_affinity[0])&&s.cpu_affinity[0]>=0&&["elapsed_seconds","aggregate_wall_seconds"].every(k=>Number.isFinite(s[k])&&s[k]>=0&&s[k]<=1200)&&/^[0-9a-f]{64}$/.test(s.log_sha256));
  }
  const recPin=H(pyJson(rec)+"\n");known+=recPin.bytes+p.source.bytes+p.audit.bytes+p.object.bytes;
  ck(id+"/accepted-serialization",eq(recPin,triple(T.serialized_accepted_record_pins.find(x=>x.module===p.module))));
  before[p.module]=p.object;available.set(p.module,{source:pair(p.source),object:pair(p.object)});
 }
 ck("members/count",members.size===24&&K.selected_member_count===24&&receiptCount===9);
 ck("caps/object",K.limits.max_object_bytes===Math.max(...K.providers.map(p=>p.object.bytes))&&K.limits.max_object_bytes===2969992);
 ck("caps/selected",known===5168353&&K.limits.max_selected_total_bytes===known+3*1048576&&K.limits.max_selected_total_bytes===8314081&&IA.caps.conservative_selected_total_bound===8314081);
 ck("caps/archive",K.limits.max_zip_bytes===C.outer_zip_bytes&&K.limits.max_tar_gzip_bytes===C.inner_tar_bytes&&K.limits.max_zip_uncompressed_bytes===C.inner_tar_bytes&&K.limits.max_total_uncompressed_bytes===134217728);
 ck("authority/refs",IA.result_origin.commit===C.accepted_result&&IA.acceptance_origin.commit===C.acceptance_commit&&IA.artifact_metadata_origin.commit===C.acceptance_commit);
 ck("authority/zero-author-actions",Object.values(IA.author_accounting).every(x=>x===0));
 return{schema:"p196-upper-fourth-receiver-author-source-checks-v1",checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out,old_suite_replays:0,receiver_invocations:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0};
};
