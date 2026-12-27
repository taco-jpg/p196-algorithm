function reviewReceiver6(I,H){
const rows=[],eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),clone=x=>JSON.parse(JSON.stringify(x));
function sort(v){return Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;}
function add(id,p,detail){rows.push({id,pass:!!p,...(detail===undefined?{}:{detail})});}
const F=I.files,R=F["receive_originals.py"],V=F["validate_originals.py"],W=F["workflow_candidate.yml.txt"],P=JSON.parse(F["RECEIVE_PLAN.json"]),C=JSON.parse(I.current_contract),D=JSON.parse(F["CONTROL_DELTA.json"]),B=I.author.baseline;
add("source core is actual immutable917",I.source_commit==="91778176b14c3720e6e1caa37c0f091af3b213c8"&&I.core_metadata.sha===I.source_commit&&I.core_metadata.tree.sha==="783928daaa910261071dd709d8817ad01795b1e7");
add("bound child and final exact linear parents",eq(I.bound_metadata.parents.map(x=>x.sha),[I.source_commit])&&eq(I.author_final_metadata.parents.map(x=>x.sha),[I.bound_commit]));
add("all88 current core complete readbacks match actual leaves",I.core_readbacks.length===88&&I.core_readbacks.every(x=>{const e=I.core_tree.tree.find(e=>e.path===x.path);return e&&e.type==="blob"&&e.mode==="100644"&&e.size===x.pin.bytes&&e.sha===x.pin.git_blob;}));
add("all16 later file versions match actual final leaves",I.current_readbacks.length===16&&I.current_readbacks.every(x=>{const e=I.author_final_tree.tree.find(e=>e.path===x.path);return e&&e.type==="blob"&&e.mode==="100644"&&e.size===x.pin.bytes&&e.sha===x.pin.git_blob;}));
for(const [name,text]of Object.entries(F)){const r=I.core_readbacks.find(x=>x.path===name);add("review input whole current text "+name,r&&eq(H(text),r.pin));}
const coreContract=JSON.parse(F["REVIEW_CONTRACT.json"]),coreReady=JSON.parse(F["READINESS.json"]),nowReady=JSON.parse(I.current_readiness);
add("current contract only actual source identity bound",eq({...C,reviewed_source_commit:null},coreContract)&&C.reviewed_source_commit===I.source_commit);
add("current readiness only actual source identity bound",eq({...nowReady,source_commit:null},coreReady)&&nowReady.source_commit===I.source_commit);
add("program workflow plan CASE bodies unchanged through final",I.core_tree.tree.filter(e=>["receive_originals.py","validate_originals.py","workflow_candidate.yml.txt","RECEIVE_PLAN.json"].includes(e.path)||e.path.startsWith("cases/")).every(e=>I.author_final_tree.tree.some(x=>x.path===e.path&&x.sha===e.sha&&x.size===e.size)));
add("runtime hashes equal bound contract",eq(H(R),C.receiver_pin)&&eq(H(V),C.validator_pin)&&eq(H(W),C.workflow_pin)&&eq(H(F["RECEIVE_PLAN.json"]),C.prepared_plan_pin));
add("prepared scope has zero future activation identities",P.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
add("exact2/6/8/48 scope",P.group_count===2&&P.selected_module_count===6&&P.full_endpoint_count===8&&P.selected_member_count===48&&new Set(P.module_order).size===6);
add("two one-shot owners, zero proof/ref operations",P.original_download_limit===2&&P.per_original_download_limit===1&&P.automatic_retry===false&&P.forbidden_ref_mutation===true&&P.native_processes===0&&P.accepted_proof_replays===0);
add("future native path excluded",P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml")&&P.forbidden_active_workflows.length===11&&eq(P.forbidden_active_workflows,C.forbidden_active_workflows));
add("complete validator exact previously received implementation",V===B.validator.text&&eq(H(V),B.validator.pin));
for(const name of["receive_originals.py","workflow_candidate.yml.txt"]){let forward=name==="receive_originals.py"?B.receiver.text:B.workflow.text,inverse=F[name];const before=forward,frames=D.frames.filter(x=>x.file===name);let occurrences=true;for(const f of frames){occurrences=occurrences&&forward.split(f.before).length-1===f.count;forward=forward.split(f.before).join(f.after);}for(const f of [...frames].reverse()){occurrences=occurrences&&inverse.split(f.after).length-1===f.count;inverse=inverse.split(f.after).join(f.before);}add("all reversible complete frames "+name,occurrences&&forward===F[name]&&inverse===before);}
add("exact29 frames",D.frames.length===29);
const blocks=s=>{const marks=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];return Object.fromEntries(marks.map((m,i)=>[m[1],s.slice(m.index,i+1<marks.length?marks[i+1].index:s.length)]));},old=blocks(B.receiver.text),current=blocks(R),changed=Object.keys(old).filter(k=>old[k]!==current[k]);
add("five changed callable blocks and21 literal blocks",eq(changed,["review_gate","receive","publish_group","publish_batch","main"])&&Object.keys(old).length===26&&eq(Object.keys(old),Object.keys(current)));
const descriptor=s=>s.slice(s.indexOf("    descriptor = {"),s.indexOf("    raw = json_bytes(descriptor)"));
add("literal verified v2 descriptor construction",descriptor(R)===descriptor(B.receiver.text)&&descriptor(R).includes('"p196-verified-original-modules-receiving-v2"'));
for(const entry of I.upstream_bindings){const rr=[...Object.values(B),...I.author.groups.flatMap(g=>[g.case,...Object.values(g.inputs.files)])].find(r=>r.origin.commit===entry.origin.commit&&r.origin.path===entry.origin.path);const leaf=entry.binding.leaf;add("upstream actual text and leaf "+entry.name,rr&&eq(H(rr.text),entry.pin)&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===entry.pin.git_blob&&leaf.size===entry.pin.bytes);}


let totalModules=0,totalEndpoints=0,totalMembers=0;
const fixed=[[52148455639,17991352850,95,2],[52155028193,17994600286,104,4]];
for(let gi=0;gi<I.author.groups.length;gi++){
 const g=I.author.groups[gi],oldCase=JSON.parse(g.case.text),cas=JSON.parse(F["cases/"+oldCase.case_id+"/CASE.json"]),inputs=g.inputs.files;
 const scope=JSON.parse(inputs.scope.text),full=JSON.parse(inputs.full_types.text),union=JSON.parse(inputs.union.text),accept=JSON.parse(inputs.acceptance.text),bundle=JSON.parse(inputs.bundle.text),artifact=JSON.parse(inputs.artifact_metadata.text).artifacts.find(x=>x.id===cas.original.artifact_id);
 const n=cas.case_id,origin=cas.original,pair=v=>({bytes:v.bytes,sha256:v.sha256});
 totalModules+=cas.providers.length;totalEndpoints+=cas.providers.reduce((a,p)=>a+p.endpoints.length,0);totalMembers+=cas.selected_member_count;
 add(n+" only normalized CASE transport path",eq({...cas,output_prefix:oldCase.output_prefix},oldCase)&&cas.output_prefix===P.output_prefix+"/"+n);
 add(n+" fixed original identifiers and provider partition",eq([origin.run_id,origin.artifact_id,cas.original_old_module_count,cas.providers.length],fixed[gi])&&cas.original_conclusion==="failure"&&cas.full_cohort_acceptance_present===false);
 add(n+" exact original complete scope bytes",eq(H(F["cases/"+n+"/ORIGINAL_SCOPE.json"]),cas.original_scope_pin)&&F["cases/"+n+"/ORIGINAL_SCOPE.json"]===inputs.scope.text&&eq(cas.original_scope,scope)&&scope.source_commit===cas.original_source_packet_commit);
 add(n+" actual saved valid partial acceptance",accept.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&accept.checks_failed===0&&accept.transcript_valid===true&&accept.partial_acceptance_verified===true&&eq(accept.identity,{run_id:origin.run_id,job_id:origin.job_id,run_attempt:1,head:origin.head}));
 add(n+" whole accepted records and partition retained",eq(cas.original_accepted_records,accept.accepted)&&eq(cas.original_partition,accept.partition)&&eq(cas.providers.map(p=>p.module),accept.verified_accepted_modules));
 add(n+" exact historical provider count and object map",union.providers.length===cas.original_old_module_count&&new Set(union.providers.map(x=>x.module)).size===union.providers.length&&eq(cas.expected_old_objects,Object.fromEntries(union.providers.map(x=>[x.module,pair(x.object)]))));
 add(n+" distinct historical context hash",cas.dependency_context_sha256===accept.accepted[0].dependency_context_sha256&&/^[a-f0-9]{64}$/.test(cas.dependency_context_sha256));
 add(n+" archive pin matches saved GitHub metadata",artifact&&artifact.id===origin.artifact_id&&artifact.workflow_run.id===origin.run_id&&artifact.workflow_run.head_sha===origin.head&&artifact.size_in_bytes===origin.zip_bytes&&artifact.digest==="sha256:"+origin.zip_sha256&&!artifact.expired);
 const rawTar=bundle.gzip_tar||bundle.raw_tar_gzip;
 add(n+" raw gzip tar pin remains separate from ZIP",rawTar.member===origin.tar_member&&rawTar.bytes===origin.tar_bytes&&rawTar.sha256===origin.tar_sha256&&origin.zip_sha256!==origin.tar_sha256);
 add(n+" exact bounded archive sizes and selected cap",cas.limits.max_zip_bytes===origin.zip_bytes&&cas.limits.max_zip_uncompressed_bytes===origin.tar_bytes&&cas.limits.max_tar_gzip_bytes===origin.tar_bytes&&cas.limits.max_tar_members===4096&&cas.limits.max_total_uncompressed_bytes===134217728&&cas.limits.max_metadata_bytes===1048576&&cas.limits.max_object_bytes===Math.max(...cas.providers.map(p=>p.object.bytes)));
 add(n+" closed terminal and parser, unrequested owner archive",cas.original_terminal_latch==="CLOSED_SPENT1"&&cas.saved_parser_latch==="CLOSED_SPENT1"&&cas.archive_latch.owner==="Root95"&&cas.archive_latch.state==="UNREQUESTED0"&&cas.archive_latch.requests===0&&cas.archive_latch.maximum_requests===1);
 add(n+" immutable original runtime and strict flags",eq(cas.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&cas.runtime.address_space_limit_bytes===8589934592&&cas.runtime.max_native_wall_seconds===1200&&cas.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&cas.runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 const available=Object.fromEntries(union.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
 const wanted={dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"},names=Object.values(wanted),sourceHashes=Object.fromEntries(scope.targets.map(t=>[t.module,t.source_sha256]));
 add(n+" shared original member paths",eq(cas.shared_member_paths,wanted));
 for(const p of cas.providers){
  const index=p.original_target_index,t=scope.targets[index-1],short=p.module.split(".").pop()+".lean.txt",source=F["cases/"+n+"/sources/"+short],audit=F["cases/"+n+"/audits/"+short],rec=p.accepted_record,tag=n+"/"+p.module.split(".").pop();
  add(tag+" original target index and source authority",t.module===p.module&&p.source_authority.commit===t.source_origin_commit&&p.source_authority.path===t.source_origin_path);
  add(tag+" original audit authority",p.audit_authority.commit===t.audit_origin_commit&&p.audit_authority.path===t.audit_origin_path);
  add(tag+" exact selected source and audit bytes",eq(H(source),p.source)&&eq(H(audit),p.audit)&&p.source.sha256===t.source_sha256&&p.audit.sha256===t.audit_sha256);
  add(tag+" literal accepted record and measured object",eq(rec,accept.accepted.find(x=>x.module===p.module))&&eq(rec.object,p.object)&&rec.source_bytes===p.source.bytes&&rec.source_sha256===p.source.sha256);
  add(tag+" complete endpoint and full-type tuple",eq(p.full_type,full.modules.find(x=>x.module===p.module))&&eq(rec.endpoints,p.endpoints)&&rec.explicit_imported_types===p.endpoints.length&&eq(Object.keys(p.full_type.raw_public_types).sort(),[...p.endpoints].sort()));
  add(tag+" every raw type present in original source and audit",Object.values(p.full_type.raw_public_types).every(s=>source.includes(s)&&audit.includes(s)));
  const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
  add(tag+" exact direct imports and topological source/object pairs",eq(imports,p.imports)&&eq(Object.keys(p.direct_dependency_pins).sort(),[...imports].sort())&&imports.every(d=>available[d]&&eq(available[d],p.direct_dependency_pins[d])));
  add(tag+" standalone authority remains null",p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&rec.trace===null&&rec.canonical_replay_key===null&&rec.canonical_verifier_invoked===false&&rec.ledger_written===false);
  add(tag+" original axiom whitelist without duplicates",eq(Object.keys(rec.observed_axioms).sort(),[...p.endpoints].sort())&&Object.values(rec.observed_axioms).every(v=>new Set(v).size===v.length&&v.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  const modulePath=p.module.replaceAll(".","/"),paths={source:"actual-target-files/"+modulePath+".lean",object:"actual-target-files/"+modulePath+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json"};
  for(const k of["compile","replay","audit"])paths[k+"_receipt"]="stages/"+String(index).padStart(2,"0")+"-"+k+".json";
  add(tag+" all seven exact original member names",eq(paths,p.member_paths));names.push(...Object.values(paths));
  const before=Object.fromEntries(scope.targets.map((t,j)=>[t.module,j<index-1?(accept.accepted.find(x=>x.module===t.module)?.object??null):null])),after={...before,[p.module]:p.object};
  for(const[k,ri]of["compile","replay","audit"].map((k,i)=>[k,i])){
   const name=String(index).padStart(2,"0")+"-"+k,st=accept.stages.find(x=>x.name===name),binding=accept.stage_record_bindings.find(x=>x.name===name),rr=rec.stage_receipts[ri];
   add(tag+" "+k+" exact PASS receipt identity",st&&binding&&st.status==="PASS"&&st.module===p.module&&st.kind===k&&st.returncode===0&&st.failure===null&&!st.warning_seen&&!st.timed_out&&!st.interrupted&&rr.name===name&&rr.status==="PASS"&&rr.sha256===binding.receipt_sha256);
   add(tag+" "+k+" source and SAME original object maps",eq(st.source_hashes_before,sourceHashes)&&eq(st.source_hashes_after,sourceHashes)&&eq(st.object_hashes_before,k==="compile"?before:after)&&eq(st.object_hashes_after,after));
   add(tag+" "+k+" direct dependency objects and context",eq(st.direct_dependency_bindings,Object.fromEntries(imports.map(x=>[x,available[x].object])))&&st.dependency_context_sha256===cas.dependency_context_sha256);
   const checker=rec.checker.path,lean=checker.replace("/checker/.lake/build/bin/lean4checker","/toolchain/bin/lean");
   const command=k==="compile"?[lean,...cas.runtime.flags,"-o",modulePath+".olean",modulePath+".lean"]:k==="replay"?[checker,"-v",p.module]:[lean,...cas.runtime.flags,"ImportedAudit"+index+".lean"];
   add(tag+" "+k+" exact official command and resources",eq(st.command,command)&&st.cwd===cas.runtime.context_path&&st.address_space_limit_bytes===cas.runtime.address_space_limit_bytes&&st.cpu_affinity.length===1&&Number.isInteger(st.cpu_affinity[0])&&st.cpu_affinity[0]>=0&&["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(x=>st.environment[x]==="1")&&["elapsed_seconds","aggregate_wall_seconds"].every(x=>Number.isFinite(st[x])&&st[x]>=0&&st[x]<=1200));
  }
  available[p.module]={source:pair(p.source),object:p.object};
 }
 add(n+" exact disjoint selected member set",names.length===cas.selected_member_count&&new Set(names).size===names.length&&cas.selected_member_count===3+7*cas.providers.length);
 add(n+" selected cap admits every measured body plus bounded metadata",cas.limits.max_selected_total_bytes>=cas.providers.reduce((n,p)=>n+p.source.bytes+p.object.bytes+p.audit.bytes,0)+(3+4*cas.providers.length)*1048576);
}
add("combined exact six/eight/48 boundary",totalModules===6&&totalEndpoints===8&&totalMembers===48);
add("largest original object has explicit4572216 bound",JSON.parse(F["cases/run-52155028193/CASE.json"]).limits.max_object_bytes===4572216);


const contains=(label,text,need)=>add(label,need.every(s=>text.includes(s)));
contains("review gate pins exact actual source and six-field freeze",R,[
 'git_show(source, PREFIX + "/" + name) == raw','sha(prepared) == config["prepared_plan_sha256"]',
 'changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")',
 '{k: v for k, v in config.items() if k not in changed} ==','[row["sha"] for row in commit["parents"]] == [config["activation_base"]]']);
contains("current two distinct controls required before any original request",R,[
 'report["source_commit"] == source','report["checks_failed"] == 0','report["checks_passed"] > 0',
 'report["receiver_sha256"] == sha(receiver_raw)','report["validator_sha256"] == sha(validator_raw)',
 'report["workflow_sha256"] == sha(workflow_raw)','report["prepared_plan_sha256"] == sha(prepared)',
 'report["reviewer"] != "Incoming / incoming_repair_gate"','len(reviewers) == 2']);
contains("scoped API and anonymous single redirect",current.api,[
 'suffix in ORIGINAL_READS','suffix in ("git/blobs", "git/trees", "git/commits")',
 'suffix in ORIGINAL_ZIPS','OPENER.open(request, timeout=60)','OPENER.open(anonymous, timeout=60)',
 'headers={"User-Agent": SAFE_HEADERS["User-Agent"]}','parsed.scheme == "https"',
 'not parsed.username and not parsed.password','parsed.port in (None, 443)']);
add("only two Git read-only child processes",eq([...R.matchAll(/subprocess\.check_output\(\[([^\]]+)\]/g)].map(m=>m[1]),['"git", "show", commit + ":" + str(relative(path))','"git", "rev-parse", "HEAD"'])&&!/(?:subprocess\.(?:run|Popen|call)|os\.system|execv|shell\s*=\s*True)/.test(R+V));
contains("input pins and actual canonical paths frozen before receive",current.review_gate,[
 'pins(path.read_bytes()) == pin','validator.expected_member_paths(case)',
 'pins(scope_raw) == case["original_scope_pin"]','case["output_prefix"] == config["output_prefix"] + "/" + case["case_id"]']);
contains("latch persisted before sole original ZIP request",current.receive,[
 'group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})',
 'STATE["original_download_requests"] += 1','STATE["original_download_requests"] <= 2',
 'record_state()','with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True)']);
add("latch order and only one ZIP expression",current.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')<current.receive.indexOf('with api("actions/artifacts/"')&&(R.match(/with api\("actions\/artifacts\//g)||[]).length===1);
contains("retain streamed original bytes before interpretation",R,['with destination.open("xb") as saved:','saved.flush()','copy_bounded(stream, archive_path, limits["max_zip_bytes"])','"actual_zip": pins(raw)','original["zip_sha256"]','ORIGINAL_BUNDLE.tar.gz','original["tar_sha256"]']);
contains("no extractall and exact selected archive whitelist",R,['validator.expected_member_paths(case)','item.isfile()','not item.issparse()','set(members) == set(wanted)']);
add("no broad archive extraction",!(R+V).includes("extractall")&&!(R+V).includes(".extract("));
contains("exact original metadata checked at execution",current.verify_original_metadata,['artifact["expired"] is False','artifact["digest"] ==','original["zip_sha256"]','len(selected) == 1','original["job_id"]','original["run_attempt"] == 1']);
contains("sequential publication before second request",current.main,['for case in cases:','members, verified, work = receive(case, validator)','parent = publish_group(config, case, members, verified, work, parent)','publish_batch(config, cases, parent)']);
contains("all failure states preserve one-shot custody",current.main,['FAILED_BEFORE_ORIGINAL_REQUEST','CLOSED_VERIFIED_PUBLICATION_INCOMPLETE','CLOSED_BYTES_VERIFIED_MEMBERS_REJECTED','UNKNOWN_NO_RETRY','FAILED_NO_AUTOMATIC_RETRY','retained_zip','retained_tar_gzip']);
contains("Git publication refuses overwrite and verifies returned leaves",current.publish_files,['tree_lookup(base_tree, path, cache) is None','actual["tree"]["sha"] == tree["sha"]','actual["parents"]','leaf["sha"] == pins(raw)["git_blob"]','leaf["size"] == len(raw)']);
contains("verified exact v2 metadata has original authority and no fake ledger",descriptor(R),['"original_source_packet_commit": case["original_source_packet_commit"]','"original_partition": case["original_partition"]','"full_public_types":','"case_origin":','"received_original_requests": 1','"canonical_keys": {module: None for module in verified}','"native_processes": 0','"ref_mutations": 0']);
contains("validator binds context and all SAME-object stages",V,[
 'sha(context_raw) == case["dependency_context_sha256"]','set(context["dependencies"]) == set(case["expected_old_objects"])',
 'context["scope_sha256"] == case["original_scope_pin"]["sha256"]',
 'record == provider["accepted_record"] == accepted[module]',
 'stage["object_hashes_before"] == (before if kind == "compile" else after)',
 'stage["object_hashes_after"] == after','stage["source_hashes_before"] == stage["source_hashes_after"] == source_hashes',
 'stage["direct_dependency_bindings"] == {dep: available[dep]["object"] for dep in imports}']);
contains("validator uses measured source/object/audit and topology",V,[
 'pins(members[paths[role]]) == provider[role]','pair(pins(members[paths["object"]])) == provider["object"]',
 'available[dep] == provider["direct_dependency_pins"][dep]','available[module] = {"source": pair(provider["source"]), "object": provider["object"]}']);
contains("workflow limits and preserved local failure artifacts",W,['fetch-depth: 0','persist-credentials: false','actions: read','contents: write','timeout-minutes: 12','ulimit -v 1048576','ulimit -t 180','timeout --signal=TERM --kill-after=10s 600 python3 -u','if: always()','retention-days: 90']);
add("workflow syntax check precedes receive",W.indexOf("python3 -m py_compile")>=0&&W.indexOf("python3 -m py_compile")<W.indexOf('python3 -u '));
add("no candidate proof-resource widening",V.includes('stage["address_space_limit_bytes"] == runtime["address_space_limit_bytes"]')&&W.includes("ulimit -s 65536")&&!/lean(?:4checker)? [^-]/.test(W));
const reproduction=I.author_reproduction.result;
add("whole published author source/model/binding reproduction retained separately",reproduction.source.source_checks_passed===217&&reproduction.source.source_checks_failed===0&&reproduction.source.boundary_models_passed===28&&reproduction.source.boundary_models_failed===0&&reproduction.binding.checks_passed===21&&reproduction.binding.checks_failed===0&&I.author_reproduction.external_processes===0);
return {schema:"p196-r134-receiver6-independent-static-result-v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows,qualification:"Current full-source and ordinary metadata inspection only. No Python execution, original parser invocation, archive/object acquisition, proof replay, native process or ref mutation."};
}
