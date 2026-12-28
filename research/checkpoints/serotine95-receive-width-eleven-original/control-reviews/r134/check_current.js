function checkWidthElevenReceiver(I,H){
 const checks=[],notes=[];
 const ok=(name,condition)=>checks.push({name,pass:!!condition});
 const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 const pin=(text,p)=>["bytes","sha256","git_blob"].every(k=>H(text)[k]===p[k]);
 const C=I.current,B=I.baseline,E=I.evidence,P=x=>JSON.parse(x);
 const plan=P(C["RECEIVE_PLAN.json"]),contract=P(C["REVIEW_CONTRACT.json"]);
 const c=P(C["cases/run-52189351223/CASE.json"]),scope=P(C["cases/run-52189351223/ORIGINAL_SCOPE.json"]);
 const acceptance=P(E.accepted),result=P(E.result),union=P(E.union117),closure=P(E.closure);
 const p=c.providers[0],module="P196.Actual196NongrowthAdjacency.Actual196WidthElevenProfile";
 const receiver=C["receive_originals.py"],validator=C["validate_originals.py"],workflow=C["workflow_candidate.yml.txt"];
 const delta=P(C["CONTROL_DELTA.json"]),functions=P(C["FUNCTION_BINDINGS.json"]),manifest=P(C["CURRENT_FILE_MANIFEST.json"]);
 const rows=I.core_tree.tree.filter(r=>r.type==="blob");
 ok("actual source core and approved sole parent",I.source_commit==="8f2b7d70f69f121103d8f86e9b48d3fa7d4d803b"&&I.core_metadata.sha===I.source_commit&&eq(I.core_metadata.parents.map(r=>r.sha),["c5ca3f07fbd75efca60af23682d8953d797fdcba"]));
 ok("actual complete source subtree",I.core_tree.truncated===false&&I.core_tree.sha===I.core_path.leaf.sha&&rows.length===20&&Object.keys(C).length===20);
 for(const row of rows)ok("actual leaf "+row.path,row.mode==="100644"&&H(C[row.path]).git_blob===row.sha&&H(C[row.path]).bytes===row.size);
 ok("manifest self exclusion and complete set",manifest.manifest_self_excluded===true&&manifest.files.length===19&&eq(manifest.files.map(r=>r.path).sort(),Object.keys(C).filter(k=>k!=="CURRENT_FILE_MANIFEST.json").sort()));
 for(const row of manifest.files)ok("whole declared pin "+row.path,pin(C[row.path],row));
 function blocks(s){const hits=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)/gm)];return Object.fromEntries(hits.map((h,i)=>[h[1],s.slice(h.index,i+1<hits.length?hits[i+1].index:s.length)]));}
 function frameCheck(name,before,after,group){
  ok(name+" complete pins",pin(before,group.before)&&pin(after,group.after));
  let v=before;
  for(const f of group.frames){const n=v.split(f.before).length-1;ok(name+" forward frame "+f.id,n===f.count);v=v.split(f.before).join(f.after);}
  ok(name+" complete forward equality",v===after);
  for(const f of [...group.frames].reverse()){if(v.split(f.after).length-1!==f.count)throw Error("Inverse frame count "+f.id);v=v.split(f.after).join(f.before);}
  ok(name+" complete inverse equality",v===before);
 }
 frameCheck("receiver",B["receive_originals.py"],receiver,delta.receiver);
 frameCheck("workflow",B["workflow_candidate.yml.txt"],workflow,delta.workflow);
 ok("exact declared narrow frame counts",delta.receiver.frames.length===18&&delta.workflow.frames.length===5&&delta.validator.changed===false);
 ok("entire validator literal",validator===B["validate_originals.py"]&&pin(validator,delta.validator.after)&&pin(validator,delta.validator.before));
 const oldBlocks=blocks(B["receive_originals.py"]),newBlocks=blocks(receiver),vBlocks=blocks(validator);
 ok("complete receiver function inventory",eq(Object.keys(newBlocks),functions.receiver_blocks.map(r=>r.name))&&Object.keys(newBlocks).length===26);
 for(const row of functions.receiver_blocks)ok("complete receiver block "+row.name,pin(oldBlocks[row.name],row.before)&&pin(newBlocks[row.name],row.after)&&row.literal===(oldBlocks[row.name]===newBlocks[row.name]));
 ok("only four bounded receiver blocks differ",eq(functions.changed_receiver_blocks,["review_gate","publish_group","publish_batch","main"])&&functions.unchanged_receiver_blocks.length===22);
 ok("complete validator block inventory",eq(Object.keys(vBlocks),functions.validator_blocks.map(r=>r.name))&&functions.validator_blocks.length===9);
 for(const row of functions.validator_blocks)ok("literal validator block "+row.name,row.literal===true&&pin(vBlocks[row.name],row.pin));
 const groupFrame=s=>s.slice(s.indexOf("    descriptor = {"),s.indexOf("    raw = json_bytes(descriptor)"));
 ok("complete group v2 constructor literal",groupFrame(receiver)===groupFrame(B["receive_originals.py"])&&groupFrame(receiver).includes('"p196-verified-original-modules-receiving-v2"'));
 ok("old program identities absent from current executable",!receiver.includes("52170111601")&&!receiver.includes("17999184046")&&!receiver.includes("R95_RECEIVE3_NATIVE8_")&&!workflow.includes("receive-three-originals-native8"));
 ok("exact current original API allowlist",receiver.includes("ORIGINAL_IDS = ((52189351223, 18006254316),)")&&receiver.includes('suffix in ORIGINAL_READS')&&receiver.includes('suffix in ORIGINAL_ZIPS'));
 ok("current author excluded and distinct reviewers required",receiver.includes('report["reviewer"] != "native117_retry /root/native117_retry"')&&receiver.includes('require(len(reviewers) == 2,')&&contract.author==="native117_retry /root/native117_retry");
 ok("prepared source is unarmed",plan.status==="PREPARED_DATA_ONLY_UNARMED"&&plan.activation_base===null&&plan.reviewed_source_commit===null&&plan.prepared_plan_sha256===null&&plan.root_review.status==="PENDING"&&plan.independent_review.status==="PENDING");
 ok("exact one group/provider/full2/ten members",plan.group_count===1&&plan.selected_module_count===1&&plan.full_endpoint_count===2&&plan.selected_member_count===10&&c.providers.length===1&&p.module===module&&c.selected_member_count===10);
 ok("fixed provider order",eq(plan.module_order,[module])&&p.original_target_index===1&&scope.targets[0].module===module);
 ok("one-shot plan and no proof process",plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false&&plan.forbidden_ref_mutation===true&&plan.native_processes===0&&plan.accepted_proof_replays===0);
 ok("six and only six activation binding fields",receiver.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")')&&receiver.includes('"Only six binding fields may change"'));
 ok("actual activation parent, push and attempt1 gates",receiver.includes('[row["sha"] for row in commit["parents"]] == [config["activation_base"]]')&&receiver.includes('os.environ.get("GITHUB_EVENT_NAME") == "push"')&&receiver.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 ok("current input pin set",Object.entries(plan.input_pins).every(([path,q])=>typeof C[path]==="string"&&pin(C[path],q)));
 ok("forbidden consumed workflow retained",plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml")&&plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-three-originals-native8.yml")&&new Set(plan.forbidden_active_workflows).size===plan.forbidden_active_workflows.length&&!plan.forbidden_active_workflows.includes(plan.workflow_path));
 ok("current workflow and plan pin",pin(workflow,plan.workflow_pin)&&plan.workflow_path===".github/workflows/research-serotine95-receive-width-eleven.yml");
 ok("workflow immutable resource and failure evidence clauses",workflow.includes("timeout-minutes: 12")&&workflow.includes("ulimit -v 1048576")&&workflow.includes("ulimit -s 65536")&&workflow.includes("ulimit -t 180")&&workflow.includes("timeout --signal=TERM --kill-after=10s 600 python3 -u")&&workflow.includes("if: always()")&&workflow.includes("persist-credentials: false"));
 ok("formal acceptance source and actual identity",acceptance.status==="NATIVE_ACCEPTED_RETENTION_PENDING"&&eq(acceptance.identity,result.identity)&&eq(acceptance.identity,{run_id:52189351223,job_id:161385140727,head:"d8b8e592a2d18cd0697b5219a9942d2cf2e707f1",run_attempt:1}));
 ok("formal accepted1/full2 and exact partial partition",result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&result.checks_passed===210&&result.checks_failed===0&&result.accepted_module_count===1&&result.accepted_endpoint_count===2&&eq(c.original_partition,result.partition)&&result.partition.failed.length===1&&result.partition.unattempted.length===5);
 ok("original accepted record retained literally",eq(p.accepted_record,acceptance.accepted)&&eq(c.original_accepted_records,[acceptance.accepted])&&eq(result.accepted,[acceptance.accepted]));
 ok("original source packet and partial cohort identity",c.original_source_packet_commit==="f443a3094737188294c7449b53adf6074c728985"&&c.original_conclusion==="failure"&&c.full_cohort_acceptance_present===false);
 ok("complete original frozen scope literal",C["cases/run-52189351223/ORIGINAL_SCOPE.json"]===E.original_scope&&eq(c.original_scope,scope)&&pin(E.original_scope,c.original_scope_pin)&&scope.status==="FROZEN"&&scope.targets.length===7&&scope.new_endpoint_count===11&&scope.old_module_count===117);
 ok("accepted source and original audit authority",p.source_authority.commit==="cdab7505376c38aaf40eb62ee4570618c7e956de"&&p.audit_authority.commit==="0deb5686023c895e8702182f240da76c662602a9"&&pin(C["cases/run-52189351223/sources/Actual196WidthElevenProfile.lean.txt"],p.source)&&pin(C["cases/run-52189351223/audits/Actual196WidthElevenProfile.lean.txt"],p.audit));
 ok("exact two full types and caller guards",p.endpoints.length===2&&eq(p.endpoints,acceptance.accepted.endpoints)&&eq(p.full_type.argument_order,acceptance.target.argument_order)&&eq(Object.values(p.full_type.explicit_argument_counts),[3,5]));
 for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ok("accepted full map "+field,eq(p.full_type[field],acceptance[field])&&Object.keys(p.full_type[field]).length===2);
 ok("standalone acceptance without canonical promotion",p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&p.accepted_record.trace===null&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.canonical_verifier_invoked===false&&p.accepted_record.ledger_written===false);
 ok("exact accepted object pair",eq(p.object,{bytes:312672,sha256:"771fa29c16dbff06974a5db14838dd2ff5a6df5ada0561be7057db7cb8006aea"})&&eq(p.object,acceptance.accepted.object));
 const expectedOld=Object.fromEntries(union.providers.map(r=>[r.module,{bytes:r.object.bytes,sha256:r.object.sha256}]));
 ok("complete exact historical117 object map",union.provider_count===117&&union.providers.length===117&&new Set(union.providers.map(r=>r.module)).size===117&&eq(c.expected_old_objects,expectedOld)&&c.original_old_module_count===117&&!Object.hasOwn(expectedOld,module));
 const available=Object.fromEntries(union.providers.map(r=>[r.module,{source:{bytes:r.source.bytes,sha256:r.source.sha256},object:{bytes:r.object.bytes,sha256:r.object.sha256}}]));
 ok("selected Foundation direct dependency exact",eq(p.imports,["P196.Foundations.LychrelDigitSums"])&&eq(p.direct_dependency_pins,Object.fromEntries(p.imports.map(m=>[m,available[m]])))&&C["cases/run-52189351223/sources/Actual196WidthElevenProfile.lean.txt"].startsWith("import P196.Foundations.LychrelDigitSums\n"));
 ok("official original runtime pins",c.runtime.lean_sha256===closure.toolchain.lean.sha256&&c.runtime.checker_sha256===closure.toolchain.checker.sha256);
 ok("closed original terminal/parser and unrequested archive owner",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1"&&c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1);
 const o=c.original,art=acceptance.retention_artifact;
 ok("exact distinct ZIP authority",o.artifact_id===18006254316&&o.zip_bytes===8331043&&o.zip_sha256==="c31fbe96d48bdd4a79a5c52ec55dc7c212cf8c126ff021cffd6695dc3e5512d7"&&art.id===o.artifact_id&&art.size_in_bytes===o.zip_bytes&&art.digest==="sha256:"+o.zip_sha256);
 ok("exact raw tar authority kept separate",o.tar_bytes===8344740&&o.tar_sha256==="d4b64a658a0777f9807e665a5bca0a27a19eacaf462bd7ad6361ba809d76df34"&&o.tar_member==="r95-affine-nine-consumers-evidence.tar.gz"&&o.tar_sha256!==o.zip_sha256);
 ok("frozen archive, selected and object bounds",c.limits.max_zip_bytes===o.zip_bytes&&c.limits.max_tar_gzip_bytes===o.tar_bytes&&c.limits.max_zip_uncompressed_bytes===o.tar_bytes&&c.limits.max_object_bytes===p.object.bytes&&c.limits.max_selected_total_bytes===7*1048576+p.source.bytes+p.audit.bytes+p.object.bytes&&c.limits.max_total_uncompressed_bytes===128*1024*1024);
 const names=[...Object.values(c.shared_member_paths),...Object.values(p.member_paths)];
 ok("ten exact unique selected member paths",names.length===10&&new Set(names).size===10&&p.member_paths.compile_receipt==="stages/01-compile.json"&&p.member_paths.replay_receipt==="stages/01-replay.json"&&p.member_paths.audit_receipt==="stages/01-audit.json");
 const producerStage=C["NativeGate.stage.py.txt"];
 ok("actual producer contains literal stage",E.producer.includes(producerStage)&&pin(producerStage,functions.native_stage.pin)&&functions.native_stage.executed===false);
 ok("producer stores receipt before marker name",producerStage.indexOf('record("stages/"+name+".json",receipt)')<producerStage.indexOf('json.dumps({"name":name,**receipt})')&&E.producer.includes("json.dumps(value,indent=2,sort_keys=True)"));
 const hashes=Object.fromEntries(scope.targets.map(r=>[r.module,r.source_sha256])),before=Object.fromEntries(scope.targets.map(r=>[r.module,null])),after={...before,[module]:p.object};
 const receipts=[];
 for(const [j,kind] of ["compile","replay","audit"].entries()){
  const stored=p.saved_stage_records.find(r=>r.kind===kind),marker=result.stages.find(r=>r.name==="01-"+kind),copy={...marker};delete copy.name;
  const raw=JSON.stringify(sort(stored),null,2)+"\n",rp=H(raw);
  receipts.push({kind,...rp});
  ok(kind+" only marker name omitted",!!marker&&Object.hasOwn(marker,"name")&&!Object.hasOwn(stored,"name")&&eq(stored,copy));
  ok(kind+" reconstructed original receipt SHA",rp.sha256===p.accepted_record.stage_receipts[j].sha256&&p.accepted_record.stage_receipts[j].name==="01-"+kind&&JSON.stringify(sort(marker),null,2)+"\n"!==raw);
  ok(kind+" same full source/object maps",eq(stored.source_hashes_before,hashes)&&eq(stored.source_hashes_after,hashes)&&eq(stored.object_hashes_before,kind==="compile"?before:after)&&eq(stored.object_hashes_after,after));
  ok(kind+" accepted flags and resource bounds",stored.status==="PASS"&&stored.returncode===0&&stored.failure===null&&stored.warning_seen===false&&stored.timed_out===false&&stored.interrupted===false&&stored.address_space_limit_bytes===c.runtime.address_space_limit_bytes&&stored.cpu_affinity.length===1&&stored.environment.LEAN_NUM_THREADS==="1"&&stored.environment.KERNEL_REPLAY_JOBS==="1");
  ok(kind+" selected direct object/context binding",eq(stored.direct_dependency_bindings,Object.fromEntries(p.imports.map(m=>[m,available[m].object])))&&stored.dependency_context_sha256===c.dependency_context_sha256);
 }
 ok("three complete expected stage reconstructions",p.saved_stage_records.length===3&&eq(receipts,P(C["STAGE_RECORD_BINDINGS.json"]).records.map(({kind,bytes,sha256,git_blob})=>({kind,bytes,sha256,git_blob}))));
 const guards=[
 ["persist latch before transfer",'group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})','with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"'],
 ["full ZIP pin before unpack",'require(len(raw) == original["zip_bytes"] and sha(raw) == original["zip_sha256"]','with zipfile.ZipFile'],
 ["raw tar pin before decompression",'require(len(tar_raw) == original["tar_bytes"] and sha(tar_raw) == original["tar_sha256"]','with gzip.open'],
 ["selected member validation before publication",'members, verified, work = receive(case, validator)','parent = publish_group']
 ];
 for(const [name,a,b] of guards)ok(name,receiver.indexOf(a)>=0&&receiver.indexOf(a)<receiver.indexOf(b));
 ok("single original archive call and no terminal endpoint",receiver.split('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"').length-1===1&&!receiver.includes('"/logs"')&&!receiver.includes('"/rerun"'));
 ok("archive path/type/bounds/duplicate checks retained",["Duplicate ZIP name","Special/encrypted ZIP member","Duplicate tar member","Only regular nonsparse tar members","Tar member bounds","Every exact selected original member required"].every(s=>receiver.includes(s)));
 ok("credential-free signed redirect and no retry",receiver.includes('anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})')&&receiver.includes("Anonymous original transfer failed; no retry")&&receiver.includes("GitHub API completion unknown; no retry"));
 ok("partial original bytes and closed latch persisted",receiver.includes('"UNKNOWN_NO_RETRY"')&&receiver.includes('"retained_zip"')&&receiver.includes('"retained_tar_gzip"')&&receiver.includes('"FAILED_NO_AUTOMATIC_RETRY"')&&receiver.includes('"CLOSED_VERIFIED_PUBLICATION_INCOMPLETE"'));
 ok("Git only create objects, exact leaf/ancestry readback",receiver.includes('suffix in ("git/blobs", "git/trees", "git/commits")')&&receiver.includes('"Receiving publication would overwrite"')&&receiver.includes('"Actual publication ancestry"')&&receiver.includes('"Actual receiving leaf metadata"')&&!receiver.includes('"PATCH"'));
 ok("only metadata Git subprocesses",eq([...receiver.matchAll(/subprocess\.check_output\(\[(.*?)\]/gs)].map(m=>m[1]),['"git", "show", commit + ":" + str(relative(path))','"git", "rev-parse", "HEAD"']));
 ok("validator enforces full old context and same original stages",["Exact historical context membership","Historical object substitution","Complete saved stage metadata equality","Original same-object stages","Official original command","Original axiom contract","No invented canonical key"].every(s=>validator.includes(s)));
 const protocol=P(C["DESCRIPTOR_PROTOCOL.json"]);
 ok("descriptor actual origins remain pending",protocol.groups.length===1&&protocol.groups[0].actual_descriptor_origin===null&&protocol.groups[0].actual_carrier_commit===null&&protocol.total_original_members===10&&protocol.total_descriptor_plus_member_addresses===11&&protocol.expected_output_additions===18);
 ok("no native/replay/ref operations performed by reviewer",Object.values(I.boundary).every(v=>v===0));
 return {schema:"p196-r134-width-eleven-receiver-independent-checks-v1",checks_passed:checks.filter(r=>r.pass).length,checks_failed:checks.filter(r=>!r.pass).length,checks,receipt_reconstructions:receipts,source_commit:I.source_commit,native_execution:false,original_acquisition:false};
}
