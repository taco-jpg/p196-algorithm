function reviewReceiver(I,H) {
 const checks=[];
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const ck=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",evidence});
 const F=I.source_files,code=F["receive_1912.py"].body,plan=JSON.parse(F["RECEIVE_PLAN.json"].body),workflow=F["workflow_candidate.yml"].body,contract=JSON.parse(F["REVIEW_CONTRACT.json"].body);
 const saved=JSON.parse(I.saved_native_result.body),artifacts=JSON.parse(I.saved_artifact_metadata.body),binding=JSON.parse(I.saved_acceptance_binding.body),correction=JSON.parse(F["SOURCE_CORRECTION.json"].body);
 function section(name){const a=code.indexOf("def "+name+"("),b=code.indexOf("\ndef ",a+1);return code.slice(a,b<0?code.length:b);}
 const gate=section("review_gate"),recv=section("receive"),api=section("api"),main=section("main"),pub=section("publish"),pubfiles=section("publish_files");
 ck("actual-source-commit",I.source_metadata.sha===I.source_commit,I.source_commit);
 ck("actual-source-tree",I.source_metadata.tree.sha==="6be6e39f91366c5e94ec8b28e5dcc22c3bf211e8");
 ck("actual-sole-parent",same(I.source_metadata.parents.map(x=>x.sha),["ba3e9bdcd90fad3f2f1c3b4bb5d2e589efa2b431"]));
 ck("seven-research-only-additions",I.source_delta.length===7&&I.source_delta.every(x=>x.status==="added"&&x.path.startsWith(I.source_prefix+"/")));
 ck("no-workflow-activation-path",I.source_delta.every(x=>!x.path.startsWith(".github/")));
 for(const [name,f] of Object.entries(F)){
  ck("complete-file-pin:"+name,same(H(f.body),f.pin),f.pin);
  ck("actual-tree-path:"+name,f.path===I.source_prefix+"/"+name&&f.tree_entry.sha===f.pin.git_blob&&f.tree_entry.size===f.pin.bytes);
 }
 const fp=JSON.parse(F["FILE_PINS.json"].body);
 ck("six-nonrecursive-file-pins",fp.files.length===6);
 for(const p of fp.files)ck("author-file-pin:"+p.path,same(H(F[p.path].body),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 for(const [role,name] of [["receiver","receive_1912.py"],["prepared_plan","RECEIVE_PLAN.json"],["workflow","workflow_candidate.yml"]])ck("contract-pin:"+role,same(contract[role],H(F[name].body)));
 for(const k of ["saved_native_result","saved_artifact_metadata","saved_acceptance_binding","authentic_controller"])ck("complete-authority-pin:"+k,same(H(I[k].body),I[k].pin));
 ck("saved-source-bytes",same(H(I.source_and_audit.source),plan.source));
 ck("saved-audit-bytes",same(H(I.source_and_audit.audit),plan.audit));
 const original=artifacts.find(x=>x.id===plan.original.artifact_id);
 const dataChecks=[
 ["prepared-not-armed",plan.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"],
 ["execution-bindings-null",["activation_base","reviewed_source_commit","root_review","independent_review"].every(k=>plan[k]===null)],
 ["exact-repository",plan.repository==="taco-jpg/p196-algorithm"],
 ["exact-selected-module",plan.module==="P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile"],
 ["accepted-binding",same(plan.accepted_record,binding.accepted_record)],
 ["accepted-result-record",saved.accepted.some(x=>same(x,plan.accepted_record))],
 ["accepted-verified-module",saved.verified_accepted_modules.includes(plan.module)],
 ["saved1277",saved.transcript_valid===true&&saved.checks_passed===1277&&saved.checks_failed===0],
 ["saved-result-pin",same(H(I.saved_native_result.body),{bytes:plan.native_result.bytes,sha256:plan.native_result.sha256,git_blob:plan.native_result.git_blob})],
 ["saved-result-origin",I.saved_native_result.commit===plan.native_evidence_commit&&I.saved_native_result.path===plan.native_result.path],
 ["saved-run-identity",same(saved.identity,{head:plan.original.head,run_id:plan.original.run_id,job_id:plan.original.job_id,run_attempt:plan.original.run_attempt})],
 ["saved-terminal-pin",saved.terminal_log_bytes===plan.terminal.bytes&&saved.terminal_log_sha256===plan.terminal.sha256],
 ["accepted-source-packet",plan.source_packet_commit===plan.accepted_record.original_source_packet_commit],
 ["accepted-source-identity",plan.source.bytes===plan.accepted_record.source_bytes&&plan.source.sha256===plan.accepted_record.source_sha256],
 ["accepted-object-identity",same(plan.object,plan.accepted_record.object)],
 ["object-fixed-size",plan.object.bytes===1389736],
 ["object-fixed-digest",plan.object.sha256==="e2e32172f1ab0ec5c83fd499e4229482bcf75b341f70105c4437869e35906c70"],
 ["one-artifact",!!original&&plan.original.artifact_id===17962368714],
 ["artifact-size-digest",!!original&&original.size_in_bytes===plan.original.zip_bytes&&original.digest==="sha256:"+plan.original.zip_sha256],
 ["artifact-name",!!original&&original.name===plan.original.artifact_name],
 ["artifact-run-head",!!original&&original.workflow_run.id===plan.original.run_id&&original.workflow_run.head_sha===plan.original.head],
 ["artifact-not-expired-at-observation",!!original&&original.expired===false],
 ["other-two-artifacts-absent",!code.includes("17962931890")&&!code.includes("17962996114")],
 ["one-request-plan",plan.original_download_limit===1&&plan.automatic_retry===false],
 ["zero-native-plan",plan.native_processes===0&&plan.accepted_proof_replays===0&&plan.canonical_key===null],
 ["git-only-mutations",same(plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&plan.forbidden_ref_mutation===true],
 ["exact-ZIP-cap",plan.limits.max_zip_bytes===plan.original.zip_bytes&&plan.original.zip_bytes===12322176],
 ["member-count-cap",plan.limits.max_archive_members===4096],
 ["uncompressed-cap",plan.limits.max_total_uncompressed_bytes===134217728],
 ["selected-member-cap",plan.limits.max_selected_member_bytes===4194304&&plan.object.bytes<4194304],
 ["selected-total-cap",plan.limits.max_selected_total_bytes===16777216],
 ["JSON-cap",plan.limits.max_json_bytes===1048576],
 ["stage-names",same(plan.accepted_record.stage_receipts.map(x=>x.name),["01-compile","01-replay","01-audit"])],
 ["stage-PASS-pins",plan.accepted_record.stage_receipts.length===3&&plan.accepted_record.stage_receipts.every(x=>x.status==="PASS"&&/^[0-9a-f]{64}$/.test(x.sha256))]
 ];
 for(const [id,ok] of dataChecks)ck(id,ok);
 const obligations=[
 ["request-latch-before-GET",recv.indexOf('"original_download_requests": 1')<recv.indexOf('with api("actions/artifacts/')],
 ["saved-latch-before-GET",recv.indexOf("record_state()")<recv.indexOf('with api("actions/artifacts/')],
 ["metadata-before-GET",recv.indexOf("verify_original_metadata(config)")<recv.indexOf('with api("actions/artifacts/')],
 ["preserved-original-before-ZIP",recv.indexOf('archive_path.open("xb")')<recv.indexOf("zipfile.ZipFile")],
 ["partial-write-before-cap-failure",recv.indexOf("saved.write(block)")<recv.indexOf('require(size <= limits["max_zip_bytes"]')],
 ["partial-flush",recv.includes("saved.flush()")],
 ["actual-ZIP-pin-before-equality",recv.indexOf('"actual_zip": {"bytes": len(raw), "sha256": sha(raw)}')<recv.indexOf('require(len(raw) == original["zip_bytes"]')],
 ["ZIP-pin-before-interpretation",recv.indexOf('require(len(raw) == original["zip_bytes"]')<recv.indexOf("zipfile.ZipFile")],
 ["JSON-cap-before-parsing",recv.indexOf('require(len(data) <= limits["max_json_bytes"]')<recv.indexOf("accepted = parse(")],
 ["no-archive-deletion",!/\bunlink\(|\brmtree\(|remove\(/.test(code)],
 ["one-archive-request-callsite",(code.match(/api\("actions\/artifacts\/" \+ str\(original\["artifact_id"\]\) \+ "\/zip"/g)||[]).length===1],
 ["only-Git-local-processes",(code.match(/subprocess\.check_output\(\["git",/g)||[]).length===4&&!/subprocess\.(run|Popen|call)|os\.system/.test(code)],
 ["no-original-log-endpoint",!/(?:actions\/jobs\/.*logs|actions\/runs\/.*logs)/.test(code)],
 ["no-HTTP-retry-helper",!/\bretry\s*\(|Retry\(|HTTPAdapter|backoff/.test(code)],
 ["GitHub-authenticated-host",api.includes('"https://api.github.com/repos/" + REPO + "/" + suffix')],
 ["anonymous-redirect",api.includes('anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})')],
 ["NoRedirect-handler",code.includes("class NoRedirect")&&code.includes("build_opener(NoRedirect())")],
 ["redirect-host-and-credential-guard",api.includes('parsed.scheme == "https" and allowed_host and not parsed.username and not parsed.password')],
 ["Git-mutation-guard",api.includes('method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits")')],
 ["duplicate-JSON-guard",code.includes("object_pairs_hook=no_duplicates")&&code.includes("require(key not in result")],
 ["canonical-member-path",section("rel").includes('str(path) == name.rstrip("/")')&&section("rel").includes('".." not in path.parts')],
 ["ZIP-duplicates",recv.includes("len(set(names)) == len(names)")],
 ["ZIP-special-encrypted",recv.includes('mode in (0, stat.S_IFREG, stat.S_IFDIR) and not item.flag_bits & 1')],
 ["ZIP-no-filesystem-extract",!code.includes(".extract(")&&!code.includes(".extractall(")],
 ["total-size-before-selected-read",recv.indexOf('require(total <= limits["max_total_uncompressed_bytes"]')<recv.indexOf("for role, name in wanted.items()")],
 ["selected-total-bound",recv.includes('selected_total <= limits["max_selected_total_bytes"]')],
 ["full-selected-length",recv.includes('require(len(data) == info.file_size')],
 ["source-audit-exact-pins",recv.includes('members[role]["pin"] == config[role]')],
 ["object-exact-pin",recv.includes('{k: members["object"]["pin"][k] for k in ("bytes", "sha256")} == config["object"]')],
 ["accepted-record-exact",recv.includes('accepted == config["accepted_record"]')],
 ["selected-original-inventory",recv.includes('binding["files"][member["member"]] == {k: member["pin"][k] for k in ("bytes", "sha256")}')],
 ["original-identity",recv.includes('identity["source_commit"] == original["head"]')&&recv.includes('identity["github_run_attempt"] == str(original["run_attempt"])')],
 ["context-exact-digest",recv.includes('sha(members["dependency_context"]["data"]) == accepted["dependency_context_sha256"]')],
 ["stage-name-fix",recv.includes('members[role]["member"] == "stages/" + record["name"] + ".json"')&&!code.includes('stage["name"]')],
 ["raw-stage-before-fields",recv.indexOf('require(sha(data) == record["sha256"]')<recv.indexOf("stage = parse(data)")],
 ["same-object-replay",recv.includes('if kind != "compile":')&&recv.includes('stage["object_hashes_before"][module] == config["object"]')],
 ["source-before-after",recv.includes('stage["source_hashes_before"][module] == config["source"]["sha256"]')&&recv.includes('stage["source_hashes_after"][module] == config["source"]["sha256"]')],
 ["no-canonical-upgrade",recv.includes('accepted["canonical_replay_key"] is None')&&pub.includes('"canonical_key": None')],
 ["axiom-allowlist",recv.includes('sorted(v) == ["Classical.choice", "Quot.sound", "propext"]')],
 ["review-before-receive",main.indexOf("review_gate(config, head)")<main.indexOf("members = receive(config)")],
 ["verify-before-publication",main.indexOf("members = receive(config)")<main.indexOf("publish(config, members)")],
 ["fresh-OUT-latch",main.includes('require(not OUT.exists(), "Existing receiving directory; no retry")')],
 ["post-request-no-retry",main.includes('"UNKNOWN_NO_RETRY" if STATE["original_download_requests"] else "FAILED_BEFORE_ORIGINAL_REQUEST"')],
 ["frozen-plan-gate",gate.includes('config["status"] == "FROZEN_ONE_ORIGINAL_RECEIVE"')],
 ["attempt-one",gate.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')],
 ["activation-parent",gate.includes('len(commit["parents"]) == 1 and commit["parents"][0]["sha"] == config["activation_base"]')],
 ["two-distinct-reviewers",gate.includes('for role in ("root_review", "independent_review"):')&&gate.includes('len(reviewers) == 2')],
 ["reviewed-code-pin",gate.includes('report["receiver_sha256"] == sha((HERE / "receive_1912.py").read_bytes())')],
 ["reviewed-plan-pin",gate.includes('report["prepared_plan_sha256"] == config["prepared_plan_sha256"]')],
 ["reviewed-workflow-pin",gate.includes('report["workflow_sha256"] == sha((ROOT / rel(config["workflow_path"])).read_bytes())')],
 ["nonbinding-plan-inverse",gate.includes('require(frozen == original, "Nonbinding prepared-plan edit")')],
 ["saved-parser-no-rerun",gate.includes('saved["transcript_valid"] is True')&&!code.includes("parse_transcript(")],
 ["published-blob-identity",section("publish_blob").includes('result["sha"] == expected')],
 ["published-tree-parent",pubfiles.includes('actual["tree"]["sha"] == tree["sha"]')&&pubfiles.includes('[p["sha"] for p in actual["parents"]] == [parent]')],
 ["descriptor-after-core",pub.indexOf("core, rows = publish_files(")<pub.indexOf("descriptor = {")],
 ["actual-member-origin",pub.includes('"commit": core["sha"], "path": prefix + "/members/" + role')],
 ["descriptor-one-request-zero-proof",pub.includes('"received_original_requests": 1, "accepted_proof_processes": 0, "native_processes": 0')],
 ["descriptor-schema",plan.output_descriptor_schema==="p196-verified-original-module-receiving-v1"&&pub.includes('"schema": "p196-verified-original-module-receiving-v1"')],
 ["workflow-pin",H(workflow).sha256===plan.workflow_sha256],
 ["syntax-before-receive",workflow.indexOf("python3 -m py_compile")<workflow.indexOf("receive_1912.py receive")],
 ["always-upload",workflow.includes("if: always()")&&workflow.includes("$"+"{{ runner.temp }}/r95-receive-1912")],
 ["workflow-no-retry-loop",!/\b(retry|while|for)\b/.test(workflow)&&workflow.includes("cancel-in-progress: false")],
 ["workflow-no-ref-push",workflow.includes("contents: write")&&workflow.includes("actions: read")&&!workflow.includes("git push")],
 ["workflow-resource-bounds",workflow.includes("ulimit -v 1048576")&&workflow.includes("ulimit -t 180")&&workflow.includes("timeout --signal=TERM --kill-after=10s 600")]
 ];
 for(const [id,ok] of obligations)ck(id,ok);
 ck("exact-ten-selected-roles",same(contract.selected_roles,["source","object","audit","accepted_record","dependency_context","run_identity","artifact_bindings","compile_receipt","replay_receipt","audit_receipt"]));
 for(const role of contract.selected_roles)ck("selected-role:"+role,recv.includes('"'+role+'":'));
 const writer=I.authentic_controller.body,a=writer.indexOf('receipt={"status":"PASS" if passed else "FAILED"'),b=writer.indexOf('record("stages/"+name+".json",receipt)',a);
 const fields=new Set([...writer.slice(a,b).matchAll(/"([A-Za-z0-9_]+)":/g)].map(x=>x[1]));
 ck("authentic-stage-file-omits-name",a>=0&&b>a&&!fields.has("name"));
 const used=[...new Set([...code.matchAll(/stage\["([A-Za-z0-9_]+)"\]/g)].map(x=>x[1]))];
 for(const name of used)ck("stage-schema:"+name,fields.has(name));
 ck("stage-cleanliness-all-fields",["timed_out","interrupted","failure","warning_seen","returncode","status","module","kind"].every(x=>used.includes(x)));
 ck("two-preexecution-corrections",correction.original_requests===0&&correction.corrections.length===2);
 ck("R134-finding-attributed",correction.corrections[1].reviewer==="R134");
 ck("single-complete-function-inverse",I.correction_delta.frames.length===1&&I.correction_delta.frames[0].name==="receive");
 let inverse=code;for(const f of I.correction_delta.frames)inverse=inverse.replace(f.after,f.before);
 ck("inverse-recomputed",inverse===I.historical_source.body);
 ck("other21-blocks-unchanged",I.correction_delta.functions.length===22&&I.correction_delta.functions.filter(x=>!x.unchanged).map(x=>x.name).join(",")==="receive");
 ck("old-stage-error-retained",I.historical_source.body.includes('stage["name"]'));
 ck("old-memory-transfer-retained",I.historical_source.body.includes('raw = bounded_read(stream, limits["max_zip_bytes"])'));
 ck("review-execution-zero",Object.values(I.operations).every(x=>x===0));
 ck("publication-assist-only",I.publication_assist.response.structuredContent.sha===I.source_commit);
 return {schema:"p196-independent-receiver-static-checks-v1",status:checks.some(x=>x.status==="FAIL")?"FAIL":"PASS",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,scope:"Complete source/metadata and original-evidence joins; no Python, ZIP, original, Lean, ref or proof execution."};
}