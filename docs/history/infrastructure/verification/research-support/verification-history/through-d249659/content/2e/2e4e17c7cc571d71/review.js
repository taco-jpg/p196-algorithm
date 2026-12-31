"use strict";
return function review(I) {
 const H=new Function(I.hash_helper)(),C=[],F=I.files,N=s=>s.replace(/\s+/g,"");
 const eq=(id,a,b)=>C.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
 const yes=(id,v)=>C.push({id,pass:!!v});
 const has=(id,s,t)=>yes(id,N(s).includes(N(t)));
 const A=JSON.parse(F["activation.review-only.json"]),old=JSON.parse(F["activation.original.json"]),P=JSON.parse(F["ARTIFACT_RELAY_POLICY.json"]),R=JSON.parse(F["RESULT.original.json"]),packet=JSON.parse(F.packet);
 const source=F["artifact_relay.py"],wf=F["workflow.yml"],guard=F["guard.original.py"],common=F["native_common.original.py"];
 const B="b17954655d27d61c8d9c8d4d22b6bb3502d89309",W=".github/workflows/p196-terminal-three.yml",K="research/checkpoints/direct196-5c8c/terminal-three-ci";
 for(const[k,p]of Object.entries(I.pins))eq("whole_input."+k,H.pin(F[k]),p);
 for(const[k,t]of Object.entries(I.trees))eq("whole_tree_response."+k,H.pin(t.body),t.pin);
 const commit=JSON.parse(F.independent_commit),base=JSON.parse(F.independent_base),compare=JSON.parse(F.independent_compare),ref=JSON.parse(F.independent_ref);
 eq("actual_commit",commit.sha,"57e3260c67d68e293815d6ca13c2ecaed9aee349");
 eq("actual_tree",commit.tree.sha,"8c2216685cb727c9bd9b46db4e68b8b1105df2c3");
 eq("actual_sole_parent",commit.parents.map(x=>x.sha),[B]);eq("actual_base",base.sha,B);
 eq("observed_ref",ref.object.sha,B);eq("observed_ref_name",ref.ref,"refs/heads/research/direct196-terminal-three-5c8c");
 eq("remote_commit_independent_readback",F.independent_commit,F["commit.actual.json"]);
 eq("remote_base_independent_readback",F.independent_base,F["base.actual.json"]);
 eq("remote_compare_independent_readback",F.independent_compare,F["compare.actual.json"]);
 eq("candidate_compare_count",compare.total_commits,1);eq("candidate_compare_status",compare.status,"ahead");
 const changed=[W,K+"/ARTIFACT_RELAY_POLICY.json",K+"/artifact_relay.py"].sort();
 eq("exact_three_changed_paths",compare.files.map(x=>x.filename).sort(),changed);
 eq("exact_delta_paths",A.delta.map(x=>x.path).sort(),changed);
 eq("activation_base",A.base_commit,B);eq("activation_before",A.event_before,B);eq("activation_parents",A.parents,[B]);
 eq("pending_mode",A.mode,"maintenance_only");eq("pending_review",A.independent_control_review.status,"PENDING");eq("pending_map",A.independent_control_review.map,null);
 has("commit_pointer",commit.message,"Terminal-CI-Manifest: "+I.pins["activation.review-only.json"].git_blob);
 eq("packet_map_binding",packet.candidate.activation,I.pins["activation.review-only.json"]);
 eq("selected_workflow_pin",A.reviewed_files[W],{mode:"100644",...I.pins["workflow.yml"]});
 for(const[name,key]of [["artifact_relay.py","artifact_relay.py"],["ARTIFACT_RELAY_POLICY.json","ARTIFACT_RELAY_POLICY.json"],["guard.py","guard.original.py"],["native_common.py","native_common.original.py"]])eq("selected_execution_pin."+name,A.reviewed_files[K+"/"+name],{mode:"100644",...I.pins[key]});
 eq("source_relay_identity",I.pins["artifact_relay.py"].git_blob,"739719e2fdee96c3f3b53ef022970c6edd939a0f");
 eq("source_guard_unchanged",I.pins["guard.original.py"].git_blob,"2b44087b2b74cee86505cca80771d16870f10a18");
 eq("source_common_unchanged",I.pins["native_common.original.py"].git_blob,"f11b611f6815f44ae6f966712e0df0a22e49fc83");
 for(const[path,p]of Object.entries(old.reviewed_files))if(path!==W)eq("unchanged_execution."+path,A.reviewed_files[path],p);
 eq("execution_inventory",Object.keys(A.reviewed_files).length,64);
 eq("maintenance_inventory_literal",A.reviewed_maintenance_files,old.reviewed_maintenance_files);
 eq("policy_inventory_literal",A.unchanged_policy_files,old.unchanged_policy_files);
 eq("maintenance_count",Object.keys(A.reviewed_maintenance_files).length,5);
 eq("policy_count",Object.keys(A.unchanged_policy_files).length,10);
 eq("generated_outputs_not_applied",A.reviewed_generated_outputs,{});
 eq("unknown_prior_runs",A.unknown_prior_runs_untouched,["6697","30107","8810"]);
 eq("preserved_old_attempts",A.preserved_prior_attempts.slice(0,3),old.preserved_prior_attempts);
 eq("fourth_failure_preserved",A.preserved_prior_attempts[3].run_id,52763589711);
 const roots=Object.fromEntries(Object.entries(I.trees).map(([k,t])=>[k,JSON.parse(t.body)]));
 eq("tree.root",roots.root.sha,commit.tree.sha);
 for(const[parent,name,child]of [["root",".github",".github"],["root","research","research"],[".github","workflows",".github/workflows"],["research","checkpoints","research/checkpoints"],["research/checkpoints","direct196-5c8c","research/checkpoints/direct196-5c8c"],["research/checkpoints/direct196-5c8c","terminal-three-ci",K]]){
  const row=roots[parent].tree.find(x=>x.path===name);eq("tree.link."+child,{sha:row.sha,type:row.type,mode:row.mode},{sha:roots[child].sha,type:"tree",mode:"040000"});
 }
 for(const[path,parent,name,file]of [[W,".github/workflows","p196-terminal-three.yml","workflow.yml"],[K+"/artifact_relay.py",K,"artifact_relay.py","artifact_relay.py"],[K+"/ARTIFACT_RELAY_POLICY.json",K,"ARTIFACT_RELAY_POLICY.json","ARTIFACT_RELAY_POLICY.json"]]){
  const row=roots[parent].tree.find(x=>x.path===name);eq("tree.leaf."+path,{sha:row.sha,bytes:row.size,mode:row.mode,type:row.type},{sha:I.pins[file].git_blob,bytes:I.pins[file].bytes,mode:"100644",type:"blob"});
 }
 const originalRun=JSON.parse(F.original_run),originalArtifacts=JSON.parse(F.original_artifacts),artifact=originalArtifacts.artifacts.find(x=>x.id===18247170934),o=P.original;
 eq("original_artifact_metadata",{id:artifact.id,name:artifact.name,bytes:artifact.size_in_bytes,digest:artifact.digest,run:artifact.workflow_run.id,head:artifact.workflow_run.head_sha,expired:artifact.expired},{id:o.artifact_id,name:o.artifact_name,bytes:o.artifact_bytes,digest:"sha256:"+o.artifact_sha256,run:o.run_id,head:o.head_sha,expired:false});
 eq("original_run_metadata",{id:originalRun.id,attempt:originalRun.run_attempt,workflow:originalRun.workflow_id,head:originalRun.head_sha,status:originalRun.status,conclusion:originalRun.conclusion},{id:52763589711,attempt:1,workflow:474274915,head:B,status:"completed",conclusion:"failure"});
 eq("original_result_pin",H.pin(F["RESULT.original.json"]),o.result_pin);
 eq("original_job_pin",H.pin(F.original_joblog),o.original_job_log);
 has("original_uploaded50",F.original_joblog,"there will be 50 files uploaded");
 has("original_uploaded_bytes",F.original_joblog,"Final size is 91947377 bytes. Artifact ID is 18247170934");
 has("original_uploaded_digest",F.original_joblog,"SHA256 digest of uploaded artifact zip is "+o.artifact_sha256);
 eq("original_result_boundary",{status:R.status,native:R.native_actions,credit:R.proof_acceptance_credit,failed:R.failure,run:R.run_id,commit:R.commit},{status:"FAILED_MAINTENANCE",native:0,credit:0,failed:"Required maintenance command failed: references-write",run:"52763589711",commit:B});
 for(const label of ["evidence-refs","tooling-tests","catalog-write-initial"])eq("original_pass."+label,R.commands.find(x=>x.label===label).returncode,0);
 eq("original_reference_failure",R.commands.find(x=>x.label==="references-write").returncode,1);
 const selected=P.selected_members;
 eq("selected_count",selected.length,44);eq("selected_unique",new Set(selected.map(x=>x.path)).size,44);
 eq("selected_commands",selected.filter(x=>x.role==="original_command_log").length,31);
 const expected={"RESULT.json":o.result_pin};
 for(const c of R.commands)expected[c.log.path]=c.log;
 for(const x of R.generated_changes)expected["generated/"+x.path]=x;
 eq("selected_exact_keys",selected.map(x=>x.path).sort(),Object.keys(expected).sort());
 for(const x of selected){
  const e=expected[x.path];eq("selected_pin."+x.path,{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob},{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob});
  yes("safe_frozen_path."+x.path,x.path.length>0&&!x.path.startsWith("/")&&!x.path.includes("\\")&&!x.path.includes("\0")&&x.path.split("/").every(c=>c!==""&&c!=="."&&c!==".."));
  if(x.role==="actual_generated_file"){eq("target_path."+x.path,x.path,"generated/"+x.target_path);eq("target_mode."+x.path,x.mode,"100644");eq("original_disposition."+x.path,e.deleted,false);}
 }
 const generated=selected.filter(x=>x.role==="actual_generated_file");
 eq("generated_count",generated.length,12);eq("generated_bytes",generated.reduce((n,x)=>n+x.bytes,0),91801209);
 yes("raw64MiB_export_was_insufficient",P.generated_bytes>64*1024**2);
 yes("selected_budget_sufficient",selected.reduce((n,x)=>n+x.bytes,0)<=P.limits.selected_bytes);
 yes("each_frozen_member_within_cap",selected.every(x=>x.bytes<=P.limits.zip_member_bytes));
 eq("policy_exact_caps",P.limits,{download_bytes:104857600,zip_member_count:128,zip_member_bytes:67108864,zip_total_bytes:134217728,selected_bytes:104857600,raw_chunk_bytes:2097152,shard_json_bytes:4194304,shard_count:64,all_shard_bytes:201326592,per_job_log_bytes:8388608,wall_seconds:900,cpu_seconds:600,memory_bytes:8589934592,cpu_count:1});

 function fn(name){const start=source.indexOf("\ndef "+name+"(");if(start<0)throw Error("missing function "+name);const tail=source.slice(start+1),next=/\ndef [a-z_]+\(/.exec(tail);return next?tail.slice(0,next.index):tail;}
 const inputs=fn("inputs"),prepare=fn("prepare"),emit=fn("emit"),download=fn("download_original"),inventory=fn("zip_inventory"),main=fn("main"),limits=fn("set_limits");
 const clauses={
 inputs:{
 review:'review.get("status") == "PASS" and re.fullmatch(r"[0-9a-f]{40}", review.get("map", ""))',
 no_native:'activation["mode"] == "maintenance_only"',
 policy:'equal_pin(policy_raw, activation["reviewed_files"][POLICY_PATH])',
 base:'activation["base_commit"] == policy["activation_base"] and activation["event_before"] == policy["activation_base"]'},
 download:{
 exclusive:'with path.open("xb") as output:',
 stream:'block = stream.read(1024 * 1024)',
 encoding:'stream.headers.get("Content-Encoding", "identity") == "identity"',
 bound:'total <= limits["download_bytes"] and total <= SOURCE_ZIP_BYTES',
 whole:'total == SOURCE_ZIP_BYTES and digest.hexdigest() == SOURCE_ZIP_SHA',
 readonly:'path.chmod(0o400)'},
 inventory:{
 count:'len(infos) <= limits["zip_member_count"]',safe:'safe_member(checked)',
 duplicate:'name not in seen and name.casefold() not in folded',
 links_encryption:'not stat.S_ISLNK(mode) and not info.flag_bits & 1',
 regular:'info.is_dir() or stat.S_IFMT(mode) in (0, stat.S_IFREG)',
 compression:'info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)',
 member:'info.file_size <= limits["zip_member_bytes"]',total:'total <= limits["zip_total_bytes"]',
 observed50:'sum(not row["directory"] for row in rows) == policy["original"]["observed_uploaded_files"]'},
 prepare:{
 run:'run["id"] == SOURCE_RUN and run["head_sha"] == original["head_sha"] and run["run_attempt"] == 1 and run["workflow_id"] == original["workflow_id"]',
 failed_run:'run["status"] == "completed" and run["conclusion"] == "failure"',
 artifact:'artifact["size_in_bytes"] == SOURCE_ZIP_BYTES and artifact["digest"] == "sha256:" + SOURCE_ZIP_SHA',
 artifact_origin:'artifact["workflow_run"]["id"] == SOURCE_RUN and artifact["workflow_run"]["head_sha"] == original["head_sha"]',
 not_expired:'and not artifact["expired"]',
 outside_upload:'original_zip = out.parent / ("original-artifact-" + str(SOURCE_ARTIFACT) + ".zip")',
 result:'equal_pin(result_raw, original["result_pin"])',
 status:'result["status"] == "FAILED_MAINTENANCE"',
 native:'result["native_actions"] == 0',
 failure:'result["failure"] == "Required maintenance command failed: references-write"',
 result_inventory:'set(actual) == set(expected)',
 result_member_pin:'all(row[k] == actual[name][k] for k in ("bytes", "sha256", "git_blob"))',
 zip_member_size:'by_name[name]["bytes"] == row["bytes"]',
 read_bound:'raw = stream.read(row["bytes"] + 1)',
 whole_member:'pin = equal_pin(raw, row)',
 budget:'totals["selected_raw_bytes"] <= limits["selected_bytes"]',
 complete_chunks:'count = max(1, (len(raw) + limits["raw_chunk_bytes"] - 1) // limits["raw_chunk_bytes"])',
 slice:'part = raw[offset:offset + limits["raw_chunk_bytes"]]',
 offset:'offset = index * limits["raw_chunk_bytes"]',
 chunk_pins:'"original_member": pin, "raw_chunk": identity(part), "gzip_chunk": identity(compressed)',
 gzip:'gzip.compress(part, compresslevel=6, mtime=0)',
 binary_safe:'base64.b64encode(compressed).decode("ascii")',
 shard_cap:'len(raw) <= limits["shard_json_bytes"]',
 shard_count:'len(shards) < limits["shard_count"]',
 shard_total:'totals["shard_bytes"] <= limits["all_shard_bytes"]',
 one_piece:'len(shard_body(pending)) <= limits["shard_json_bytes"]',
 indexed_paths:'path = "shards/%03d.json" % index',
 matrix_cap:'0 < len(shards) <= limits["shard_count"]',
 producer_attempt:'"relay_run_attempt": os.environ["GITHUB_RUN_ATTEMPT"]',
 producer_commit:'"relay_commit": os.environ["GITHUB_SHA"], "activation": binding["manifest"]',
 no_extra_bodies:'"unselected_members_exported": False'},
 emit:{
 safe_manifest:'manifest_path.is_file() and not manifest_path.is_symlink() and manifest_path.stat().st_size <= 1024**2',
 producer_pin:'manifest_pin["sha256"] == expected_sha',
 original_policy:'manifest["original"] == policy["original"] and manifest["policy"] == policy_pin',
 run_attempt_commit:'manifest["relay_run_id"] == os.environ["GITHUB_RUN_ID"] and manifest["relay_run_attempt"] == "1" and manifest["relay_commit"] == os.environ["GITHUB_SHA"]',
 activation:'manifest["activation"] == binding["manifest"]',
 complete_members:'len(manifest["members"]) == len(expected) and {row["path"] for row in manifest["members"]} == set(expected)',
 pins:'all(row[k] == expected[row["path"]][k] for k in ("bytes", "sha256", "git_blob"))',
 contiguous:'[row["index"] for row in shards] == list(range(len(shards)))',
 total:'sum(row["bytes"] for row in shards) <= limits["all_shard_bytes"]',
 shard_path:'row["path"] == "shards/%03d.json" % row["index"] and row["bytes"] <= limits["shard_json_bytes"]',
 whole_shard:'equal_pin(raw, selected)',
 chunk_scope:'chunk["path"] in expected',
 chunk_pin:'chunk["original_member"] == {k: expected[chunk["path"]][k] for k in ("bytes", "sha256", "git_blob")}',
 chunk_bound:'chunk["offset"] == chunk["index"] * limits["raw_chunk_bytes"] and chunk["raw_chunk"]["bytes"] <= limits["raw_chunk_bytes"]',
 wire_hash:'"wire_sha256": hashlib.sha256(wire.encode("ascii")).hexdigest()',
 wire_parts:'pieces = [wire[i:i+32768] for i in range(0, len(wire), 32768)]',
 bounded_output:'sum(len(line.encode("utf-8")) + 1 for line in output) < limits["per_job_log_bytes"] - 65536'},
 limits:{
 memory:'resource.setrlimit(resource.RLIMIT_AS, (limits["memory_bytes"], limits["memory_bytes"]))',
 cpu:'resource.setrlimit(resource.RLIMIT_CPU, (limits["cpu_seconds"], limits["cpu_seconds"]))',
 file:'resource.setrlimit(resource.RLIMIT_FSIZE, (limits["download_bytes"], limits["download_bytes"]))',
 affinity:'os.sched_setaffinity(0, {min(cpus)})',
 wall:'signal.alarm(limits["wall_seconds"])'},
 main:{
 preserve:'require(not result_path.exists(), "Existing relay result must be preserved")',
 diagnostic:'"failure_type": type(error).__name__, "failure_phase": PHASE',
 bounded_frames:'for frame in frames[-8:]',
 redacted:'else "Relay operation failed; no URL, credential or unverified bytes are printed."',
 bounded_message:'str(error)[:512] if type(error).__name__ == "VerificationError"',
 saved:'atomic_json(result_path, result)',
 failure_exit:'code = 1'}
 };
 const pieces={inputs,download,inventory,prepare,emit,limits,main};
 for(const[k,values]of Object.entries(clauses))for(const[id,t]of Object.entries(values))has("source."+k+"."+id,pieces[k],t);

 for(const[id,a,b]of [
 ["guard_before_metadata","inputs(checkout, out)",'phase("read_original_run_metadata")'],
 ["metadata_before_zip",'original["head_sha"]',"download_original(original_zip"],
 ["zip_before_read","zip_pin = download_original(","with zipfile.ZipFile("],
 ["inventory_before_read","inventory = zip_inventory(",'result_raw = archive.read("RESULT.json")'],
 ["result_before_parse",'equal_pin(result_raw, original["result_pin"])',"result = unique_json(result_raw)"],
 ["member_before_encoding","pin = equal_pin(raw, row)","compressed = gzip.compress("],
 ["manifest_before_outputs",'atomic_json(out / "BUNDLE_MANIFEST.json", manifest)','with open(os.environ["GITHUB_OUTPUT"]']
 ])yes("ordering."+id,prepare.indexOf(a)>=0&&prepare.indexOf(b)>prepare.indexOf(a));
 yes("ordering.cap_before_print",emit.indexOf('limits["per_job_log_bytes"] - 65536')<emit.indexOf("print(line, flush=True)"));
 eq("single_original_acquisition",(source.match(/zip_pin = download_original\(/g)||[]).length,1);
 yes("emit.no_original_acquisition",!emit.includes("download_original(")&&!emit.includes("api_json(")&&!emit.includes("zipfile."));
 yes("relay.no_execution_or_path_extraction",!/\bsubprocess\b|os\.system|os\.exec|os\.spawn|\b(?:eval|exec|compile|pickle)\s*\(|extractall|\.extract\(|\bSupervisor\s*\(|\.stage\s*\(/.test(source));
 has("network.scope",source,'path.startswith("/repos/" + REPOSITORY + "/actions/")');
 has("network.https_only",source,'parsed.scheme == "https" and not parsed.username and not parsed.password');
 has("network.redirect_cap",source,'max_redirections = 5');
 has("network.strip_token",source,'next_request.remove_header("Authorization")');
 has("network.strip_proxy_token",source,'next_request.remove_header("Proxy-Authorization")');
 has("network.metadata_bound",source,'raw = stream.read(2 * 1024**2 + 1)');
 has("network.metadata_unique",source,'return raw, unique_json(raw)');
 has("common.safe_components",common,'not value.is_absolute() and all(x not in ("", ".", "..") for x in value.parts) and value.as_posix() == name');
 has("common.unique_keys",common,'require(key not in out, "Repeated JSON key")');
 has("common.exclusive_write",common,'with path.open("xb") as stream:');
 for(const t of ['"GITHUB_RUN_ATTEMPT") == "1"','event["after"] == sha and event["before"] == activation["event_before"]','and not event.get("deleted") and not event.get("forced")','activation["parents"] == parents and len(parents) == 1','sorted(actual_names) == sorted(expected_names)','old.get(path) == row["old"] and new.get(path) == row["new"]'])has("guard.inherited."+t,guard,t);
 const jobs=[...wf.slice(wf.indexOf("\njobs:\n")).matchAll(/^  ([a-z_]+):$/gm)].map(m=>m[1]);
 eq("workflow.only_custody_jobs",jobs,["capture","export_original_shard"]);
 has("workflow.read_only",wf,"permissions:\n  contents: read\n  actions: read");
 yes("workflow.no_write_permissions",!/contents:\s*write|actions:\s*write|id-token:\s*write/.test(wf));
 has("workflow.branch",wf,"branches:\n      - research/direct196-terminal-three-5c8c");
 yes("workflow.only_push",!/\bworkflow_dispatch\b|\bpull_request\b|\bschedule:/.test(wf));
 has("workflow.literal_repo",wf,"github.repository == 'taco-jpg/p196-algorithm'");
 has("workflow.literal_ref",wf,"github.ref == 'refs/heads/research/direct196-terminal-three-5c8c'");
 has("workflow.event",wf,"github.event_name == 'push'");
 has("workflow.same_concurrency",wf,"group: p196-terminal-three-new-math-5c8c");
 has("workflow.no_cancellation",wf,"cancel-in-progress: false");
 eq("workflow.two_depth8",(wf.match(/fetch-depth: 8/g)||[]).length,2);
 eq("workflow.no_persisted_credentials",(wf.match(/persist-credentials: false/g)||[]).length,2);
 eq("workflow.one_prepare",(wf.match(/artifact_relay\.py" prepare/g)||[]).length,1);
 eq("workflow.one_emit",(wf.match(/artifact_relay\.py" emit/g)||[]).length,1);
 yes("workflow.no_regeneration_native_command",!/run_native\.py|maintenance\.py|leanchecker|research_catalog\.py|check_references\.py|lake build/.test(wf));
 has("workflow.producer_success_gate",wf,"if: needs.capture.result == 'success'");
 has("workflow.finite_parallel",wf,"max-parallel: 4");
 has("workflow.producer_artifact_id",wf,"artifact-ids: \${{ needs.capture.outputs.artifact_id }}");
 has("workflow.producer_manifest_pin",wf,"TERMINAL_RELAY_MANIFEST_SHA256: \${{ needs.capture.outputs.manifest_sha256 }}");
 has("workflow.producer_index",wf,"TERMINAL_RELAY_INDEX: \${{ matrix.index }}");
 has("workflow.original_not_uploaded",wf,"path: \${{ runner.temp }}/terminal-original-generated-relay");
 has("workflow.failure_evidence",wf,"id: export\n        if: always()");
 const bootstrap=[...wf.matchAll(/"(native_common\.py|guard\.py|artifact_relay\.py)":"([0-9a-f]{64})"/g)];
 eq("bootstrap.every_occurrence",bootstrap.length,6);
 const names={"native_common.py":"native_common.original.py","guard.py":"guard.original.py","artifact_relay.py":"artifact_relay.py"};
 for(let i=0;i<bootstrap.length;i++){
  const [raw,name,digest]=bootstrap[i];eq("bootstrap.source_identity."+i,digest,I.pins[names[name]].sha256);
  eq("bootstrap.manifest_identity."+i,digest,A.reviewed_files[K+"/"+name].sha256);
 }
 for(const m of wf.matchAll(/uses: actions\/([a-z-]+)@([^\s]+)/g))eq("action_pin."+m[1]+"."+m.index,m[2],{checkout:"11d5960a326750d5838078e36cf38b85af677262","upload-artifact":"ea165f8d65b6e75b540449e92b4886f43607fa02","download-artifact":"d3f86a106a0bac45b974a628896c90dbdf5c8093"}[m[1]]);
 has("official_download_current_run_default",F.download_action_yml,"default: \${{ github.run_id }}");
 has("official_download_ids",F.download_action_yml,"artifact-ids:");
 has("official_download_no_external_token_default",F.download_action_yml,"If this is not specified, the action will attempt to download artifacts from the current repository and the current workflow run.");
 const sourceBindings=x=>x.id===o.artifact_id&&x.name===o.artifact_name&&x.size_in_bytes===o.artifact_bytes&&x.digest==="sha256:"+o.artifact_sha256&&!x.expired&&x.workflow_run.id===o.run_id&&x.workflow_run.head_sha===B;
 yes("model.original_metadata_positive",sourceBindings(artifact));
 for(const [label,mut]of [["wrong_id",{...artifact,id:0}],["wrong_size",{...artifact,size_in_bytes:artifact.size_in_bytes+1}],["wrong_digest",{...artifact,digest:"sha256:"+"0".repeat(64)}],["expired",{...artifact,expired:true}],["wrong_run",{...artifact,workflow_run:{...artifact.workflow_run,id:0}}],["wrong_head",{...artifact,workflow_run:{...artifact.workflow_run,head_sha:"0".repeat(40)}}]])yes("model.original_metadata_rejects."+label,!sourceBindings(mut));
 const memberMatch=x=>{const e=expected[x.path];return !!e&&["bytes","sha256","git_blob"].every(k=>x[k]===e[k]);},good=selected.find(x=>x.role==="actual_generated_file");
 yes("model.member_positive",memberMatch(good));
 for(const[label,mut]of [["size",{...good,bytes:good.bytes+1}],["sha",{...good,sha256:"0".repeat(64)}],["git",{...good,git_blob:"0".repeat(40)}],["unlisted",{...good,path:"generated/not-selected"}]])yes("model.member_rejects."+label,!memberMatch(mut));
 const boundedLog=n=>n<P.limits.per_job_log_bytes-65536;
 yes("model.log_below_limit",boundedLog(P.limits.per_job_log_bytes-65537));
 yes("model.log_at_limit_rejected",!boundedLog(P.limits.per_job_log_bytes-65536));
 yes("model.log_above_limit_rejected",!boundedLog(P.limits.per_job_log_bytes));
 const shardIndex=i=>/^\d{3}$/.test(i)&&Number(i)<P.limits.shard_count;
 for(const [value,ok]of [["000",true],["063",true],["064",false],["-01",false],["../",false],["999",false],["0",false]])eq("model.index."+value,shardIndex(value),ok);
 const future={...A,independent_control_review:{status:"PASS",map:"1".repeat(40),scope:"Completed relay review"},activation_scope:"Exact original artifact custody under the completed relay review."};
 eq("final_transition_only_review_scope",Object.keys(A).filter(k=>JSON.stringify(A[k])!==JSON.stringify(future[k])).sort(),["activation_scope","independent_control_review"]);
 eq("final_transition_mode_remains_maintenance",future.mode,"maintenance_only");
 const failed=C.filter(x=>!x.pass);
 return {schema:"p196.original-artifact-relay.distinct-executed-checks.v1",status:failed.length?"FINDINGS":"PASS_STATIC_CONTROL_REVIEW",passed:C.length-failed.length,failed:failed.length,checks:C,qualification:"Executed V8 source, immutable-metadata and small validation-boundary models. No Python/ZIP/archive/native/ref execution. Boundary models are independent representations of reviewed conditions, not executions of the Python implementation."};
};