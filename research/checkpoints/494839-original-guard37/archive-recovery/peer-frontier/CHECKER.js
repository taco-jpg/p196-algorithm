function checkRecovery(S,H){
 const checks=[]; const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(!pass?{detail}:{} )});
 const eq=(name,a,b)=>add(name,H.canonical(a)===H.canonical(b),{actual:a,expected:b});
 const raw=r=>S.texts[S.roles[r].git_blob],obj=r=>JSON.parse(raw(r));
 const p=raw("program"),w=raw("workflow"),pub=raw("publisher"),m=obj("manifest"),pk=obj("packet"),inv=obj("correction_inverse"),run=obj("original.terminal_run"),jobs=obj("original.terminal_jobs"),arts=obj("original.terminal_artifacts"),trans=obj("original.log_transport_failures"),compat=obj("observer_compatibility");
 for(const [r,pin] of Object.entries(S.roles))eq("whole immutable identity "+r,H.textPin(raw(r)),pin);
 eq("manifest repository",m.repository,"taco-jpg/p196-algorithm");
 eq("exact original",[m.original.run_id,m.original.job_id,m.original.activation_commit,m.original.attempt,m.original.run_number],[53109759010,164460838351,"cb37a5aeea25109135c4d9b6c822d32f6242cfde",1,1]);
 eq("saved native run",[run.id,run.head_sha,run.status,run.conclusion,run.run_attempt,run.run_number,run.event,run.head_branch,run.repository.full_name],[m.original.run_id,m.original.activation_commit,"completed","success",1,1,"push","main",m.repository]);
 const job=jobs.jobs.find(j=>j.id===m.original.job_id);eq("saved native job",[job.id,job.run_id,job.status,job.conclusion],[m.original.job_id,m.original.run_id,"completed","success"]);
 add("every saved job step succeeded",job.steps.every(s=>s.status==="completed"&&s.conclusion==="success"));
 eq("whole original artifact record",m.artifact,arts.artifacts.find(a=>a.id===m.artifact.id));
 eq("artifact bytes digest",[m.artifact.id,m.artifact.size_in_bytes,m.artifact.digest,m.artifact.expired],[18389517534,18891089,"sha256:01b71b4a3f9b1b1b49d59467052ebc759a5bfd3e59cc00700977c005b895bb20",false]);
 eq("artifact origin",[m.artifact.workflow_run.id,m.artifact.workflow_run.head_sha,m.artifact.workflow_run.head_branch],[m.original.run_id,m.original.activation_commit,"main"]);
 eq("artifact sole endpoint",m.artifact.archive_download_url,"https://api.github.com/repos/"+m.repository+"/actions/artifacts/18389517534/zip");
 for(const r of ["terminal_run","terminal_jobs","terminal_artifacts","log_transport_failures"])eq("saved original authority "+r,m.original[r],S.roles["original."+r]);
 for(const r of ["program","workflow","manifest"])eq("current author packet "+r,pk[r],S.roles[r]);
 eq("transport history",[trans.run_id,trans.job_id,trans.attempts.length,trans.successful_acquisitions,trans.native_reexecutions,trans.old_endpoint_requests],[m.original.run_id,m.original.job_id,2,0,0,0]);
 add("both log failures returned no bytes",trans.attempts.every(t=>/BEFORE.*BYTES_RETURNED/.test(t.status)&&t.error.isError));
 eq("parser limits",m.limits,{archive_bytes:18891089,member_count:5000,member_bytes:67108864,total_uncompressed_bytes:536870912,tree_json_bytes:3000000});
 eq("scope",m.scope,{archive_acquisitions_max:1,source_provider_type_compiler_invocations:0,old_original_endpoint_requests:0,git_ref_changes:0,repository_blob_and_tree_preservation_only:true,original_observer_mode:"COMPLETE_ORIGINAL_BYTES",original_decoded_log_acquired:false});
 eq("required native members",m.required_members,["ACTIVATE.json","ACTIVATION_CUSTODY.json","MANIFEST.json","SELECTION.json","AUTHORITY.json","INPUTS_VERIFIED.json","BATCH_RECEIPT.json","FRESH_CACHE_MANIFEST.json","CLOUD_CARRIER_INVENTORY.json","RUNTIME.json"]);
 const seen=new Map();for(let i=0;i<m.known_existing_blobs.length;i++){const q=m.known_existing_blobs[i];add("known full pin "+i,/^[0-9a-f]{40}$/.test(q.git_blob)&&/^[0-9a-f]{64}$/.test(q.sha256)&&Number.isSafeInteger(q.bytes)&&q.bytes>=0&&(!seen.has(q.git_blob)||H.canonical(seen.get(q.git_blob))===H.canonical(q)));seen.set(q.git_blob,q);}
 eq("known existing pin count",m.known_existing_blobs.length,428);
 eq("inverse old full bytes",inv.whole_before,raw("historical.program"));eq("inverse new full bytes",inv.whole_after,p);
 eq("inverse before identity",inv.before,S.roles["historical.program"]);eq("inverse after identity",inv.after,S.roles.program);
 eq("exact correction regions",inv.regions.length,2);
 let forward=inv.whole_before;for(let i=0;i<inv.regions.length;i++){const r=inv.regions[i];eq("forward occurrence "+i,forward.split(r.before).length-1,1);forward=forward.replace(r.before,r.after);}eq("whole forward exact",forward,p);
 let reverse=p;for(let i=inv.regions.length-1;i>=0;i--){const r=inv.regions[i];eq("reverse occurrence "+i,reverse.split(r.after).length-1,1);reverse=reverse.replace(r.after,r.before);}eq("whole reverse exact",reverse,inv.whole_before);
 const oldAssertions=inv.whole_before.split("\n").filter(x=>/^\s*assert\b/.test(x));
 for(let i=0;i<oldAssertions.length;i++)add("all original assertion gates literal "+i,p.includes(oldAssertions[i]));
 const need=(name,token)=>add(name,p.includes(token));
 for(const [name,token] of [
 ["HTTPS redirects",'if not newurl.startswith("https://"):'],
 ["redirect bearer stripping",'nxt.remove_header("Authorization")'],
 ["bounded read","raw = response.read(maximum + 1)"],
 ["immutable input full pin",'assert identity(raw) == pin'],
 ["new blob exact sha",'assert d["sha"] == p["git_blob"]'],
 ["safe member path",'assert all(part not in ("", ".", "..") for part in name.split("/"))'],
 ["unique nonencrypted member",'assert name not in seen and not (info.flag_bits & 1)'],
 ["no symlink","assert not stat.S_ISLNK(mode)"],
 ["complete CRC-checked member read","raw = z.read(info)"],
 ["each full member pin","p = identity(raw)"],
 ["known copy full identity",'assert p == known[p["git_blob"]]'],
 ["strict UTF8",'content = raw.decode("utf-8", errors="strict")'],
 ["binary NUL routing",'if b"\\0" in raw:'],
 ["binary exact blob",'entry["sha"] = put_blob(raw)["git_blob"]'],
 ["UTF8 exact tree content","candidate = dict(entry, content=content)"],
 ["tree chain",'payload["base_tree"] = raw_tree'],
 ["full recursive tree",'api("GET", "git/trees/" + raw_tree + "?recursive=1")'],
 ["no truncated readback",'assert actual.get("truncated") is False'],
 ["complete raw member path set",'assert set(actual_files) == {r["path"] for r in rows}'],
 ["every raw tree sha exact",'assert got["sha"] == r["pin"]["git_blob"] and got["mode"] == "100644"'],
 ["no omissions",'"omissions": []'],
 ["no invented decoded log",'"original_decoded_log_acquired": False'],
 ["zero theorem credit",'"self_tests": tests, "mathematical_adoptions": 0'],
 ["main exceptions propagate",'if __name__ == "__main__":\n    main()'],
 ["unverified retention filename",'(ROOT / "ACQUIRED_ORIGINAL37_UNVERIFIED.bin").write_bytes(raw)'],
 ["unverified identity and bound",' "complete_original_archive_authenticated": False'],
 ["verified rename",'(ROOT / "ACQUIRED_ORIGINAL37_UNVERIFIED.bin").replace(ROOT / "ORIGINAL37.zip")']
 ])need(name,token);
 add("no native or ref code in program",!/\b(?:subprocess|Popen|exec|eval)\b|os\.(?:system|popen)|extractall|\.extract\(|git\/refs|git\/ref|create_commit|update_ref/.test(p));
 add("no broad error suppression",!p.includes("except Exception"));
 const request=p.slice(p.indexOf("def request_bytes"),p.indexOf("def api")),get=p.indexOf('    archive = request_bytes("GET", "actions/artifacts/18389517534/zip"'),size=p.indexOf('    assert len(archive) == artifact["size_in_bytes"]'),digest=p.indexOf('    assert hashlib.sha256(archive).hexdigest()'),rename=p.indexOf('    (ROOT / "ACQUIRED_ORIGINAL37_UNVERIFIED.bin").replace'),zip=p.indexOf("    with zipfile.ZipFile(io.BytesIO(archive))");
 add("all returned bounded archive bytes saved before size bound",request.indexOf('.write_bytes(raw)')>0&&request.indexOf('.write_bytes(raw)')<request.indexOf("    if len(raw) > maximum:"));
 add("unverified progress saved before size bound",request.indexOf("save_progress(")>0&&request.indexOf("save_progress(")<request.indexOf("    if len(raw) > maximum:"));
 need("response retention only exact artifact",'if method == "GET" and path == "actions/artifacts/18389517534/zip":');
 add("length and SHA gates before verified rename",get<size&&size<digest&&digest<rename&&rename<zip);
 add("permission preflight before original GET",p.indexOf("    preflight = put_blob(")<get);
 eq("sole original GET",(p.match(/archive = request_bytes\("GET", "actions\/artifacts\/18389517534\/zip"/g)||[]).length,1);
 add("whole verified ZIP Git publication before parse",rename<p.indexOf("    archive_pin = put_blob(archive)")&&p.indexOf("    archive_pin = put_blob(archive)")<zip);
 add("prepared synthetic ZIP tests precede original GET",p.indexOf("    tests = self_test()")<get);
 const wp=w.match(/          pin=(\{[^\n]+\})/);eq("workflow full current program pin",wp&&JSON.parse(wp[1]),S.roles.program);
 const oldw=raw("historical.workflow");const oldpin=oldw.match(/          pin=(\{[^\n]+\})/)[1];
 eq("workflow only program pin successor",oldw.replace(oldpin,JSON.stringify(S.roles.program)),w);
 for(const token of ["contents: write","actions: read","github.run_attempt == 1 && github.run_number == 1","cancel-in-progress: false","if: always()","path: ${{ runner.temp }}/p196-original37-archive-recovery/","retention-days: 30","assert actual==pin","assert len(data)<=1048576",'run: python3 "$RUNNER_TEMP/p196-original37-archive-recovery.py"'])add("workflow "+token,w.includes(token));
 add("workflow no checkout/Lean setup",!w.includes("actions/checkout")&&!/\blean\b|\blake\b|\bsubprocess\b/.test(w));
 try{new Function("return ("+pub+")");add("publisher JS syntax without invocation",true);}catch(e){add("publisher JS syntax without invocation",false,String(e));}
 for(const token of ['load("g37_archive_recovery_peer_pin")','load("g37_archive_recovery_release_pin")','load("g37_archive_recovery_stage_verification")?.status!=="ALL_PATHS_MATCH"','load("g37_archive_activation_successful")','/git/ref/heads/main','?ref="+head','Promise.allSettled','H.textPin(r.structuredContent.content)','H.equal(got,pin)','d.some(x=>x.name==="ACTIVATE.json")','reads.map(r=>{if(r.status!=="fulfilled")throw r.reason','stage_commit:head','automatic_retry_allowed:false','native_reexecution_authorized:false','entries=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}]','base_tree_sha:base.tree.sha','parent_sha:head','expected_sha:head','force:false','head===load("g37_archive_activation_candidate_commit")','status:"prior_publication_confirmed"'])add("publisher "+token,pub.includes(token));
 for(const [path,key] of [["/PROGRAM.py","g37_archive_recovery_program_pin"],["/MANIFEST.json","g37_archive_recovery_manifest_pin"],[".github/workflows/research-494839-original37-archive-recovery-once.yml","g37_archive_recovery_workflow_pin"]])add("publisher exact actual-parent "+path,pub.includes(path)&&pub.includes('load("'+key+'")'));
 eq("publisher sole expected-head CAS",(pub.match(/github_update_ref\(/g)||[]).length,1);
 eq("compatibility artifact",[compat.proposed_recovery.original_run_id,compat.proposed_recovery.original_job_id,compat.proposed_recovery.artifact_id,compat.proposed_recovery.artifact_bytes,compat.proposed_recovery.artifact_sha256],[m.original.run_id,m.original.job_id,m.artifact.id,m.artifact.size_in_bytes,m.artifact.digest.slice(7)]);
 eq("compatibility status",compat.status,"COMPATIBLE_WITH_COMPLETE_AUTHENTICATED_ORIGINAL_ARTIFACT_NO_OBSERVER_CHANGE");eq("observer unchanged",compat.source_and_observer_changes,0);eq("compatibility checks all pass",compat.checks.filter(c=>!c.pass),[]);eq("mode",compat.required_input.custody_mode,"COMPLETE_ORIGINAL_BYTES");
 const findings=checks.filter(c=>!c.pass);return{schema:"P196_ORIGINAL37_ARCHIVE_RECOVERY_PEER_CHECKS_V1",comparisons:checks.length,passed:checks.length-findings.length,findings,checks,execution:{original_endpoints:0,archive_downloads:0,python_or_program_or_publisher:0,observer_or_native:0,refs:0},syntax_validation:"Publisher JavaScript parsed without invocation. Python program and bootstrap wholly read; no Python interpreter or AST execution."};
}
