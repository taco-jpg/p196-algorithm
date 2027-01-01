function reviewCompactFinite196Control(x,H){
 const checks=[];const c=(name,v,detail)=>checks.push({name,pass:!!v,...(v?{}:{detail})});
 const eq=(name,a,b)=>c(name,H.equal(a,b),{actual:a,expected:b});
 const src=x.controller.raw,wf=x.workflow.raw,m=x.manifest.data,d=x.derivation.data,oldm=x.oldManifest.data;
 const at=(a,p)=>p.reduce((v,k)=>v[k],a);
 const pin=(n,a,p)=>eq(n,H.textPin(a.raw),p);
 const contains=(n,s,t)=>c(n,s.includes(t));
 pin("controller whole immutable pin",x.controller,x.controller.pin);
 pin("manifest whole immutable pin",x.manifest,x.manifest.pin);
 pin("workflow whole immutable pin",x.workflow,x.workflow.pin);
 pin("whole derivation immutable pin",x.derivation,x.derivation.pin);
 pin("activation publisher whole immutable pin",x.publisher,x.publisher.pin);
 eq("whole original38 donor",d.whole_donor,x.donor.raw);
 eq("whole current controller",d.whole_controller,src);
 eq("derivation current controller binding",d.controller,x.controller.pin);
 eq("derivation current manifest binding",d.manifest,x.manifest.pin);
 eq("derivation current workflow binding",d.workflow,x.workflow.pin);
 eq("derivation exact donor binding",d.donor_controller,x.donor.pin);
 for(const r of d.literal_regions){
   eq("whole donor region "+r.name,x.donor.raw.split("\n").slice(r.from,r.to).join("\n")+"\n",r.body);
   c("region unique in donor "+r.name,x.donor.raw.split(r.body).length===2);
   if(r.name!=="immutable_blob_and_content_reader")c("literal region unique in current "+r.name,src.split(r.body).length===2);
 }
 eq("only declared immutable reader bound",d.reader_change.after,d.reader_change.before.replace("<=8*1024**2","<=64*1024**2"));
 contains("old exact reader",x.donor.raw,d.reader_change.before);
 contains("new exact reader",src,d.reader_change.after);
 eq("whole workflow after",d.workflow_after,wf);
 let forward=d.workflow_before;for(const [a,b] of d.workflow_replacements)forward=forward.split(a).join(b);
 let reverse=d.workflow_after;for(const [a,b] of [...d.workflow_replacements].reverse())reverse=reverse.split(b).join(a);
 eq("whole workflow forward derivation",forward,wf);eq("whole workflow reverse derivation",reverse,d.workflow_before);
 for(const p of d.new_body_parts)contains("whole new body "+p.name,src,p.whole_utf8);
 const stripped=JSON.parse(JSON.stringify(m));
 for(const [i,t] of m.build_order.entries()){
   const q=JSON.parse(JSON.stringify(t));delete q.peer_findings_check;
   eq("current target unchanged except exact peer adapter "+i,q,oldm.build_order[i]);
   eq("exact peer findings adapter "+i,at(x.peers[i].data,t.peer_findings_check.path),t.peer_findings_check.expected);
   delete stripped.build_order[i].peer_findings_check;
   eq("current source peer status "+i,x.peers[i].data.status,t.peer_status);
   eq("current source peer source "+i,x.peers[i].data.subject.source,t.source);
   eq("current source peer driver "+i,x.peers[i].data.subject.driver,t.public_type_audit.source);
   eq("current source peer API "+i,x.peers[i].data.subject.API,t.api);
   eq("API exact module retained "+i,x.apis[i].data.subject.module,t.module);
   eq("only fresh compiler role "+i,t.role,"new_guard_source");
 }
 eq("whole manifest exact six added findings adapters only",stripped,oldm);
 const literalPin=/^MANIFEST_PIN=(\{[^\r\n]*\})$/m.exec(src);
 eq("controller frozen manifest literal",JSON.parse(literalPin[1]),x.manifest.pin);
 const wp=/^\s*pin=(\{[^\r\n]*\})$/m.exec(wf);
 eq("workflow frozen controller literal",JSON.parse(wp[1]),x.controller.pin);
 const b=x.blocks,needed=["require","sha","blobsha","check","save","strings","SafeRedirect","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path","emit_cloud_files","write_api","publish_blob","activation_guard","validate_inputs","restore_qualified","main","preserve_current_evidence"];
 eq("exact whole named control regions",Object.keys(b),needed);

 const req={
 activation_guard:[
 'os.environ["GITHUB_REPOSITORY"] == REPO','os.environ["GITHUB_EVENT_NAME"] == "push"',
 'os.environ["GITHUB_REF"] == "refs/heads/main"','os.environ["GITHUB_RUN_ATTEMPT"] == "1"',
 'os.environ["GITHUB_RUN_NUMBER"] == "1"','[p["sha"] for p in commit["parents"]] == [a["stage_commit"]]',
 'len(commit["files"]) == 1','change["status"] == "added"','change["sha"] == identity(raw)["git_blob"]',
 'a["controller"] == identity(Path(__file__).read_bytes())','a["manifest"] == MANIFEST_PIN',
 'a["automatic_retry_allowed"] is False','ROOT_RELEASED_FIXED_SIX_SOURCE_NATIVE_BATCH',
 'CLOSED_COMPACT_FINITE196_NATIVE1_CONTROL','peer["findings"] == []','CURRENT_ACTIVATION = a'],
 validate_inputs:[
 'prior["status"] == "ACTUAL_COMPLETE_ORIGINAL37_PARTITION_ADOPTED"','len(prior["providers"]) == 77',
 'prior_adoption["provider_count_after_admission"] == 77','prior_adoption["findings"] == []',
 'previous["count"] == 980','len(occupied38) == 10','sorted(set(previous["excluded_source_ids"] + occupied38))',
 '== 990','len(targets) == 6','target["role"] == "new_guard_source"',
 'source = get_blob(target["source"])','driver = get_blob(target["public_type_audit"]["source"])',
 'imports_of(driver) == [module]','api["subject"]["module"] == module',
 'api["whole_source_utf8"].encode("utf-8") == source','select_path(api, target["api_driver_text_path"]).encode("utf-8") == driver',
 'peer["subject"]["source"] == target["source"]','peer["subject"]["driver"] == target["public_type_audit"]["source"]',
 'peer["subject"]["API"] == target["api"]','api["ordered_audits"] == target["audits"]',
 'source_names == driver_names == target["audits"]','m["public_type_audits_by_module"][module] == target["public_type_audit"]',
 '== 17 and','== 16','CURRENT_MANIFEST = m'],
 restore_qualified:[
 'source = get_blob(p["source"])','imports_of(source) == p["imports"]','raw = get_blob(p["object"])',
 'require(not dest.exists()','dest.chmod(0o444)','check(dest.read_bytes(), p["object"]',
 '{k: p[k] for k in ("status", "kind", "qualification") if k in p}',
 'len(ready) == len(restored) == 77','== 47937200','"provider_compiler_invocations": 0',
 '"prior_type_reexecutions": 0','"old_archive_downloads": 0','"authority": m["baseline"]'],
 main:[
 'OUT.mkdir(exist_ok=False)','INPUTS.mkdir(exist_ok=False)','activation_guard()','m, providers = validate_inputs()',
 'preflight = publish_blob(','ready = restore_qualified(m, providers, imports)','lean = install_runtime(m)',
 'if blocked:','"status": "EXPLICIT_UNINVOKED"','"compiler_invocations": 0',
 'receipt = invoke_original_guard(target, m["limits"], lean, imports, index)',
 'if receipt["status"] == "PASS":','dest = install_fresh_object(',
 'audit = import_type_audit(','check(dest.read_bytes(), receipt["candidate_object"]',
 'if audit["status"] == "PASS":','"origin": "FRESH_SOURCE_AND_TYPE_PASS"',
 'final["status"] = "IMPORT_TYPE_AUDIT_REJECTED"','dest.unlink()',
 '"QUALIFIED_RECEIPT.json"','len(results) + len(uninvoked) == 6',
 'len(type_results) == sum(r["original"]["status"] == "PASS" for r in results)',
 '"prior_provider_compiler_invocations": 0','"prior_type_reexecutions": 0',
 '"automatic_retry_allowed": False','all(r["usable_fresh_object"] for r in results)'],
 preserve_current_evidence:[
 'for path in sorted(OUT.rglob("*"))','pin = identity(raw)','if pin["git_blob"] in known:',
 'raw.decode("utf-8", errors="strict")','publish_blob(raw)','raw_tree = write_api("git/trees", payload)["sha"]',
 'payload["base_tree"] = raw_tree','actual.get("truncated") is False',
 'set(got) == {r["path"] for r in rows}','got[r["path"]]["sha"] == r["pin"]["git_blob"]',
 'got[r["path"]].get("size") == r["pin"]["bytes"]','"prior_provider_binaries_in_current_artifact": 0',
 'inventory_pin = publish_blob(inventory_raw)','result_pin = publish_blob(result_raw)',
 '"git_ref_changes": 0','"native_qualification": "Only actual source PASS plus full-type PASS is eligible for adoption."',
 'except Exception as exc:','"CONTROLLER_FAILURE.json"','"consumed_markers"',
 'not (folder / "SOURCE_CONSUMED.json").exists()','"reason": "Controller stopped before this source entry"',
 'preserve_current_evidence(exit_code)','sys.exit(exit_code)']
 };
 for(const [name,needles] of Object.entries(req))for(const [i,n] of needles.entries())contains(name+" exact gate "+i,b[name],n);
 c("missing peer.module access is removed",!b.validate_inputs.includes('peer["subject"]["module"]'),x.peers[0].data.subject);
 const phaseOrder=["activation_guard()","validate_inputs()","preflight = publish_blob(","restore_qualified(","install_runtime(","invoke_original_guard(","install_fresh_object(","import_type_audit("].map(n=>b.main.indexOf(n));
 c("preflight and restoration precede fresh source/type execution",phaseOrder.every((n,i)=>n>=0&&(i===0||n>phaseOrder[i-1])));
 c("ready only after type PASS",b.main.indexOf('if audit["status"] == "PASS":')<b.main.indexOf('ready[target["module"]] ='));
 c("type rejection removes tentative import object",b.main.indexOf('final["status"] = "IMPORT_TYPE_AUDIT_REJECTED"')<b.main.indexOf("dest.unlink()"));
 c("flat restoration has no compiler/process/archive calls",!/subprocess|Popen|import_type_audit|invoke_original_guard|install_runtime|download\(/.test(b.restore_qualified));
 c("source invocation call appears once in new main",(b.main.match(/invoke_original_guard\(/g)||[]).length===1);
 c("imported-type invocation call appears once in new main",(b.main.match(/import_type_audit\(/g)||[]).length===1);
 c("source/type/runtime process entry points only",(src.match(/subprocess\.Popen\(/g)||[]).length===3&&!/\bsubprocess\.(?:run|call|check_call|check_output)\(/.test(src));
 contains("immutable runner write endpoint allowlist",b.write_api,'path in ("git/blobs", "git/trees")');
 c("runner has no mutable Git write API",!/\b(?:git\/refs|update_ref|create_commit|create_ref)\b/.test(src));
 contains("published blob content hash checked",b.publish_blob,'result["sha"] == pin["git_blob"]');

 contains("workflow sole activation path",wf,"paths:\n      - research/checkpoints/494839-finite196-native1/ACTIVATE.json");
 contains("workflow first original run/attempt",wf,"if: github.run_attempt == 1 && github.run_number == 1");
 contains("workflow no concurrent cancellation",wf,"cancel-in-progress: false");
 contains("workflow exact first runtime filename",wf,'run: python3 "$RUNNER_TEMP/p196-finite196-native1-controller.py"');
 contains("workflow always evidence backup",wf,"if: always()\n        uses: actions/upload-artifact@v4");
 contains("workflow exact output backup path",wf,"path: $"+"{{ runner.temp }}/p196-finite196-native1-$"+"{{ github.run_id }}/");
 contains("workflow retained evidence",wf,"retention-days: 30");
 const pub=x.publisher.raw;
 for(const n of ['finite196_native1_stage_verification")?.status!=="ALL_PATHS_MATCH"','finite196_native1_activation_successful',
 'finite196_native1_activation_candidate_commit','H.equal(got,pin)','d.some(x=>x.name==="ACTIVATE.json")',
 'stage_commit:head','ROOT_ACTIVATED_SIX_FRESH_SOURCES','automatic_retry_allowed:false',
 'source_count:6','full_public_type_count:17','ordered_audit_count:16',
 'prior_provider_compiler_invocations_authorized:0','tree_elements:entries','parent_sha:head',
 'expected_sha:head','force:false'])contains("publisher exact guard "+n,pub,n);
 c("publisher single added activation tree entry",pub.includes('const entries=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}];'));
 for(const p of ["CONTROLLER.py","MANIFEST.json","PEER.json","ROOT_RELEASE.json","research-494839-finite196-native1-once.yml"])contains("publisher actual-parent "+p,pub,p);
 const order=pub.indexOf("const checks=reads.map"),write=pub.indexOf('IO.put("finite196_native1_activation"');
 c("all actual-parent reads before activation publication",order>=0&&write>order);
 const known=new Set(x.pool.data.providers.map(p=>p.module));
 for(const [i,p] of x.pool.data.providers.entries()){
   c("flat provider safe module "+i,/^[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*$/.test(p.module));
   c("flat provider exact closed import set "+i,p.imports.every(v=>known.has(v)||["Std","Lean"].includes(v)));
   c("flat provider raw bytes below64MiB "+i,p.object.bytes>=0&&p.object.bytes<=64*1024**2);
   const q=Object.fromEntries(["status","kind","qualification"].filter(k=>k in p).map(k=>[k,p[k]]));
   c("flat provider retains some qualified classification "+i,Object.keys(q).length>0);
 }
 eq("actual38 exclusion authority added later, no pool promotion",x.actual38.data.prior_actual77,m.baseline.actual77);
 eq("all ten38 now authenticated as consumed",x.actual38.data.consumed.map(r=>r.source.git_blob),m.current_consumption.original38_source_ids);
 eq("required copied pool remains77",m.counts.copied_providers,77);
 return {schema:"P196_COMPACT_FINITE196_NATIVE1_CONTROL_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(z=>!z.pass),checks,execution:"Pure read-only text/data review; no controller/helper/native/publisher invocation."};
}

