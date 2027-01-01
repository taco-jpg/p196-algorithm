function checkAffineRestoration(input,H){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const equal=H.equal,parse=JSON.parse;
 const c=input.controller,w=input.workflow,m=parse(input.manifest),a=parse(input.authority);
 const s=parse(input.selection),it=parse(input.interface),t=parse(input.template),inv=parse(input.inverse);
 const policy=parse(input.policy),selected=parse(input.originalSelection),report=parse(input.full55);
 const md=parse(input.metadata),q=parse(input.metadataQualification),contract=parse(input.keyContract);
 const docs={controller:c,workflow:w,manifest:input.manifest,authority:input.authority,
  selection:input.selection,interface:input.interface,template:input.template,inverse:input.inverse};
 for(const [name,raw]of Object.entries(docs))ck("Whole "+name+" identity",equal(H.textPin(raw),input.pins[name]));
 ck("Manifest/authority selection",equal(a.manifest,input.pins.manifest)&&equal(a.selection,m.selection)&&equal(m.selection,input.pins.selection));
 ck("Counts exact authority/manifest/selection",equal(a.counts,m.counts)&&equal(m.counts,s.counts));
 ck("Four original copies",s.copies.length===s.counts.original_objects_copied&&s.copies.length===4);
 ck("One unchanged source build",s.counts.unchanged_accepted_source_builds_max===1);
 ck("One fresh artifact import audit",s.counts.fresh_artifact_import_audits_max===1);
 ck("Five named audits and no full-type examples",s.counts.named_artifact_audits===5&&s.counts.full_public_type_examples===0);
 ck("No new theorem/full-type credit",s.counts.new_mathematical_credit===0&&s.counts.new_full_type_credit===0);
 ck("Copied providers never invoked",s.counts.copied_provider_source_executions===0);
 ck("Disabled authority",a.execution_authorized===false&&a.status==="DISABLED_AWAITING_ROOT_FREEZE");
 ck("Inert template",t.stage_commit===null&&t.automatic_retry_allowed===false);
 for(const name of ["controller","authority","manifest","selection","workflow"])
  ck("Template "+name,equal(t[name],input.pins[name]));
 ck("Manifest exact original policy",equal(Object.fromEntries(Object.entries(m.archive).filter(([k])=>!["acquisition_owner","existing_acquisition_state"].includes(k))),policy.original));
 ck("Exact original reader hash",m.original_reader.sha256===policy.original.reader_sha256);
 ck("Runtime original/current exact",policy.runtime.compiler_sha256===m.runtime.executable.sha256&&
  m.runtime.executable.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 ck("Official SDK exact",m.runtime.archive.bytes===343842845&&m.runtime.archive.sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe");
 ck("Limits original",equal(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ck("Original metadata already acquired",m.request_contract.additional_old_metadata_requests===0&&q.acquisition_accounting.additional_metadata_requests===0);
 ck("One exact artifact download",m.request_contract.artifact_id===17802523155&&m.request_contract.archive_downloads_maximum===1);
 ck("Original job/run/log requests zero",m.request_contract.old_run_job_log_requests===0);
 const artifacts=md.artifacts.filter(x=>x.id===17802523155),art=artifacts[0];
 ck("Single donor metadata",artifacts.length===1);
 ck("Saved archive identity",art&&art.size_in_bytes===56254409&&art.digest==="sha256:"+m.archive.zip_sha256&&art.expired===false);
 ck("Saved original run/head",art&&art.workflow_run.id===m.archive.run_id&&art.workflow_run.head_sha===m.archive.source_commit);
 ck("Metadata qualification exact",equal(q.artifact,art)&&equal(q.actual_saved_metadata,m.saved_artifact_metadata));
 ck("Original full55 accepted",report.status==="passed"&&report.errors.length===0&&
  ["rules","build","kernel_replay","axioms"].every(k=>report.phases[k].status==="passed"));
 ck("Original full55 compiler/toolchain",report.compiler_version===m.runtime.version&&report.toolchain===m.archive.toolchain);
 const seen=new Set(["Std","Lean"]);let total=0;
 for(const row of s.copies){
  const raw=input.sources[row.module],srcPin=H.textPin(raw),old=selected[row.module];
  ck(row.module+" source whole identity",equal(srcPin,row.source));
  ck(row.module+" exact selected authority",equal(old,row.original_qualification));
  ck(row.module+" original object SHA",old.object_sha256===row.expected_original_object_sha256);
  ck(row.module+" original key",old.original_stored_kernel_key===row.expected_original_key&&
   report.phases.kernel_replay.accepted_module_keys[row.module]===row.expected_original_key);
  ck(row.module+" original source acceptance",report.source_modules_sha256[row.module]===row.source.sha256);
  const imports=raw.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).split(/\s+/));
  ck(row.module+" literal imports",equal(imports,row.imports)&&imports.every(x=>seen.has(x)));
  const stem="lean/"+row.module.replaceAll(".","/");
  ck(row.module+" archive paths",row.source_member===stem+".lean"&&row.object_member===stem+".olean"&&row.optional_trace_member===stem+".trace");
  ck(row.module+" unchanged historical scope",old.new_compilation===false&&old.new_replay===false&&
   old.acceptance_source==="original_history_native_ledger");
  seen.add(row.module);total+=srcPin.bytes;
 }
 const target=s.build_target,gs=input.sources[target.module],gp=H.textPin(gs);
 ck("Guards exact unchanged source",equal(gp,target.source)&&gp.git_blob==="4b2822c82fc3df7177acdcc8ee001051759ed7c0");
 ck("Guards original accepted key/source",report.source_modules_sha256[target.module]===gp.sha256&&
  report.phases.kernel_replay.accepted_module_keys[target.module]===target.original_accepted_key);
 ck("Guards separate dependency-build role",target.role==="dependency_cache_rebuild"&&target.source_body_changes===0);
 ck("Guards original object explicitly unknown",target.original_object_identity===null);
 ck("Guards exact direct dependency",equal(target.imports,["P196.PaperAffineRuns.Sums"])&&seen.has(target.imports[0]));
 ck("All five source bytes",total+gp.bytes===25450);
 const names=[...gs.matchAll(/^theorem\s+([A-Za-z_][A-Za-z_0-9]*)/gm)].map(x=>"PaperAffineDynamics."+x[1]);
 const expected="import "+target.module+"\n\n"+names.map(n=>"#print axioms "+n).join("\n")+"\n";
 ck("Five unchanged theorem names",names.length===5&&equal(names,s.artifact_audit.audits));
 ck("Fresh import-only audit bytes",input.auditDriver===expected&&equal(H.textPin(expected),s.artifact_audit.source));
 ck("Fresh audit has zero complete types",s.artifact_audit.public_type_count===0&&!/^example\b/m.test(expected));
 ck("No inline source audit mutation",target.audits.length===0&&!/^#print axioms/m.test(gs));
 ck("Original key contract exact normalization",contract.toolchain.text.trim()===m.archive.toolchain&&
  contract.full_literal.includes("h = hashlib.sha256(TOOLCHAIN.encode())")&&contract.full_literal.includes('base + ".trace"'));
 function fn(raw,name){
  const lines=raw.split("\n"),begin=lines.findIndex(x=>x.startsWith("def "+name+"("));
  if(begin<0)return null;
  let end=begin+1;while(end<lines.length&&(!lines[end].trim()||/^\s/.test(lines[end])))end++;
  return lines.slice(begin,end).join("\n").trimEnd();
 }
 for(const name of input.reusedFunctions)ck("Literal reused "+name,fn(c,name)===fn(input.donor,name));
 const defs=[...c.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].map(x=>x[1]);
 ck("Unique top-level definitions",defs.length===new Set(defs).size);
 ck("Safe redirect retained",c.includes('if nxt is not None: nxt.remove_header("Authorization")'));
 ck("Strict HTTPS/token host retained",c.includes('require(url.startswith("https://"),"HTTPS required")')&&c.includes('urllib.parse.urlsplit(url).hostname=="api.github.com"'));
 ck("Single exact archive download call",c.split('    download("https://api.github.com/repos/"+REPO+"/actions/artifacts/17802523155/zip",').length===2);
 ck("No historical run/job/log literal endpoint",!c.includes("/actions/runs/51672306143")&&!c.includes("/actions/jobs/159727422027")&&!c.includes("/logs"));
 ck("Archive attempt guarded",c.includes('require(ARCHIVE_DOWNLOAD_ATTEMPTS==0')&&c.includes("ARCHIVE_DOWNLOAD_ATTEMPTS+=1"));
 ck("No archive execution/extractall",!c.includes("z.extract")&&!c.includes("extractall(imports"));
 ck("Subset member paths constrained",c.includes('name in allowed and name not in entries')&&c.includes('target["source_member"] in entries and target["object_member"] in entries'));
 ck("Unlisted trace cannot disappear",c.includes('(target["optional_trace_member"] in entries)==')&&c.includes('(target["optional_trace_member"] in by_name)'));
 ck("Original key includes exact trace",c.includes('h=hashlib.sha256(pins["toolchain"].encode());h.update(obj)')&&c.includes("if trace is not None:h.update(trace)"));
 ck("Original key joins original ledger",c.includes('h.hexdigest()==target["expected_original_key"]==ledger.get(module)'));
 ck("All four verified before installation",c.includes('require(len(pending)==4,"All four originals verified before installation")'));
 ck("No dependency overwrite",c.includes('require(not destination.exists(),"No dependency overwrite")'));
 ck("No ledger cache writes",!c.includes('imports/".lake"')&&!c.includes('root/"lean/.lake/kernel-replay-ok.json"'));
 ck("No full original reader execution",!c.includes('parser.add_argument')&&!c.includes('args.pins'));
 ck("Build only selected target",c.includes('receipt=invoke_original_guard(target,m["limits"],lean,imports,0)'));
 ck("Audit only after source PASS",c.includes('if receipt["status"]=="PASS":\n        install_fresh_object')&&c.includes('audit_receipt=import_type_audit(audit,m["limits"],lean,imports,"fresh_guards_audit")'));
 ck("Fresh qualified only after named audit PASS",c.includes('if audit_receipt["status"]=="PASS":\n            fresh=receipt["candidate_object"]'));
 ck("Fresh object not old identity",c.includes('"original_object_identity":None')&&c.includes('"fresh_object_original_key_equality_claimed":False'));
 ck("Archive-only cloud omission",c.includes('if name=="original_history289.zip":')&&!c.includes("PRIOR_CARRIER_ALLOWLIST"));
 ck("Selected objects fully emitted",m.output_contract.all_selected_sources_objects_traces_fully_emitted===true);
 ck("Complete stdout and receipts retained",m.output_contract.all_receipts_stdout_stderr_fully_emitted===true);
 ck("Output inventory complete list",c.includes('for path in sorted(OUT.rglob("*")):')&&c.includes('"inventory_self_excluded":True'));
 ck("Finally inventory and emission",c.includes("finally:\n        try:\n            finalize_output_inventory()\n            emit_cloud_files(OUT)"));
 ck("Bootstrap activation filename exact",w.includes('"affine-artifact-restoration1-ACTIVATE.json"')&&c.includes('"affine-artifact-restoration1-ACTIVATE.json"'));
 ck("Bootstrap/controller filename exact",w.includes('"affine-artifact-restoration1-controller.py"')&&w.includes('/affine-artifact-restoration1-controller.py"'));
 ck("No stale Guard activation filename",!c.includes("original-guard26-ACTIVATE.json")&&!c.includes("original-guard27-ACTIVATE.json"));
 ck("Uppercase controller stage explicit",it.paths.controller_stage_path.endsWith("/CONTROLLER.py")&&c.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"'));
 ck("Upload directory matches OUT",w.includes('/p196-affine-artifact-restoration1-'+"$"+'{{ github.run_id }}/')&&c.includes('"p196-affine-artifact-restoration1-"+os.environ["GITHUB_RUN_ID"]'));
 ck("Sole activation child retained",c.includes('len(files)==1')&&c.includes('files[0]["status"]=="added"')&&c.includes('[p["sha"] for p in commit["parents"]]==[stage]'));
 ck("First attempt/run only",c.includes('run["run_number"]==a["workflow_run_number"]==1')&&w.includes("if: github.run_attempt == 1"));
 ck("Read-only permissions",w.includes("contents: read")&&w.includes("actions: read")&&!w.includes("contents: write"));
 ck("Manifest/authority pins literal",c.includes("MANIFEST_PIN="+JSON.stringify(input.pins.manifest))&&c.includes("AUTHORITY_PIN="+JSON.stringify(input.pins.authority)));
 ck("Workflow controller pin exact",w.includes("CONTROLLER_PIN="+JSON.stringify(input.pins.controller)));
 for(const d of inv.documents){const r=d.regions[0];ck(d.name+" whole forward",d.before_utf8.slice(0,r.offset)+r.after+d.before_utf8.slice(r.offset+r.before.length)===d.after_utf8);ck(d.name+" whole reverse",d.after_utf8.slice(0,r.offset)+r.before+d.after_utf8.slice(r.offset+r.after.length)===d.before_utf8);}
 ck("Guard27 untouched",m.guard27_mutation_or_entry===0&&a.guard27_changes===0&&it.current_guard27_unchanged.source_driver_intake_changes===0);
 ck("No controller/helper/native execution claimed",Object.values(it.execution).every(v=>v===0));
 return {schema:"P196_AFFINE_ARTIFACT_RESTORATION_AUTHOR_STATIC_CHECKS_V1",comparisons:checks.length,
  findings:checks.filter(x=>!x.pass).length,checks,scope:"Static complete-text and exact-data checks only. Python AST/runtime unavailable; no controller, helper, source, audit, archive or endpoint execution."};
}
