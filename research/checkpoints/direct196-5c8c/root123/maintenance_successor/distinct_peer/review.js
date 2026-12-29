function review120(I,H) {
 const checks=[],findings=[],need=(passed,id,detail)=>checks.push({id,passed:!!passed,...detail===undefined?{}:{detail}});
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,canonical(v)])):x;
 const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.git_blob_sha1||p.blob});
 const identity=s=>norm(H.pin(typeof s==="string"?s:Array.from(s)));
 const exact=(s,p)=>typeof s==="string"&&same(identity(s),norm(p));
 const safe=p=>typeof p==="string"&&p.length&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").includes("..");
 const X=JSON.parse(I.index),M=JSON.parse(I.map),F=I.files,V=I.references,P=M.packet_path,O=JSON.parse(V.old_capsule),B=O.packet_path;
 const policyRaw=F[P+"/hosted/activation_policy.json"],policy=JSON.parse(policyRaw),manifest=JSON.parse(F["detached_review_candidate.json"]);
 need(exact(I.map,X.subject),"subject.exact.map");
 for(const[n,p]of Object.entries(X.files)){need(safe(n),"safe."+n);need(exact(F[n],p),"body."+n);}
 for(const[n,p]of Object.entries(X.references))need(exact(V[n],p),"reference-body."+n);
 need(exact(I.trees,X.trees),"tree-evidence.body");
 need(M.files.length===24&&M.reused_exact_git_bodies.length===38&&M.review_records.length===5,"subject67.complete");
 need(M.actual_native_actions===0&&M.ref_mutations===0&&M.original_commit==="218eaf1fcf5682a3eb92475f227eae703c33d1b1","subject.execution.boundary");
 const T=JSON.parse(I.trees),changed={},unchanged=[],row=r=>r?{mode:r.mode,type:r.type,sha:r.sha}:null;
 for(const[id,t]of Object.entries(T.trees)){
  let bytes=[];for(const r of t.tree)bytes=bytes.concat(H.utf8((r.type==="tree"?"40000":r.mode)+" "+r.path+"\0"),r.sha.match(/../g).map(x=>parseInt(x,16)));
  need(t.sha===id&&t.truncated===false&&H.sha1(H.utf8("tree "+bytes.length+"\0").concat(bytes))===id,"git-tree."+id);
 }
 function walk(path,a,b){
  const x=Object.fromEntries((a?T.trees[a].tree:[]).map(r=>[r.path,r])),y=Object.fromEntries((b?T.trees[b].tree:[]).map(r=>[r.path,r]));
  for(const n of new Set([...Object.keys(x),...Object.keys(y)])){
   const u=x[n],v=y[n],p=path?path+"/"+n:n;
   if(same(row(u),row(v))){unchanged.push({path:p,...row(u)});continue;}
   if((!u||u.type==="tree")&&(!v||v.type==="tree"))walk(p,u?.sha,v?.sha);else changed[p]={before:row(u),after:row(v)};
  }
 }
 walk("",T.old_root,T.new_root);
 need(T.old_root==="1cdc51b673065516283a8fb49e456e0b4d365ac6"&&T.new_root===M.reviewed_tree,"tree.exact.roots");
 need(Object.keys(T.trees).length===38&&Object.keys(changed).length===64,"tree.counts38.64");
 need(same(changed,manifest.changes)&&same(changed,T.actual_delta),"tree.independent.complete.delta");
 need(unchanged.some(r=>r.path==="tools"&&r.sha==="7758a93df98624c7cb66eaec0b9a9eaecf9187cc")&&unchanged.some(r=>r.path==="lean"&&r.sha==="83c3c0be03af131d68a52c7278f521f0826d1e77"),"unchanged.checkers.and.lean");
 const newRows=Object.fromEntries(M.files.concat(M.reused_exact_git_bodies).map(r=>[r.path,r])),oldRows=Object.fromEntries(O.files.map(r=>[r.repository_path,r])),required={};
 for(const[n,r]of Object.entries(policy.required_files)){
  const pin=r.self_policy?identity(policyRaw):norm(r),expected=newRows[n]||oldRows[n];
  need(safe(n)&&!n.endsWith(".lean")&&!!expected&&same(pin,norm(expected)),"required.original.or.selected.identity."+n);
  required[n]={mode:"100644",type:"blob",sha:pin.git_blob};
 }
 required[M.workflow_path]={mode:"100644",type:"blob",sha:identity(F[M.workflow_path]).git_blob};
 need(Object.keys(required).length===251&&same(required,manifest.reviewed_git_entries),"manifest251.required.entries");
 need(same(Object.keys(policy.source_changes).sort(),Object.keys(changed).sort()),"policy64.exact.change.set");
 for(const[n,r]of Object.entries(changed))need(same(r.before,policy.source_changes[n])&&same(r.after,required[n]||null),"change.exact.before.after."+n);
 need(manifest.schema==="p196.acyclic-reviewed-activation.v1"&&manifest.reviewed_tree===M.reviewed_tree&&manifest.expected_parent===policy.base_anchor&&policy.base_anchor===M.original_commit,"manifest.fixed.subject");
 need(manifest.phase==="INITIAL_SOURCE_FIX"&&manifest.native_allowed===false&&manifest.source_ready_commit===null&&same(manifest.generated_catalog_files,{}),"initial.maintenance.only");
 need(same(manifest.policy,identity(policyRaw))&&same(manifest.raw_workflow,identity(F[M.workflow_path])),"manifest.raw.policy.workflow");
 need(!("future_commit" in manifest)&&!("head_commit" in manifest)&&!("generated_catalog_files" in policy)&&!policyRaw.includes(X.files["detached_review_candidate.json"].git_blob),"acyclic.detached.authority");
 const g=F[P+"/hosted/guard_activation.py"],w=F[M.workflow_path],template=F[P+"/hosted/workflow.template.yml"],mt=F[P+"/hosted/maintenance_check.py"],mat=F[P+"/hosted/materialize.py"];
 need(template.split("__POLICY_SHA256__").length===2&&template.replace("__POLICY_SHA256__",identity(policyRaw).sha256)===w,"raw.workflow.template");
 const gs=[
 "len(matches)==1 and message.count('P196-Reviewed-Manifest:')==1",
 "event['before']==m['expected_parent'] and event['after']==head",
 "==[m['expected_parent']]","==m['reviewed_tree']","entries('HEAD',required)==required",
 "actual_changed==set(changes)","generated=={} and m['native_allowed'] is False",
 "source==m['expected_parent']","==[p['base_anchor']]",
 "set(changes)==set(generated) and set(changes)<=set(declared)",
 "assert phase=='GENERATED_OUTPUT_STAGING' and m['native_allowed'] is True",
 "git('status','--porcelain')==b''","os.environ['GITHUB_RUN_ATTEMPT']=='1'",
 "os.environ['GITHUB_EVENT_NAME']=='push'","event.get('forced') is False and event.get('deleted') is False",
 "exact(catalog_raw,p['catalog_tool'])","assert m['reviewed_git_entries']==required"
 ];
 gs.forEach((s,n)=>need(g.includes(s),"guard.contract."+n));
 need(exact(V.catalog,policy.catalog_tool),"catalog.unchanged.tool");
 const block=V.catalog.match(/OUTPUTS = \(([\s\S]*?)\)\nGENERATED/),outputs=[...block[1].matchAll(/'([^']+)'/g)].map(x=>x[1]);
 need(outputs.length===14&&new Set(outputs).size===14,"catalog.actual14.outputs");
 need(w.includes("needs: maintenance")&&w.includes("needs.maintenance.result == 'success' && needs.maintenance.outputs.native_allowed == 'true'"),"workflow.native.needs.success.and.phase");
 need(w.includes("fetch-depth: 3")&&w.indexOf("sparse-checkout:")>w.indexOf("  exact-two:"),"workflow.full.maintenance.before.sparse.native");
 need(w.includes("contents: read")&&w.includes("actions: read")&&!/contents: write|actions: write|id-token: write|write-all/.test(w),"workflow.read.only.permissions");
 need(w.includes("PYTHONOPTIMIZE: '0'")&&w.includes("LEAN_NUM_THREADS: '1'"),"workflow.assertions.thread");
 need((w.match(/actions\/checkout@11d5960a326750d5838078e36cf38b85af677262/g)||[]).length===2&&(w.match(/actions\/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02/g)||[]).length===2,"workflow.exact.actions");
 need(w.includes("cancel-in-progress: false")&&w.includes("group: direct196-5c8c-hosted-native"),"workflow.shared.serial.lane");
 need(w.indexOf("export_maintenance_logs.py")<w.indexOf("export_catalog_carriers.py"),"workflow.diagnostics.first");
 const retired=F[O.workflow_path],oldWorkflow=F[P+"/reference/original_native_workflow.yml.txt"];
 need(retired===oldWorkflow.replace(/on:\n  push:[\s\S]*?\npermissions:/,"on:\n  workflow_dispatch:\npermissions:"),"retired.old.workflow.only.trigger.change");
 need(V.old_guard.includes("GITHUB_EVENT_NAME")&&V.old_guard.includes("'push'"),"retired.old.guard.dispatch.refused");
 const gates=[
 "assert not (root/'.git/info/sparse-checkout').exists()","tuple(research_catalog.OUTPUTS)",
 "'-m','unittest','discover','-s','tools','-p','test_*.py'","tools/research_catalog.py','--write'",
 "['research_catalog','check_references','audit_checkpoints','audit_preservation','check_documentation_language']",
 "'git','fetch','--no-tags','--depth=1'","root.rglob('source_manifest.json')",
 "'tools/verify.py','--changed',base","0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)",
 "'[axioms] 0 endpoints checked'","'full verification required by' not in text",
 "errors.append('Generated or other working-tree changes require Root review",
 "git('diff','--binary','--full-index')","write_new(E/'generated_files'/name,b)",
 "all(x['exit_code']==0 and not x['wall_timeout'] for x in commands) and not errors"
 ];gates.forEach((s,n)=>need(mt.includes(s),"maintenance.required."+n));
 need(same(policy.new_targets,["P196.Direct196Overflow.BTwoEightNineFourthBound","P196.Direct196Overflow.BOneFiveTenFourthLowerBound"])&&policy.accepted_providers===124&&policy.new_native_actions===8,"native.fixed.only289.1510");
 need(same(policy.limits,{seconds_per_action:1200,address_space_bytes:8589934592,threads:1,cpu_count:1}),"native.literal.limits");
 need(same(policy.unknown_execution,{session:8810,status:"HOST_LOSS_UNKNOWN",read_or_resume:false}),"unknown8810.untouched");
 for(const r of M.exact_byte_preserving_deletions)need(exact(F[r.path+".txt"],r)&&changed[r.path].after===null&&changed[r.path+".txt"].after.sha===r.git_blob,"archive.byte.preserved.move."+r.path);
 const oldPayload=F[P+"/reference/original_payload_manifest.json.txt"],newPayload=F[B+"/hosted/payload_manifest.json"],move=B+"/reference/partial_batch/controls/manifest.json";
 need(newPayload===oldPayload.replace('"path": "'+move+'"','"path": "'+move+'.txt"'),"payload.only.exact.repo.path.edit");
 const a=JSON.parse(newPayload),b=JSON.parse(oldPayload);
 need(a.schema===1&&a.entries.length===b.entries.length&&same(a.original_referenced_files,b.original_referenced_files),"payload.schema.inherited.refs");
 a.entries.forEach((x,n)=>{x={...x};const y={...b.entries[n]};delete x.path;delete y.path;need(same(x,y),"payload.literal.staging.pin."+n);});
 need(!a.entries.some(r=>r.staged_relative_path==="reference/native_control_review/input_manifest.json"),"review.only.record.not.native.staged");
 const tr=JSON.parse(F[P+"/archival_transport_manifest.json"]);
 need(tr.schema===1&&tr.entries.length===2&&tr.entries.every(r=>safe(r.path)&&exact(F[r.path],r)),"schema1.two.exact.root.relative.archives");
 need(mat.includes("control['selected_payload_manifest']")&&mat.includes("'reference/original_payload_manifest.json.txt'")&&mat.includes("if name=='hosted/payload_manifest.json'"),"materializer.selected.repo.original.stage");
 need(mat.includes("not W.exists() and not H.exists()")&&mat.includes("write_new(W/row['staged_relative_path'],b)")&&mat.includes("location_delta_only=True"),"materializer.fresh.exact.paths");
 const oldR=JSON.parse(V.old_references),newR=JSON.parse(F["docs/REFERENCE_DISPOSITIONS.json"]),added=newR.references.slice(oldR.references.length);
 need(same(newR.references.slice(0,oldR.references.length),oldR.references),"reference.all.old.rows.literal");
 need(added.length===61&&added.at(-1).id==="REF-DIRECT196-R120-MOVE-02","reference60.plus.archival.mapping");
 need(new Set(added.map(r=>r.source+"::"+r.initial_reference)).size===added.length&&added.every(r=>!oldR.references.some(o=>o.source===r.source&&o.initial_reference===r.initial_reference)),"reference.added.source.specific.unique.without.old.override");
 for(const r of added){
  const src=newRows[r.source]||oldRows[r.source],dst=newRows[r.resolved_path]||oldRows[r.resolved_path];
  need(!!src&&src.sha256===r.source_document_sha256&&src.git_blob===r.source_document_git_blob,"reference.source."+r.id);
  if(r.retained_git_blob)need(!!dst&&dst.git_blob===r.retained_git_blob&&dst.sha256===r.source_sha256&&dst.bytes===r.retained_bytes,"reference.retained."+r.id);
  else need(r.resolved_path===r.initial_reference||r.disposition==="historical_branch_identifier","reference.root.or.branch."+r.id);
  need(!["historical_output_not_committed","conditional_generated_output"].includes(r.disposition),"reference.no.waiver."+r.id);
 }
 const oldL=JSON.parse(V.old_language),newL=JSON.parse(F["docs/audit/documentation_language_exceptions.json"]),ex=newL.exceptions.at(-1),eng=F[B+"/input/repairs/289/README.en.md"];
 need(same(newL.exceptions.slice(0,oldL.exceptions.length),oldL.exceptions)&&same(newL.embedded_evidence,oldL.embedded_evidence)&&newL.exceptions.length===oldL.exceptions.length+1,"language.literal.original.exceptions");
 need(ex.path===B+"/input/repairs/289/README.md"&&ex.sha256===identity(V.old_readme).sha256&&ex.english_companion===B+"/input/repairs/289/README.en.md","language.checked.exact.companion");
 need(eng.split("\n").length===V.old_readme.split("\n").length&&!/[\u3400-\u9fff]/.test(eng)&&eng.includes("SOURCE_ONLY")&&eng.includes("failed elaboration evidence, not acceptance"),"language.english.status.preserved");
 need(policy.required_files[B+"/controls/run_pair.py"].git_blob===identity(V.engine).git_blob,"engine.literal.pinned");
 need(V.engine.includes("for index in range(2):")&&V.engine.includes("successful_proof_actions=8")&&V.engine.includes("wall=1200"),"engine.literal.eight.actions");
 need(V.engine.includes("key.startswith(('GIT_','GITHUB_','ACTIONS_'))")&&V.engine.includes("env.pop(key,None)"),"engine.native.child.credentials.scrub");
 const oldPolicy=JSON.parse(V.old_policy),oldSha=identity(V.old_policy).sha256,newSha=identity(policyRaw).sha256;
 need(oldSha===newSha,"H120-01.old.stage.policy.environment.compatible",{expected:oldSha,actual:newSha});
 const bad=Object.entries(oldPolicy.repository_files).filter(([n,r])=>n!=="hosted/activation_policy.json"&&changed[B+"/"+n]&&(!changed[B+"/"+n].after||changed[B+"/"+n].after.sha!==norm(r).git_blob)).map(([n,r])=>({path:B+"/"+n,expected:norm(r),actual:changed[B+"/"+n].after}));
 need(bad.length===0,"H120-01.old.stage.repository.paths.compatible",bad);
 if(oldSha!==newSha||bad.length)findings.push({id:"H120-01",observed_native_failure:false,initial_maintenance_affected:false,native_phase_blocked:true,old_policy_sha256:oldSha,workflow_policy_sha256:newSha,repository_mismatches:bad});
 return {schema:"p196.root120.controller-review.result.v1",status:"COMPLETE_SOURCE_REVIEW_WITH_NATIVE_ENTRY_BLOCKER",passed:checks.filter(c=>c.passed).length,failed:checks.filter(c=>!c.passed).length,checks,findings,declared_outputs:outputs,tree_count:Object.keys(T.trees).length,changed_paths:Object.keys(changed).length,python_maintenance:0,native:0,ref_actions:0};
}
