function peerRepair04(i, fingerprint) {
 const checks=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const C=(name,ok,details)=>checks.push({name,status:ok?"PASS":"FAIL",...(details?{details}:{})});
 const doc=k=>JSON.parse(i[k].body), pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 const count=(s,t)=>s.split(t).length-1;
 const target=s=>{const l=s.split("\n").find(x=>x.startsWith("TARGETS = json.loads("));return JSON.parse(JSON.parse(l.slice("TARGETS = json.loads(".length,-1)));};
 const commands=s=>s.split("\n").filter(x=>x.trimStart().startsWith("#"));
 const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 function replaceGroups(s,groups,reverse) {
  for(const g of (reverse?[...groups].reverse():groups)) {
   const a=reverse?g.new_text:g.old_text,b=reverse?g.old_text:g.new_text;
   if(count(s,a)!==g.occurrences)throw Error("Context count: "+g.label);
   s=s.split(a).join(b);
  } return s;
 }
 function jsonPatch(body,delta,reverse) {
  let v=JSON.parse(body);const at=p=>p.reduce((x,k)=>x[k],v);
  for(const o of (reverse?[...delta.operations].reverse():delta.operations)){
   if(!o.path.length)throw Error("Root metadata replacement");
   const p=at(o.path.slice(0,-1)),k=o.path.at(-1),a=reverse?"after":"before",b=reverse?"before":"after",exists=Object.hasOwn(p,k);
   if(exists!==o[a+"_exists"]||(exists&&!eq(p[k],o[a])))throw Error("Metadata preimage: "+o.path.join("."));
   if(o[b+"_exists"])p[k]=JSON.parse(JSON.stringify(o[b]));else delete p[k];
  }
  for(const o of delta.orders){
   const old=at(o.path),keys=reverse?o.before:o.after;
   if(Array.isArray(old)||!eq(Object.keys(old).sort(),[...keys].sort()))throw Error("Metadata keyset");
   const n=Object.fromEntries(keys.map(k=>[k,old[k]]));
   if(!o.path.length)v=n;else at(o.path.slice(0,-1))[o.path.at(-1)]=n;
  }return JSON.stringify(v,null,2)+"\n";
 }
 try {
  const delta=doc("delta"),templ=doc("template"),oldTempl=doc("old_template"),closure=doc("closure"),oldClosure=doc("old_closure");
  const install=doc("installation"),oldInstall=doc("old_installation"),sourcePeer=doc("source_peer"),oldPeer=doc("old_control_peer"),failure=doc("failure_record");
  const manifest=doc("manifest"),identities=doc("identities");
  const t=target(i.runner.body)[0],o=target(i.old_runner.body)[0];

  for(const k of ["runner","workflow","template","closure","installation","delta","source","audit","source_peer","old_runner","old_workflow","old_template","old_closure","old_installation","old_control_peer","failure_record","manifest","identities"])C("Complete whole input: "+k,pin(fingerprint(i[k].body),i[k].pin));
  C("Actual r3 source claim remains failed and spent",failure.run_id===52869282707&&failure.job_id===163670331699&&failure.head===delta.actual_failed_baseline.head&&failure.attempt===1&&!failure.admission&&failure.permanent_source_claim_spent);
  C("R3 genuine control authority binds exact predecessors",pin(oldPeer.runner,i.old_runner.pin)&&pin(oldPeer.workflow,i.old_workflow.pin)&&pin(oldPeer.template,i.old_template.pin));
  C("Only one TARGETS and two workflow groups",delta.executable.runner.groups.length===1&&delta.executable.workflow.groups.length===2);
  for(const k of ["runner","workflow"]){
   C(k+" full forward",replaceGroups(i["old_"+k].body,delta.executable[k].groups,false)===i[k].body);
   C(k+" full inverse",replaceGroups(i[k].body,delta.executable[k].groups,true)===i["old_"+k].body);
  }
  C("Entire runner outside TARGETS is byte-identical",i.runner.body.replace(/^TARGETS = .*$/m,"TARGETS=<current>")===i.old_runner.body.replace(/^TARGETS = .*$/m,"TARGETS=<current>"));
  C("Only three non-root metadata maps",delta.metadata_documents.length===3&&eq(delta.metadata_documents.map(x=>x.key),["template","closure","installation"])&&delta.metadata_documents.every(x=>x.delta.operations.every(o=>o.path.length>0)));
  for(const d of delta.metadata_documents){
   C(d.key+" metadata whole forward",jsonPatch(i["old_"+d.key].body,d.delta,false)===i[d.key].body);
   C(d.key+" metadata whole inverse",jsonPatch(i[d.key].body,d.delta,true)===i["old_"+d.key].body);
  }
  const allowed=new Set(["source_pin","source_git_sha1","source_review_blob","source_review_publication","source_review_path","source_review_origin","source_review_scope","source_origin_publication","source_origin_root","source_origin","audit_origin","source_status","audit_canonical_published_filename"]);
  const changed=[...new Set([...Object.keys(o),...Object.keys(t)])].filter(k=>!eq(o[k],t[k]));
  C("TARGETS differences are current source and custody fields only",changed.length===allowed.size&&changed.every(k=>allowed.has(k)),{fields:changed});
  C("Same sole module and unchanged declaration inventory",target(i.runner.body).length===1&&t.module===o.module&&eq(templ.target_order,[t.module])&&templ.maximum_new_targets===1&&t.public_theorem_declarations===2&&t.predicate_declarations===10&&t.literal_declarations===2);
  C("Current source/full audit exact target pins",eq(t.source_pin,[i.source.pin.bytes,i.source.pin.sha256])&&t.source_git_sha1===i.source.pin.git_blob_sha1&&eq(t.audit_pin,[i.audit.pin.bytes,i.audit.pin.sha256])&&t.audit_git_sha1===i.audit.pin.git_blob_sha1);
  C("Actual Root source peer binds current source and full audit",t.source_review_blob===i.source_peer.pin.git_blob_sha1&&pin(sourcePeer.source,i.source.pin)&&pin(sourcePeer.full_literal_audit,i.audit.pin)&&sourcePeer.current_comparisons===11&&sourcePeer.native_execution===0);
  C("Source/audit/peer actual published aliases whole-read",["source","audit","source_peer_origin"].every(k=>i[k].origin.commit==="db8a90a29bc9ad5d2415309142bfd15819270ffe"&&i[k].origin.blob_sha===i[k].pin.git_blob_sha1)&&i.source_peer_origin.body===i.source_peer.body);
  C("Source root labels equal the actual directory",t.source_origin_root==="research/checkpoints/lower-eight-immediate-endpoint-projection-repair04-source"&&templ.current_source_authority.source_root===t.source_origin_root&&install.source_authority.source_root===t.source_origin_root);
  C("Source/audit imports unchanged and physically exact",eq(imports(i.source.body),t.source_imports)&&eq(t.source_imports,o.source_imports)&&eq(imports(i.audit.body),t.audit_imports)&&eq(t.audit_imports,o.audit_imports));
  C("Nine source commands include five fixed markers and four queries",eq(commands(i.source.body),t.source_commands)&&eq(t.source_commands,o.source_commands)&&t.source_commands.length===9&&t.source_commands.filter(x=>x.startsWith("#eval IO.println ")).length===5&&t.source_queries.length===4);
  C("Four ordered audit outputs and full literal inventory unchanged",eq(commands(i.audit.body),t.audit_commands)&&eq(t.audit_queries,o.audit_queries)&&t.audit_queries.length===4&&eq(t.audit_commands,o.audit_commands)&&t.literal_declarations===2);
  const stages=s=>[...s.matchAll(/self\.stage\(base \+ "[^"]+", "leaf", "([^"]+)"/g)].map(x=>x[1]);
  C("All three native gates ordered and unchanged",eq(stages(i.runner.body),["compile","default_replay","full_literal_audit"])&&eq(stages(i.runner.body),stages(i.old_runner.body))&&i.runner.body.includes('"-DwarningAsError=true", "-DautoImplicit=false"'));
  C("Resource envelope unchanged",eq(templ.limits,oldTempl.limits)&&templ.limits.memory_bytes===8589934592&&templ.limits.cpu_count===1&&templ.limits.wall_seconds===600&&templ.runner_budget_seconds===750);
  C("Read-only workflow, serial gate and timeouts retained",i.workflow.body.includes("permissions:\n  contents: read")&&i.workflow.body.includes("group: p196-owner-native-verification-v1")&&i.workflow.body.includes("timeout-minutes: 14")&&i.workflow.body.includes("LEAN_NUM_THREADS: '1'"));
  C("Workflow binds fresh source-hash paths and current runner",count(i.workflow.body,t.source_pin[1])===2&&count(i.workflow.body,o.source_pin[1])===0&&count(i.workflow.body,i.runner.pin.sha256)===2);

  C("Provider manifest and identities unchanged",pin(closure.manifest,i.manifest.pin)&&pin(closure.identities,i.identities.pin)&&pin(oldPeer.manifest,i.manifest.pin)&&pin(oldClosure.manifest,i.manifest.pin)&&pin(oldClosure.identities,i.identities.pin));
  C("59 providers /63 identities /244 parts /126626576 bytes",manifest.objects.length===59&&identities.objects.length===63&&manifest.objects.reduce((s,x)=>s+x.parts.length,0)===244&&manifest.objects.reduce((s,x)=>s+x.expected_object.bytes,0)===126626576);
  C("Exact provider graph and protected standard imports retained",eq(closure.selected_providers,oldClosure.selected_providers)&&eq(closure.accepted_imports,oldClosure.accepted_imports)&&eq(closure.direct_imports,oldClosure.direct_imports)&&eq(closure.external,oldClosure.external)&&eq(templ.provider_restoration,oldTempl.provider_restoration));
  C("No provider compilation or replay enabled",templ.provider_restoration.accepted_modules===59&&templ.provider_restoration.provider_compile_count===0&&templ.provider_restoration.provider_replay_count===0&&closure.provider_compile===0&&closure.provider_replay===0);
  C("Current source hash keys both claim and ACT",templ.claim_path==="research/checkpoints/owner-native-verification/claims/"+t.source_pin[1]+".json"&&templ.activation_path===install.root+"/activations/"+t.source_pin[1]+".json"&&install.claim_path===templ.claim_path&&install.activation_path===templ.activation_path);
  C("Fresh authority remains disabled and null",templ.enabled===false&&["activation_id","approved_preparation_commit","current_control_review_pin","prior_accounting","owner_authorization","legacy_preflight","authority_delta_review","operative_ledger","source_consumption_record"].every(k=>templ[k]===null)&&Object.values(install.fresh_authority).every(x=>x===null));
  C("Authenticated owner transport and dedup remain byte-equivalent metadata",eq(templ.current_authority_transport,oldTempl.current_authority_transport)&&eq(templ.deduplication,oldTempl.deduplication)&&templ.expected_branch==="main"&&i.runner.body.includes('"task" not in activation')&&i.runner.body.includes("Automatic reruns are not authorized"));
  const files=install.operative_files,bySuffix=s=>files.find(x=>x.path.endsWith(s));
  C("Physical executable/template/closure pins exact",pin(bySuffix("/HOSTED_RUNNER.py"),i.runner.pin)&&pin(files.find(x=>x.path===install.workflow_path),i.workflow.pin)&&pin(bySuffix("/ACTIVATION.TEMPLATE.json"),i.template.pin)&&pin(bySuffix("/PROVIDER_CLOSURE.json"),i.closure.pin));
  C("Physical source/full audit/source peer pins exact",pin(bySuffix("/source/"+t.module+".lean.txt"),i.source.pin)&&pin(bySuffix("/source/"+t.module+"Audit.lean.txt"),i.audit.pin)&&pin(bySuffix("/CURRENT_SOURCE_REVIEW.json"),i.source_peer.pin));
  C("Mandatory standard-library alias retained",bySuffix("/STANDARD_LIBRARY_PINS.json").git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"&&eq(bySuffix("/STANDARD_LIBRARY_PINS.json"),oldInstall.operative_files.find(x=>x.path.endsWith("/STANDARD_LIBRARY_PINS.json"))));
  C("All original/r1/r2 failure records retained",["original_failure_preservation","repair01_failure_preservation","repair02_failure_preservation"].every(k=>eq(templ[k],oldTempl[k])&&eq(install[k],oldInstall[k])));
  const f=templ.repair03_failure_preservation;
  C("R3 failure binds spent claim and original whole charge",f.head===failure.head&&f.run_id===failure.run_id&&f.job_id===failure.job_id&&pin(f.failure_record.pin,i.failure_record.pin)&&pin(f.consumed_claim,failure.claim)&&f.whole_charge_seconds===failure.whole_runner_seconds&&f.whole_charge_already_counted_once&&f.claim_permanently_consumed&&!f.refunded);
  C("R3 truncated diagnostic qualification is preserved",failure.excerpt.excerpt_truncated===true&&f.observer_excerpt.excerpt_truncated===true&&f.complete_compiler_log_read_here===false&&f.unique_diagnostic_claim===false&&f.original_compile_log_metadata.bytes===4788621);
  const ns=s=>BigInt(s.split(".")[0])*1000000000n+BigInt((s.split(".")[1]||"").padEnd(9,"0")),costs=templ.retained_current_target_whole_costs;
  C("Four whole charges add once to 811.977386462 seconds",["original_timeout","repair01_failed_closed_certificate","repair02_failed_universal_decidable","repair03_failed_fin_projection"].reduce((v,k)=>v+ns(costs[k]),0n)===ns(costs.known_module_attempts_total)&&costs.known_module_attempts_total==="811.977386462"&&costs.already_charged_once&&costs.compile_included_not_added&&costs.new_charge==="0");
  C("Historical lower bound is not fresh authority or exact all-time cost",templ.latest_complete_ledger_observation.whole_ledger_read_here===false&&templ.operative_ledger===null&&templ.latest_complete_ledger_observation.all_time_exact===null);
  C("Current metadata source authority and reviewer routing agree",eq(templ.current_source_authority,install.source_authority)&&pin(closure.source,i.source.pin)&&pin(closure.source_peer,i.source_peer.pin)&&templ.current_source_authority.current_control_reviewer_required.includes("Uniform952")&&install.current_control_review_alias.required_from.includes("Uniform"));
 }catch(e){C("Independent checker exception",false,{error:String(e)});}
 return {schema:"p196-independent-lower8-repair04-control-comparisons-v1",comparisons:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL"),checks,native_executions:0,provider_executions:0,old_suites_repeated:0,author_suites_repeated:0};
}
