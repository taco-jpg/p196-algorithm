(function validateNative648(S, inputs, H) {
 const checks=[],add=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), p=S.plan, core=JSON.parse(S.texts["core679.json"]), oldcore=JSON.parse(inputs.core678), closure=JSON.parse(S.texts["accepted346_closure.json"]), provider=inputs.consumer;
 const coreBy=new Map(core.pairs.map((r,i)=>[r.module,{r,ordinal:i+1}]));
 add("core679-count",core.accepted_count===679&&core.pairs.length===679&&coreBy.size===679);
 oldcore.pairs.forEach((r,i)=>add("old678-position-"+(i+1),eq(core.pairs[i],r)));
 add("corrected-core-hash",H.id(S.texts["core679.json"]).git_blob==="c8f02fe09d1c24187fed3a2ba1a1fb0178415563");
 add("sole-frozen-base",p.base_authority.commit==="6bc2ce7b5c199491f10a2e7b35ae25721c3e9828"&&p.base_authority.tree==="3b89263cbda12a681ed9d6fc76bd2f085b5c7a37");
 add("current679-source-only",p.accepted_catalog_unchanged===679&&!p.acceptance.recompile_accepted&&!p.acceptance.replay_accepted&&!p.acceptance.automatic_catalog_append);
 const rows=S.catalog.providers.original647, seen=new Set();
 add("exact346-count",rows.length===346&&closure.pairs.length===346&&p.authority.accepted_pairs===346);
 let proof=0;
 rows.forEach((r,i)=>{
  const a=coreBy.get(r.module), c=closure.pairs[i];
  add("tuple-module-"+i,!!a&&r.module===c.module&&!seen.has(r.module));
  for(const k of ["source_sha256","object_sha256","imports"])add("tuple-"+k+"-"+i,a&&eq(r[k],a.r[k])&&eq(r[k],c[k]));
  add("ordinal-"+i,a&&r.ordinal===a.ordinal&&r.ordinal===c.ordinal);
  add("dependency-order-"+i,r.imports.filter(m=>m.startsWith("P196.")).every(m=>seen.has(m)));
  for(const kind of ["source","object"]){const m=r[kind],suffix=kind==="source"?".lean":".olean";
   add("member-"+kind+"-"+i,m.relative===r.module.replaceAll(".","/")+suffix&&m.sha256===r[kind+"_sha256"]&&Number.isInteger(m.bytes)&&m.bytes>0&&m.mode==="0444");
   add("unobserved-"+kind+"-"+i,m.archive_suffix==="p196_native647_middle_fifteen/lean/"+m.relative&&m.full_archive_member===null&&m.crc32===null&&m.archive_mode===null);
   proof+=m.bytes;
  }
  seen.add(r.module);
 });
 add("proof-byte-total",proof===277097924&&p.provider_catalog.selected_bytes===proof);
 add("exact-original647-provider",eq(Object.keys(S.catalog.providers),["original647"])&&eq(p.providers.map(x=>x.id),["original647"]));
 add("consumer-receipt-entire",eq(p.providers[0].receipt_expected,provider.receipt_expected));
 add("consumer-runtime-entire",eq(p.providers[0].runtime_archive,provider.runtime_archive));
 add("consumer-zero-counters",eq(p.providers[0].zero_counters,provider.zero_counters));
 add("runtime-bytes-and-body-count",provider.receipt_expected.selected_bytes===837514502&&provider.receipt_expected.opened_archive_member_bodies===693);
 add("single-artifact-original647",provider.receipt_expected.artifact_id===17983022349&&provider.receipt_expected.expected_zip_bytes===1193891973);
 const prior=new Set(),reachable=new Set(),visit=m=>{if(!m.startsWith("P196.")||reachable.has(m))return;const a=coreBy.get(m);if(!a){add("missing-import-"+m,false);return;}reachable.add(m);a.r.imports.forEach(visit);};
 let sourceB=0,bodies=0,audits=0;
 p.targets.forEach((t,i)=>{
  add("target-position-"+i,t.position===i+1&&t.previous_native647_position===i+2);
  add("target-not-accepted-"+i,!coreBy.has(t.module)&&!prior.has(t.module));
  t.direct_imports.filter(m=>m.startsWith("P196.")&&!prior.has(m)).forEach(visit);
  const r=S.r[t.source_file];add("source-identity-"+i,r&&r.git_blob===t.source_git_blob&&r.sha256===t.source_sha256&&r.bytes===t.source_bytes);
  add("source-guards-"+i,t.autoImplicit_false===true&&t.max_heartbeats==="4000000");
  const old=inputs.oldplan.targets[i+1];
  add("literal-target-interfaces-"+i,eq(t.direct_imports,old.direct_imports)&&eq(t.expected_audits,old.expected_audits)&&t.theorem_body_count===old.theorem_body_count);
  add("only-first-source-successor-"+i,i===0?t.source_git_blob==="9fc5e5f701ab5b943978586985714e75edf20dae":t.source_git_blob===old.source_git_blob);
  const rp=S.r[t.source_review.path];add("complete-source-peer-"+i,rp&&rp.git_blob===t.source_review.git_blob&&rp.sha256===t.source_review.sha256);
  const ab=S.audit.bindings.filter(a=>a.position===i+1);add("audit-order-"+i,eq(ab.map(a=>a.global_name),t.expected_audits));
  for(const a of ab)add("audit-public-source-"+i+"-"+a.global_name,a.public===true&&a.module===t.module&&a.source_identity.git_blob===t.source_git_blob);
  prior.add(t.module);sourceB+=t.source_bytes;bodies+=t.theorem_body_count;audits+=t.expected_audits.length;
 });
 add("fixed46-scope",p.targets.length===46&&bodies===498&&audits===299&&sourceB===1152480);
 add("minimal-recursive-closure",eq([...reachable].sort(),[...seen].sort()));
 add("guards-literal",eq(p.resources,inputs.oldplan.resources));
 add("builder-literal",p.builder.git_blob===inputs.oldplan.builder.git_blob&&p.builder.sha256===inputs.oldplan.builder.sha256&&p.builder.invocation_count===46);
 for(const f of S.functions){add("function-identity-"+f.path+"-"+f.name,eq(f.before,H.id(f.before_text))&&eq(f.after,H.id(f.after_text)));if(!f.changed)add("literal-body-"+f.path+"-"+f.name,f.before_text===f.after_text);}
 add("29-functions-seven-changed",S.functions.length===29&&S.functions.filter(f=>f.changed).length===7);
 add("strict-success-verifier-literal",S.functions.find(f=>f.name==="verify_success").changed===false);
 for(const d of S.python_delta)add("whole-code-inverse-"+d.path,d.whole_forward_exact&&d.whole_inverse_exact);
 const h=S.texts["run_new_targets.py"],r=S.texts["restore_runtime36.py"],v=S.texts["validate_static.py"];
 for(const [name,token]of Object.entries({archive_bound:"<= 1193891973",disk_bound:">= 2098515339",staged_count:"len(actual_staged) == 692",completed_count:'report["builder_call_attempts"] == 46',pass_status:"PASS_46_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING",core:"== 679",closure:"== 346",audits:"== 299"}))add("harness-current-"+name,h.includes(token));
 for(const old of ["1177848081","2079386715","len(actual_staged) == 690","PASS_47_NEW_TARGET","original646","copy646"])add("harness-old-parameter-absent-"+old,!h.includes(old));
 add("runtime-current-artifact",r.includes('rec["transport_artifact_id"] = 17983022349')&&!r.includes("17979357904"));
 for(const t of [h,r])add("plan-pin-"+H.id(t).git_blob,t.includes('PLAN_SHA = "'+H.id(S.texts["target_plan.json"]).sha256+'"'));
 add("core-pin",h.includes('CORE_SHA = "'+H.id(S.texts["core679.json"]).sha256+'"'));
 add("preflight-provider",v.includes('["original647"]')&&!v.includes("original646"));
 add("source-and-catalog-pins",p.provider_catalog.sha256===H.id(S.texts["provider_catalog.json"]).sha256&&p.audit_name_authority.sha256===H.id(S.texts["audits/native648_qualification_table.json"]).sha256);
 for(const f of S.provider_input_manifest.files)add("provider-input-"+f.path,eq({bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob},H.id(inputs.provider_files[f.path])));
 add("same71-workflow-subtree",S.inherited_gate.actual_base_github==="60bc2b9aa698e41171e916fc1798d62a20209b2f"&&S.inherited_gate.effects.length===71&&S.inherited_gate.effects.every(x=>!x.new_branch_matches&&!x.broad_push&&x.literal_only));
 const tree=new Map(inputs.predecessor_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 for(const [path,a]of Object.entries(S.o)){const b=tree.get(path);add("old-actual-blob-"+path,b&&b.sha===a.git_blob&&b.size===a.bytes&&b.mode==="100644");}
 add("old-tree-exact797",tree.size===797&&Object.keys(S.o).length===797);
 return {schema:"p196-native648-author-primary-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),rows:checks,execution:{Python:0,Lean:0,checker:0,provider:0,original_endpoint:0,ref:0},provider_independent_peer_pending:p.providers[0].peer.status.startsWith("PENDING")};
})
