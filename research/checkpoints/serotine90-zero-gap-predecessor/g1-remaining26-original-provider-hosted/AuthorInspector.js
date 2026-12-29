function compare(x) {
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), checks=[];
  const add=(id,pass,detail)=>checks.push({id,pass:Boolean(pass),detail});
  const fields=(p)=>({bytes:p.bytes,git_blob:p.git_blob,sha256:p.sha256});
  function inverse(s,patches){for(const p of patches.slice().reverse())for(let i=p.positions_before.length-1;i>=0;i--){const pos=p.positions_before[i]+i*(p.to.length-p.from.length);if(s.slice(pos,pos+p.to.length)!==p.to)throw Error("inverse "+p.id);s=s.slice(0,pos)+p.from+s.slice(pos+p.to.length);}return s;}
  function functions(s){const lines=s.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=lines[i].match(/^([ \t]*)def ([A-Za-z_]\w*)\(/);if(!m||m[2]==="main")continue;let j=i+1;for(;j<lines.length;j++){if(!lines[j].trim())continue;const n=lines[j].match(/^[ \t]*/)[0].length;if(n<=m[1].length)break;}out[m[2]]=lines.slice(i,j).join("\n").trimEnd();}return out;}
  const b=x.baseline_manifest,m=x.manifest,a=x.adoption,ft=x.frozen_targets.targets,fp=x.frozen_providers.providers;
  add("baseline_runner_full_pin",x.baseline_runner_identity.git_blob==="111d4971641b457e78d705615296e0b814d683f5",x.baseline_runner_identity);
  add("exact20_runner_patch_inverse",inverse(x.runner,x.runner_patches)===x.baseline_runner&&x.runner_patches.length===20,{patch_groups:x.runner_patches.length});
  add("exact6_workflow_patch_inverse",inverse(x.workflow,x.workflow_patches)===x.baseline_workflow&&x.workflow_patches.length===6,{groups:x.workflow_patches.length,occurrences:x.workflow_patches.reduce((n,p)=>n+p.count,0)});
  const oldFunctions=functions(x.baseline_runner),newFunctions=functions(x.runner);
  add("all16_helper_bodies_literal",eq(oldFunctions,newFunctions)&&Object.keys(oldFunctions).length===16,{names:Object.keys(oldFunctions)});
  const marker="        for ordinal, target in enumerate(targets):";
  const oldSuffix=x.baseline_runner.slice(x.baseline_runner.indexOf(marker));
  const newSuffix=x.runner.slice(x.runner.indexOf(marker)).replaceAll("remaining26","remaining31").replaceAll("Remaining26","Remaining31").replaceAll("REMAINING26","REMAINING31");
  add("complete_native_loop_and_finally_unchanged_except_labels",x.baseline_runner.includes(marker)&&x.runner.includes(marker)&&oldSuffix===newSuffix,{native_command_edits:0});
  add("original_driver_exporter_runtime_donors_limits_axioms_literal",["driver","donor","donors","checker","runtime_pins","limits","allowed_axioms","platform","toolchain","lean_version_exact","failure_policy"].every(k=>eq(b[k],m[k]))&&m.driver.identity.git_blob==="fc6315a812dd8905164073197ae289cf51a753ba"&&x.exporter_identity.git_blob==="504e92d4be17cc2ec26d10fe358d12a8416e7c8b",{limits:m.limits});
  add("all_original127_primary_and7_supplemental_literal",eq(m.providers,b.providers)&&eq(m.supplemental_providers.slice(0,7),b.supplemental_providers),{original134:134});
  add("five_new_supplemental_rows_literal_original_adoption",eq(m.supplemental_providers.slice(7),a.accepted),{new:5});
  add("all139_unique_accepted",m.providers.length===127&&m.supplemental_providers.length===12&&new Set([...m.providers,...m.supplemental_providers].map(p=>p.module)).size===139,{providers:139});
  add("original134_frozen_provider_rows_literal",eq(fp.slice(0,134),x.old_frozen_providers.providers),{rows:134});
  add("five_original_three_gate_receipts",a.accepted.length===5&&a.accepted.every((p,i)=>p.module===b.targets[i].module&&eq(fields(p.source),fields(b.targets[i].source))&&eq(fields(p.audit),fields(b.targets[i].audit))&&p.accepted_receipt.status==="PASS"&&eq(p.accepted_receipt.stages.map(s=>s.stage),["compile","official-replay","imported-full-audit"])&&p.accepted_receipt.stages.every(s=>s.returncode===0)&&eq(p.accepted_receipt.object.identity,p.object)&&eq(p.accepted_receipt.source.identity,p.source)&&eq(p.accepted_receipt.audit.identity,p.audit)),{gates:15,endpoints:a.accepted.reduce((n,p)=>n+p.axiom_endpoints.length,0)});
  add("whole_five_original_receipt_texts_exact",a.accepted.every(p=>eq(JSON.parse(x.new_receipt_texts[p.receipt.git_blob]),p.accepted_receipt)&&eq(fields(x.text_identities[p.receipt.git_blob]),fields(p.receipt))),{texts:5});
  add("whole_five_encoded_wires_exact_without_decode",a.accepted.every(p=>eq(fields(x.text_identities[p.transport.git_blob]),fields(p.transport))),{encoded_texts:5,raw_decodes:0});
  add("original_failure_is_only_compile480e",a.failed.status==="FAILED_OR_INTERRUPTED"&&a.failed.source.identity.git_blob==="480e72c2b1c668d02faf4343eda759f432bb848f"&&a.failed.stages.length===1&&a.failed.stages[0].stage==="compile"&&a.failed.stages[0].returncode!==0,{original_native_calls:a.original_native_calls});
  add("remaining26_and59_endpoints",m.targets.length===26&&m.targets.reduce((n,t)=>n+t.axiom_endpoints.length,0)===59,{gates:78});
  add("accepted5_excluded_from_all_targets",a.accepted.every(p=>!m.targets.some(t=>t.module===p.module)),{excluded:5});
  add("only_first_source_selection_changed",m.targets.every((t,i)=>t.module===b.targets[i+5].module&&eq(t.audit,b.targets[i+5].audit)&&(i===0?t.source.git_blob==="5d9ae882f63c26118af1b2f598e1294c1744dea2":eq(t.source,b.targets[i+5].source))),{changed_sources:1,unchanged_source_audit_pairs:25,all26_audits_unchanged:true});
  add("first_repair_peer_and_full_original_peer_retained",m.targets[0].source_peer==="30abf718439da79d728cd91973515686a6434527"&&m.targets[0].original_full_source_peer===b.targets[5].source_peer&&eq(m.targets[0].original_source,b.targets[5].source),{selected_source:m.targets[0].source.git_blob});
  add("original25_unentered_pairs_exact",a.unentered.length===25&&a.unentered.every((p,i)=>p.module===m.targets[i+1].module&&eq(p.source,m.targets[i+1].source)&&eq(p.audit,m.targets[i+1].audit)&&p.native_calls===0),{unentered:25});
  add("all52_selected_source_audit_whole_identities",m.targets.every(t=>["source","audit"].every(k=>eq(fields(x.text_identities[t[k].git_blob]),fields(t[k])))),{files:52});
  const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
  add("all_target_import_headers_literal",m.targets.every(t=>eq(imports(x.source_bodies[t.source.git_blob]),t.imports)&&eq(imports(x.audit_bodies[t.audit.git_blob]),[t.module])),{modules:26});
  const accepted=new Set([...m.providers,...m.supplemental_providers].map(p=>p.module)),available=new Set(accepted),graph={};
  for(const p of [...m.providers,...m.supplemental_providers])graph[p.module]=p.imports;
  let topo=true,bindings=true;
  for(let i=0;i<m.targets.length;i++){const t=m.targets[i],f=ft[i];topo&&=!available.has(t.module)&&t.imports.every(n=>available.has(n)||["Std","Lean"].includes(n));bindings&&=f.ordinal===i+1&&f.module===t.module&&f.source===t.source.git_blob&&f.audit===t.audit.git_blob&&f.peer===t.source_peer&&eq(f.endpoints,t.axiom_endpoints)&&eq([...f.requires_pending,...f.requires_accepted,...f.standard_imports].sort(),t.imports.slice().sort());available.add(t.module);graph[t.module]=t.imports;}
  const reach=new Set(),missing=[];function visit(n){if(reach.has(n))return;reach.add(n);for(const d of graph[n]){if(graph[d])visit(d);else if(!["Std","Lean"].includes(d))missing.push(d);}}
  visit(m.targets[m.targets.length-1].module);
  add("complete165_topological_closure",topo&&reach.size===165&&missing.length===0&&available.size===165,{reachable:reach.size,missing});
  add("all_frozen_target_bindings_and_import_partition",bindings,{targets:26});
  add("all139_frozen_provider_identities",fp.length===139&&[...m.providers,...m.supplemental_providers].every(p=>{const f=fp.find(q=>q.module===p.module);return f&&["source","object","audit","trace"].every(k=>f[k]==null?p[k]===undefined:eq(fields(f[k]),fields(p[k])))&&(eq(p.imports,f.imports)||(f.object_route.kind==="PUBLISHED_GZIP_BASE64_OBJECT"&&eq(f.imports,[])&&eq(p.imports,["Std"])));}),{providers:139});
  const expected=[],map=new Map();for(const[p,label]of x.required_inputs){const key=p.git_blob;let e=map.get(key);if(e)e.labels.push(label);else{e={...fields(p),labels:[label],path:key+".txt"};map.set(key,e);expected.push(e);}}
  add("exact272_cache_entries273_roles",eq(x.cache,{schema:"p196.g1-twenty-six-original-provider-cache.v1",entries:expected})&&expected.length===272&&x.required_inputs.length===273,{entries:expected.length,roles:x.required_inputs.length});
  add("cache_delta257_reused15_new",x.cache_delta.retained===257&&x.cache_delta.added.length===15&&x.cache_delta.removed.length===5,{added:x.cache_delta.added.map(e=>e.git_blob)});
  add("all15_new_cache_texts_whole_authenticated",x.cache_delta.added.every(e=>eq(fields(x.text_identities[e.git_blob]),fields(e))),{new:15,raw_decode:false});
  add("old481ca_failure_dc802_pass_and480e_failure_distinct",m.continuation.prior_continuation.qualification.includes("481ca")&&m.continuation.qualification.includes("accepteddc802")&&m.continuation.qualification.includes("480e")&&x.journal.original_run.failed.source.identity.git_blob==="480e72c2b1c668d02faf4343eda759f432bb848f",{unknown_42088:x.journal.unknown_42088});
  add("unknown42088_remains_excluded",x.journal.unknown_42088==="OUTSIDE_SELECTION_UNKNOWN_NOT_RETRIED"&&m.preparation.unknown_42088==="OUTSIDE_SELECTION_UNKNOWN_NOT_RETRIED",{automatic_retries:0});
  add("five_promoted_original_objects_have_no_rebuild_replay",m.supplemental_providers.slice(7).every(p=>p.restoration==="original-hosted-gzip-base64")&&x.runner.includes('elif provider["restoration"] == "original-hosted-gzip-base64":'),{restoration_branch_unchanged:true});
  add("workflow_same_auth_donors_budget_exporter",x.workflow.includes("timeout-minutes: 60")&&x.workflow.includes('artifact-ids: "18135378743"')&&x.workflow.includes('artifact-ids: "18135317730"')&&x.workflow.includes("504e92d4be17cc2ec26d10fe358d12a8416e7c8b")&&x.workflow.includes("persist-credentials: false"),{no_additional_original_run_artifact_download:true});
  add("metadata_counts_match_actual_roster",m.scope_counts.accepted===139&&m.scope_counts.new_modules===26&&m.scope_counts.endpoints===59&&m.scope_counts.new_native_gates===78,{native_gate_caps_unchanged:true});
  return {schema:"p196.g1-remaining26-author-comparison.v1",checks,passed:checks.filter(c=>c.pass).length,total:checks.length,native_calls:0,python_parser_calls:0,raw_archive_downloads:0,raw_archive_extractions:0,gzip_transport_decodes:0,ref_mutations:0};
}
