function verifyCompletion29(d,sha256){
const fs=d.files,closure=d.closure,pp="research/checkpoints/ffba-left-tail-verified52/",cp=pp+"completion29-hosted-20261224/",sp=pp+"completion29-source-20261224/",ip=pp+"accepted426-intake-controls-20261224/";
const checks=[];function ok(name,value,detail){checks.push({name,passed:!!value,...(detail===undefined?{}:{detail})});if(!value)throw Object.assign(new Error(name),{checks});}
const byte=s=>unescape(encodeURIComponent(s)).length,J=p=>JSON.parse(fs[p].content);
const stable=o=>Array.isArray(o)?"["+o.map(stable).join(",")+"]":o&&typeof o==="object"?"{"+Object.keys(o).sort().map(k=>JSON.stringify(k)+":"+stable(o[k])).join(",")+"}":JSON.stringify(o);
const eq=(a,b)=>stable(a)===stable(b);
const cm=J(cp+"control_manifest.json"),manifest=J(sp+"manifest.json"),registry=J(sp+"registry.json").Completion29,aggregate=J(cp+"source_interface_review.json"),core=J(ip+"accepted426_core.json"),binding=J(cp+"source_tree_binding.json"),old=J(cp+"history/original_source_tree_binding.json");
const tree=new Map(closure.map(r=>[r.path,r])),pins=new Map(cm.files.map(r=>[r.path,r]));
ok("actual candidate commit/tree/sole source parent",d.commit.sha==="f84f2ba4003fb4dc0bbfaf98729d0d5a4c5df165"&&d.commit.tree.sha==="0e2b1f44a73e0d919c700b1ce4cf34dbffb89158"&&eq(d.commit.parents.map(r=>r.sha),["8c8604051a1a44181c3cfbb11b3bf114b6847ed4"]));
ok("925 unique regular text paths /912 execution pins",closure.length===925&&tree.size===925&&closure.every(r=>r.mode==="100644"&&!/\.(olean|ilean|o|a|so|zip|gz)$/.test(r.path))&&cm.files.length===912&&pins.size===912);
ok("256 source /647 intake /21 control or workflow /1 downloader",closure.filter(r=>r.path.startsWith(sp)).length===256&&closure.filter(r=>r.path.startsWith(ip)).length===647&&closure.filter(r=>r.path.startsWith(cp)||r.path===".github/workflows/ffba-completion29.yml").length===21&&closure.filter(r=>r.path.endsWith("/accepted222-artifact-inventory-preparation-20261224/inventory.py")).length===1);
for(const r of cm.files){const t=tree.get(r.path);ok("execution tree pin "+r.path,!!t&&t.bytes===r.bytes&&t.expected_sha256===r.sha256);}
for(const [path,r]of Object.entries(fs)){const t=tree.get(path);ok("fresh text bytes "+path,!!t&&t.git_blob_sha===r.git_blob_sha&&t.bytes===byte(r.content)&&r.utf8_bytes===byte(r.content)&&r.sha256===sha256(r.content)&&(!pins.has(path)||pins.get(path).sha256===r.sha256));}
ok("fresh read coverage",Object.keys(fs).length===399);
ok("intake prepared manifest count",d.intakeIndex.files.length===647);
for(const r of d.intakeIndex.files){const p=ip+r.relative_path,t=tree.get(p),pin=pins.get(p);ok("all647 current Git/index bindings "+r.relative_path,!!t&&!!pin&&t.git_blob_sha===r.git_blob_sha&&t.bytes===r.bytes&&pin.sha256===r.sha256&&pin.bytes===r.bytes);}
const inverse=JSON.parse(JSON.stringify(binding));for(const k of ["original_binding_sha256","original_binding_git_blob","binding_interface_revision","transport_note"])delete inverse[k];
inverse.actual_tree_file_readbacks=inverse.actual_tree_file_readbacks.map(r=>{const q={...r};q.path=q.relative_path;delete q.relative_path;delete q.source_sha256;delete q.git_blob_sha;return q;});
ok("binding alias inverse object exact",eq(inverse,old));
ok("binding inverse original byte serialization exact",JSON.stringify(inverse,null,2)+"\n"===fs[cp+"history/original_source_tree_binding.json"].content);
ok("b704 original sha exact",sha256(fs[cp+"history/original_source_tree_binding.json"].content)==="b704f35d6ac6bf00ec2702494a1e8ef0e2016025959a4e39dfec9886e86d3fef");
ok("source binding exact scope/count/pending",binding.frozen_file_count===256&&binding.frozen_utf8_bytes===2284072&&binding.accepted_pairs===426&&binding.new_module_count===27&&binding.new_endpoint_audit_count===52&&binding.new_registry_roots===3&&binding.accepted_direct_dependencies===12&&binding.all_selected_proof_checks==="PENDING"&&binding.compiler_calls===0&&binding.checker_calls===0&&binding.intake_calls===0&&binding.numeric_queries===0&&binding.accepted_proof_reruns===0);
for(const r of binding.actual_tree_file_readbacks){const p=sp+r.relative_path,t=tree.get(p),f=fs[p];ok("all256 source aliases and full bytes "+r.relative_path,r.path===p&&r.exact===true&&r.git_blob===r.git_blob_sha&&r.git_blob_sha===t.git_blob_sha&&r.source_sha256===r.sha256&&r.sha256===f.sha256&&r.utf8_bytes===f.utf8_bytes);}
const inventory=J(sp+"inventory.json");ok("source inventory255 plus self",Object.keys(inventory.files).length===255);
for(const [p,r]of Object.entries(inventory.files)){const f=fs[sp+p];ok("source inventory "+p,!!f&&f.sha256===r.sha256&&f.utf8_bytes===r.utf8_bytes);}
const txt=fs[cp+"completion29_runner.py"].content;
const literal=name=>{const l=txt.split("\n").find(x=>x.startsWith(name+" = json.loads("));if(!l)throw Error(name);return JSON.parse(JSON.parse(l.slice((name+" = json.loads(").length,-1)));};
ok("exact complete target rows embedded",eq(literal("REVIEWED_TARGET_ROWS"),manifest.targets));
ok("full current scope triply bound",eq(literal("TARGET_SCOPE"),manifest.scope)&&eq(manifest.scope,aggregate.scope));
ok("full current accepted context triply bound",eq(literal("ACCEPTED_CONTEXT"),manifest.accepted_context)&&eq(manifest.accepted_context,aggregate.accepted_context));
ok("core426 identical across source/intake",fs[sp+"accepted426_core.json"].content===fs[ip+"accepted426_core.json"].content&&core.pairs.length===426);
const prior=J(sp+"context/accepted417_core.json").pairs,expected=J(sp+"context/original28_accepted426_expected_pairs.json");
ok("exact ordered prior417 /Root expected426 tuples",eq(core.pairs.slice(0,417),prior)&&eq(core.pairs,expected));
const accepted=new Map(core.pairs.map(r=>[r.module,r])),rows=manifest.targets,selected=new Set(rows.map(r=>r.module)),known=new Set(accepted.keys()),direct=new Set(),endpoints=[];
ok("426 distinct accepted /27 disjoint selected /453 total",accepted.size===426&&rows.length===27&&selected.size===27&&rows.every(r=>!accepted.has(r.module))&&manifest.accepted_count===426&&manifest.total_module_count===453&&manifest.endpoint_audit_count===52);
for(const r of rows){
 const p=sp+r.source_path,f=fs[p],imports=f.content.split("\n").filter(l=>/^import\s/.test(l)).flatMap(l=>l.replace(/^import\s+/,"").trim().split(/\s+/));
 ok("selected exact text/import/topology "+r.module,!!f&&f.sha256===r.source_sha256&&f.utf8_bytes===r.source_utf8_bytes&&r.target_source_path===r.module.replace(/\./g,"/")+".lean"&&r.source_path==="source_text/"+r.target_source_path+".txt"&&eq(imports,r.imports)&&imports.every(i=>known.has(i))&&!/^\s*(axiom|unsafe\s+def|partial\s+def)\b/m.test(f.content));
 for(const i of imports)if(accepted.has(i))direct.add(i);
 known.add(r.module);endpoints.push(...r.endpoints);
}
ok("full registry modules/endpoints/ownership exact",eq(registry.modules,rows.map(r=>r.module))&&eq(registry.endpoints,endpoints)&&endpoints.length===52&&new Set(endpoints).size===52&&rows.every(r=>r.endpoints.every(e=>registry.endpoint_modules[e]===r.module))&&Object.keys(registry.endpoint_modules).length===52);
const header=J(sp+"endpoint_statements.json");
ok("52 endpoint statement records",header.endpoint_count===52&&header.endpoints.length===52);
for(const e of header.endpoints){const r=rows.find(x=>x.module===e.module),f=fs[sp+r.source_path];ok("verbatim exact endpoint header "+e.endpoint,r.endpoints.includes(e.endpoint)&&e.source_sha256===r.source_sha256&&sha256(e.verbatim_header)===e.header_sha256&&f.content.includes(e.verbatim_header));}
ok("12 exact direct accepted tuples",direct.size===12&&manifest.accepted_direct_dependencies.length===12&&manifest.accepted_direct_dependencies.every(r=>direct.has(r.module)&&eq(accepted.get(r.module),r))&&eq(manifest.accepted_direct_dependencies,aggregate.accepted_direct_dependencies));
const importedNew=new Set(rows.flatMap(r=>r.imports).filter(i=>selected.has(i))),roots=rows.map(r=>r.module).filter(m=>!importedNew.has(m));
ok("three exact registry roots",eq(roots,["P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneTerminal","P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineFourteenPhysical","P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion"]));
ok("aggregate full target projection exact",eq(rows.map(r=>({module:r.module,source_sha256:r.source_sha256,source_utf8_bytes:r.source_utf8_bytes,imports:r.imports,endpoints:r.endpoints,scope:r.provenance.scope})),aggregate.source_bindings));
for(const r of manifest.independent_reviews){const f=fs[sp+r.path];ok("adopted exact review "+r.path,!!f&&f.sha256===r.sha256&&f.utf8_bytes===r.utf8_bytes);}
for(const r of aggregate.module_review_coverage){const t=rows.find(x=>x.module===r.module);ok("full current source review coverage "+r.module,!!t&&r.source_sha256===t.source_sha256&&r.reviews.length>0&&r.reviews.every(v=>fs[sp+v.path].sha256===v.sha256));}
ok("review coverage all27",aggregate.module_review_coverage.length===27&&new Set(aggregate.module_review_coverage.map(r=>r.module)).size===27);
const receipts=J(ip+"original_acceptance/original_full_receipts.json");
for(const r of receipts)ok("original receipt raw bytes "+r.path,sha256(r.raw)===r.sha256&&eq(JSON.parse(r.raw),r.json));
const gate=receipts.find(r=>r.path==="new_target_gate/receipt.json"),passes=gate.json.targets.filter(r=>r.status==="PASSED"),fails=gate.json.failed_modules,blocked=gate.json.blocked_modules;
ok("original failed whole gate /9 passes18 audits /417 reuse",gate.sha256==="5815748d5b993e27c7adde5eb7d1d8184df7f61c49a7ee98743dc9ced9775810"&&gate.json.status==="FAILED_INDIVIDUAL_RESULTS_PRESERVED"&&passes.length===9&&gate.json.endpoint_audits_checked===18&&gate.json.accepted_object_pairs_unchanged===417&&gate.json.accepted_dependency_compilations_in_this_gate===0&&gate.json.accepted_dependency_replays===0&&fails.length===7&&blocked.length===7);
for(const r of passes){const pair=accepted.get(r.module),receipt=receipts.find(x=>x.sha256===r.builder_receipt_sha256);ok("retain original accepted PASS "+r.module,!!pair&&!selected.has(r.module)&&pair.source_sha256===r.source_sha256&&pair.object_sha256===r.object_sha256&&!!receipt&&receipt.json.passed===true&&receipt.json.source_unchanged===true&&receipt.json.axiom_audit_passed===true&&receipt.json.olean_sha256===r.object_sha256&&r.imported_endpoint_audit.exit_code===0);}
ok("exact9 accepted extension matches original successes",eq(core.pairs.slice(417).map(r=>r.module),passes.map(r=>r.module)));
ok("14 nonpasses selected /13 genuinely new",fails.concat(blocked).every(m=>selected.has(m))&&rows.filter(r=>r.provenance.scope==="repaired_actual_failure").length===7&&rows.filter(r=>r.provenance.scope==="unchanged_blocked_target").length===7&&rows.filter(r=>!gate.json.targets.some(g=>g.module===r.module)).length===13);
ok("original live run/job/artifact identities",d.liveRun.id===51735367690&&d.liveRun.head_sha==="9685b274ed0f89ba038b8ce7b751492f820a526e"&&d.liveRun.run_attempt===1&&d.liveJob.id===159933661420&&d.liveJob.run_id===51735367690&&d.liveArtifact.id===17829385052&&d.liveArtifact.size_in_bytes===318175091);
ok("baseline exact gate/read_plan/main function text",d.functions.length===3&&d.functions.every(r=>r.unchanged));
return {schema:"p196-completion29-peer-v8-data-checks/v1",status:"PASS_CLOUD_V8_DATA_AND_SOURCE_INTERFACE_CHECKS",checks,check_count:checks.length,roots,counts:{closure:925,pins:912,source:256,intake:647,controls_and_workflow:21,downloader:1,fresh_raw_readbacks:399,intake_fresh_raw_readbacks:121,intake_inherited_git_bindings:526,selected_modules:27,selected_endpoint_headers:52,accepted_pairs:426,direct_accepted:12,roots:3},python_ast_or_import_or_validator_executed:false,prepare_calls:0,read_intake_calls:0,proof_calls:0,artifact_downloads:0,queries:0};
}
