(function validateNative643(i,Hash,P){
const c=[],check=(name,pass,detail)=>c.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const memo=new Map(),H={id:s=>{if(!memo.has(s))memo.set(s,Hash.id(s));return memo.get(s);}};
const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
const f=i.files,old=i.old,pf=i.providerFiles,plan=JSON.parse(f["target_plan.json"]),op=JSON.parse(old["target_plan.json"]),core=JSON.parse(f["core673.json"]),catalog=JSON.parse(f["provider_catalog.json"]),cc=JSON.parse(pf["consumer_contract.json"]),scope=JSON.parse(f["root_authority/ROOT_SCOPE.json"]),closure=JSON.parse(f["accepted339_closure.json"]),selection=JSON.parse(f["source_selection.json"]),intake=JSON.parse(f["adopted_authority/current_native_acceptance.json"]),pclosure=JSON.parse(pf["root_authority/accepted339_closure.json"]);
const pin=(name,text,p)=>{check(name+":present",typeof text==="string");if(typeof text!=="string")return;const a=H.id(text);check(name+":bytes",a.bytes===p.bytes);check(name+":sha256",a.sha256===p.sha256);if(p.git_blob)check(name+":git",a.git_blob===p.git_blob);};
check("scope20",plan.targets.length===20&&scope.targets===20&&selection.target_count===20);
check("bodies204",plan.targets.reduce((n,t)=>n+t.theorem_body_count,0)===204&&scope.theorem_bodies===204);
check("audits128",plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===128&&scope.audits===128);
check("source409224",plan.targets.reduce((n,t)=>n+t.source_bytes,0)===409224&&selection.source_bytes===409224);
check("authority673",plan.accepted_catalog_unchanged===673&&core.accepted_count===673&&core.pairs.length===673);
check("closure339",closure.pairs.length===339&&plan.authority.accepted_pairs===339&&eq(closure.pairs,i.derivation.pairs));
check("catalog339",catalog.union_pairs===339&&catalog.selected_pairs===339&&catalog.providers.original642.length===339&&eq(Object.keys(catalog.providers),["original642"]));
check("bodybytes",scope.selected_body_count===679&&scope.source_object_bytes===265746537&&scope.all_provider_output_bytes===826163115);
check("base9cc6",scope.base_commit==="9cc6e532dcafb796ce0f658ef035b9c163963255"&&scope.base_tree==="a71547ad5bcde32ec16672a639db648bdb8ad02e"&&plan.base_authority.commit===scope.base_commit);
check("prefix672673",eq(intake.accepted.map(p=>p.ordinal),[672,673])&&intake.failed_position===3&&intake.unattempted===19&&intake.prior_accepted_count===671&&intake.new_accepted_count===673);
check("originalclosed",intake.original_console_acquisitions===1&&intake.original_console_status==="PERMANENTLY_CLOSED"&&intake.root_payload_acquisitions===0&&intake.full_batch_success===false);
check("old671literal",eq(core.pairs.slice(0,671),JSON.parse(old["core671.json"]).pairs));
check("source_selection_literal",eq(selection.targets,plan.targets));
check("20sourcepaths",Object.keys(f).filter(p=>p.startsWith("source/")&&p.endsWith(".lean")).length===20);
check("2accepted_removed",op.targets.slice(0,2).every(t=>!Object.hasOwn(f,t.source_file)&&!plan.targets.some(x=>x.module===t.module)));
const authority=new Map(core.pairs.map((p,n)=>[p.module,{...p,ordinal:n+1}]));
const delta=JSON.parse(f["repairs/qualified_aligned_exact_delta.json"]),changed=new Map(delta.changed.map(x=>[x.module,x]));
check("five_eight",changed.size===5&&delta.changed.reduce((n,x)=>n+x.qualification_count,0)===8);
check("qualified_positions",eq(delta.changed.map(x=>x.original642_position),[3,13,15,16,17]));
for(let n=0;n<plan.targets.length;n++){
const t=plan.targets[n],s=f[t.source_file],a=P.sourceFacts(s),prior=op.targets[n+2],before=old[prior.source_file],b=P.sourceFacts(before),d=changed.get(t.module);
pin("target:"+t.module,s,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob});
check("order:"+t.module,t.module===prior.module);
check("imports:"+t.module,eq(a.imports,t.direct_imports)&&eq(a.imports,b.imports));
check("bodies:"+t.module,a.bodies.length===t.theorem_body_count&&eq(a.bodies,b.bodies));
check("audits:"+t.module,eq(a.audits,b.audits)&&eq(t.expected_audits,prior.expected_audits)&&a.audits.length===t.expected_audits.length&&a.audits.every((v,k)=>t.expected_audits[k]===v||t.expected_audits[k].endsWith("."+v)));
check("settings:"+t.module,eq(a.settings,b.settings)&&s.includes("set_option autoImplicit false")&&s.includes("set_option maxHeartbeats 4000000"));
check("noholes:"+t.module,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(P.maskLean(s,true)));
check("unaccepted:"+t.module,!authority.has(t.module));
check("peer_complete:"+t.module,t.source_review.complete_report_retained===true);pin("peer:"+t.module,f[t.source_review.path],t.source_review);
if(!d)check("literal_record_and_source:"+t.module,eq(t,prior)&&s===before);
else{
pin("qualification_before:"+t.module,before,d.before);pin("qualification_after:"+t.module,s,d.after);
check("headers:"+t.module,eq(a.declarations.map(x=>x.header),b.declarations.map(x=>x.header)));
check("definitions:"+t.module,eq(a.declarations.filter(x=>["def","abbrev"].includes(x.kind)).map(x=>x.complete),b.declarations.filter(x=>["def","abbrev"].includes(x.kind)).map(x=>x.complete)));
const lines=s.split("\n"),oldLines=before.split("\n");check("same_line_count:"+t.module,lines.length===oldLines.length);
check("exact_changed_lines:"+t.module,eq(lines.map((x,k)=>x!==oldLines[k]?k+1:null).filter(x=>x!==null),d.changed_lines.map(x=>x.line)));
for(const x of d.changed_lines){check("qualified_token:"+t.module+":"+x.line,lines[x.line-1]===x.after&&oldLines[x.line-1]===x.before&&x.after===x.before.replace(/\baligned\b/,"N152CarrySeparation.NeutralRunInverse.aligned"));lines[x.line-1]=x.before;}
check("whole_source_inverse:"+t.module,lines.join("\n")===before);
const mutable=new Set(["source_sha256","source_git_blob","source_bytes","source_review"]);check("other_record_fields:"+t.module,eq(Object.fromEntries(Object.entries(t).filter(([k])=>!mutable.has(k))),Object.fromEntries(Object.entries(prior).filter(([k])=>!mutable.has(k)))));
check("tail357:"+t.module,t.source_review.independent_checks===357&&t.source_review.git_blob==="72502356f794625bb919697d40a3852d0db1168c"&&t.source_review.complete_peer_map.git_blob==="6fe343f79614698af03aa26880bfaf2f23309c46");
pin("old_peer:"+t.module,f[t.source_review.prior_complete_report_path],t.source_review.prior_complete_report_identity);
}}
check("full_qualification_author",f["repairs/qualified_aligned_COMPLETE_AUTHOR_MAP.json"]===i.qualificationAuthorText);
check("full_qualification_peer",f["adopted_peers/qualified_aligned_tail357_COMPLETE_PEER_MAP.json"]===i.qualificationPeerText);
pin("core673",f["core673.json"],{bytes:290312,sha256:"cdf771a524b75316baa826b7a23ecb2c70cda3a826c41c3ae9766aac79393d80",git_blob:"df7fccd413755359cd0b8489412a83d7b64b81b8"});
check("core_plan",plan.authority.core_sha256===H.id(f["core673.json"]).sha256&&plan.authority.core_git_blob===H.id(f["core673.json"]).git_blob);
check("closure_plan",plan.authority.closure_sha256===H.id(f[plan.authority.closure_file]).sha256&&plan.authority.closure_git_blob===H.id(f[plan.authority.closure_file]).git_blob);
check("intake_plan",plan.authority.current_native_acceptance_sha256===H.id(f["adopted_authority/current_native_acceptance.json"]).sha256&&f["adopted_authority/current_native_acceptance.json"]===pf["root_authority/original642_root_intake.json"]);
check("catalog_plan",plan.provider_catalog.sha256===H.id(f["provider_catalog.json"]).sha256);
check("no_acceptance_replay",eq(plan.acceptance,op.acceptance)&&plan.acceptance.automatic_catalog_append===false&&plan.acceptance.recompile_accepted===false&&plan.acceptance.replay_accepted===false&&plan.acceptance.root_original_intake_required===true);
check("builder20",plan.builder.invocation_count===20&&eq(plan.builder.import_argv_targets,[])&&eq(plan.builder.globals_explicitly_rebound,op.builder.globals_explicitly_rebound));

const ca=JSON.parse(f["root_authority/provider339_schema_adapters.json"]),prov=plan.providers[0],input=JSON.parse(f[prov.input_manifest_file]),sealedInput=JSON.parse(pf["INPUT_MANIFEST.json"]);
check("provider_closure_literal",f["root_authority/provider339_accepted339_closure.json"]===pf["root_authority/accepted339_closure.json"]);
check("pairs_adapter",eq(pclosure.pairs,closure.pairs)&&eq(pclosure.target_modules,closure.target_modules));
check("adapter_documented",ca.unchanged_provider_source===true&&ca.unchanged_native_verifiers===true&&ca.adapters.length===2&&ca.execution===false);
check("one_provider",plan.providers.length===1&&prov.id==="original642"&&prov.pairs===339&&prov.bytes===265746537);
check("consumer_literal",f["root_authority/provider339_consumer_contract.json"]===pf["consumer_contract.json"]);
for(const key of ["script","receipt_file","members_file","members_sha256_field","runtime_archive","receipt_expected","zero_counters"])check("consumer:"+key,eq(prov[key],cc[key]));
check("provider_source",prov.script_sha256===H.id(pf[prov.script]).sha256&&eq(prov.source_identity,H.id(pf[prov.script])));
check("provider_directory",prov.packet_directory==="original642-selected339-byte-provider-20261223"&&cc.packet_directory.endsWith("/"+prov.packet_directory));
check("provider_totals",plan.provider_catalog.all_provider_output_bytes===826163115&&plan.provider_catalog.selected_bytes===265746537&&plan.provider_catalog.coverage.original642.runtime_zip_bytes===560416578);
check("provider_no_superset",eq(catalog.excluded_superset_modules,[])&&plan.provider_catalog.excluded_pairs===0&&eq(catalog.providers.original642,JSON.parse(pf["selected339_pairs.json"])));
check("provider_679_bodies",prov.receipt_expected.opened_archive_member_bodies===679&&prov.receipt_expected.copied_source_files===339&&prov.receipt_expected.copied_object_files===339&&prov.receipt_expected.selected_pair_bytes===265746537);
check("artifact17963728668",prov.receipt_expected.artifact_id===17963728668&&prov.receipt_expected.expected_zip_bytes===1117023216&&prov.receipt_expected.expected_zip_sha256==="de4b2ae3db1a25ef26e25df61f173647525710cf2c7f0aa1d88e40abc4a519a1"&&prov.receipt_expected.artifact_run_id===52079273754&&prov.receipt_expected.artifact_head==="28edc112a8d881bd12a21f22c47490d20332f36e");
check("input_manifest_pin",H.id(f[prov.input_manifest_file]).sha256===prov.input_manifest_sha256);
check("input37",input.files.length===37&&new Set(input.files.map(p=>p.path)).size===37);
check("sealed33",sealedInput.files.length===33&&sealedInput.files.every(p=>input.files.some(x=>eq(x,p))));
check("additional4",eq(input.files.filter(x=>!sealedInput.files.some(p=>p.path===x.path)).map(x=>x.path).sort(),["INPUT_MANIFEST.json","consumer_contract.json","copy642_spec.json","copy_original642_selected339.py"].sort()));
check("provider_python_asts",eq(input.python_asts,["copy_original642_selected339.py","historical_inventory_downloader.py"]));
for(const r of input.files)pin("provider_input:"+r.path,pf[r.path],r);
const prior=JSON.parse(old["provider_catalog.json"]).providers.original641,priorByModule=new Map(prior.map(x=>[x.module,x])),newByModule=new Map(intake.accepted.map(x=>[x.module,x]));
let bytes=0;
for(const[n,p]of catalog.providers.original642.entries()){
 const a=authority.get(p.module),oldPair=priorByModule.get(p.module),fresh=newByModule.get(p.module),isOld=!!oldPair,root=isOld?"p196_native642_original641_copy337/lean":"p196_native642_late_repeated_remaining/lean";
 check("selected_authority:"+p.module,!!a&&p.ordinal===a.ordinal&&p.source_sha256===a.source_sha256&&p.object_sha256===a.object_sha256&&eq(p.imports,a.imports));
 check("selected_closure:"+p.module,eq({ordinal:p.ordinal,module:p.module,imports:p.imports,source_sha256:p.source_sha256,object_sha256:p.object_sha256},closure.pairs[n]));
 check("selected_root:"+p.module,p.original_location===root&&p.provenance===(isOld?"ORIGINAL642_SELECTED337_INPUT":"ORIGINAL642_ACCEPTED_SUCCESS_PREFIX"));
 for(const k of ["source","object"]){
  check("member:"+p.module+":"+k,p[k].archive_suffix===root+"/"+p[k].relative&&p[k].full_archive_member===null&&p[k].crc32===null&&p[k].archive_mode===null&&p[k].mode==="0444"&&p[k].mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
  check("member_hash:"+p.module+":"+k,p[k].sha256===p[k+"_sha256"]);
  check("member_size_authority:"+p.module+":"+k,isOld?eq({relative:p[k].relative,bytes:p[k].bytes,sha256:p[k].sha256},{relative:oldPair[k].relative,bytes:oldPair[k].bytes,sha256:oldPair[k].sha256}):!!fresh&&p[k].bytes===fresh[k+"_bytes"]&&p[k].sha256===fresh[k+"_sha256"]);
  bytes+=p[k].bytes;
 }
}
check("selected_bytes_total",bytes===265746537);
check("old337_closure_literal",eq(closure.pairs.slice(0,337),JSON.parse(old["accepted337_closure.json"]).pairs));
check("added672673_only",eq(closure.pairs.slice(337).map(x=>x.ordinal),[672,673]));
check("accepted161_excluded",!closure.pairs.some(x=>x.ordinal===161));
const or={...op.runtime},nr={...plan.runtime};delete or.transport;delete nr.transport;
check("runtime_identity_literal",eq(or,nr));
check("runtime_historical_suffix",prov.runtime_archive.archive_suffix==="p196_native642_original641_copy337/runtime/P196_Completion36_Runtime_51818078399.zip");
check("runtime_transport",plan.runtime.transport.kind==="ORIGINAL642_PROVIDER_SAVED_RUNTIME_ZIP"&&plan.runtime.transport.provider_id==="original642"&&plan.runtime.transport.transport_artifact_id===17963728668&&plan.runtime.transport.transport_zip_sha256===prov.receipt_expected.expected_zip_sha256&&plan.runtime.transport.additional_downloads===0);
check("resources_literal",eq(plan.resources,op.resources));
for(const path of ["trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"])check("literal_control:"+path,f[path]===old[path]);
function functions(s){const hits=[...s.matchAll(/^def ([A-Za-z_]\w*)\([^\n]*/gm)],end=s.indexOf('\nif __name__ == "__main__":');return Object.fromEntries(hits.map((m,k)=>[m[1],s.slice(m.index,k+1<hits.length?hits[k+1].index:(end>=0?end:s.length))]));}
const hf=functions(f["run_new_targets.py"]),oh=functions(old["run_new_targets.py"]),rf=functions(f["restore_runtime36.py"]),orf=functions(old["restore_runtime36.py"]),sf=functions(f["validate_static.py"]),osf=functions(old["validate_static.py"]);
check("verify_success_whole_literal",hf.verify_success===oh.verify_success);
check("allowed_axioms_literal",f["run_new_targets.py"].includes('ALLOWED = {"propext", "Quot.sound", "Classical.choice"}'));
check("harness17_13literal",Object.keys(hf).length===17&&Object.keys(hf).filter(n=>hf[n]===oh[n]).length===13);
check("runtime7_5literal",Object.keys(rf).length===7&&Object.keys(rf).filter(n=>rf[n]===orf[n]).length===5);
check("preflight5_4literal",Object.keys(sf).length===5&&Object.keys(sf).filter(n=>sf[n]===osf[n]).length===4);
const harness=f["run_new_targets.py"],runtime=f["restore_runtime36.py"],preflight=f["validate_static.py"];
for(const[path,text]of Object.entries({"run_new_targets.py":harness,"restore_runtime36.py":runtime,"validate_static.py":preflight}))check("no_stale_current:"+path,!/\b671\b|\b337\b|original641|p196-native642-|\b22\b|\b141\b|261115540|== 674/.test(text));
check("plan_pins",harness.includes('PLAN_SHA = "'+H.id(f["target_plan.json"]).sha256+'"')&&runtime.includes('PLAN_SHA = "'+H.id(f["target_plan.json"]).sha256+'"'));
check("core_pin",harness.includes('CORE_SHA = "'+H.id(f["core673.json"]).sha256+'"'));
for(const text of ["== 673","== 339","== 20","== 128","== 265746537","== 678","all339_and20_sources_tools_and_verified_prefix_unchanged","all339_provider_pairs_runtime_zip_and_receipts_unchanged","PASS_20_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING"])check("harness_constant:"+text,harness.includes(text));
check("nested_member_hash_shape",harness.includes('actual, pin = observed[kind], expected[kind]')&&!harness.includes('observed["source_sha256"]'));
check("no_accepted_invocation",harness.includes('target["module"] not in authority')&&harness.includes('sys.argv = [str(helper_path)]')&&harness.includes('builder.build(target["module"])'));
check("runtime_artifact_literal",runtime.includes('rec["transport_artifact_id"] = 17963728668')&&runtime.includes('ORIGINAL642_PROVIDER_SAVED_RUNTIME_ZIP'));
check("runtime_no_download",runtime.includes('"download_attempts": 0')&&runtime.includes('"REUSED_EXACT_ALREADY_COPIED_RUNTIME_ZIP_NO_DOWNLOAD"'));

const manifest=JSON.parse(f["controls_manifest.json"]);
check("manifest_schema_and316",manifest.schema==="p196-native643-runtime-controls-manifest/v1"&&manifest.files.length===316);
check("manifest_no_cycle",manifest.files.every(r=>!["controls_manifest.json","workflow.template.yml.txt"].includes(r.path)));
check("manifest_python_asts_literal",eq(manifest.python_asts,JSON.parse(old["controls_manifest.json"]).python_asts));
check("manifest_provider_input",eq(manifest.provider_input_manifests,["provider_inputs/original642.json"]));
for(const row of manifest.files)pin("runtime_manifest:"+row.path,f[row.path],row);
const inv=JSON.parse(f["inherited_workflow_inventory.json"]),response=JSON.parse(f["root_authority/base_workflow_contents_response.json"]),commit=JSON.parse(f["root_authority/base_commit_response.json"]);
check("base_actual_commit",commit.sha===scope.base_commit&&commit.tree.sha===scope.base_tree);
check("base_actual71",response.length===71&&inv.observed_count===71&&inv.files.length===71);
for(const row of inv.files){const raw=response.find(x=>x.path===row.path);check("base_workflow:"+row.path,!!raw&&raw.sha===row.sha&&raw.size===row.size&&raw.type===row.type&&row.type==="file");}
check("no_inferred641_642_643",inv.files.every(p=>!p.path.endsWith("ffba-six-zero-leading-native641.yml")&&!p.path.endsWith("ffba-late-repeated-native642.yml")&&!p.path.endsWith("ffba-qualified-aligned-native643.yml")));
const invNorm=rows=>rows.map(r=>({path:r.path,sha:r.sha??r.git_blob,size:r.size??r.bytes,type:r.type})).sort((a,b)=>a.path.localeCompare(b.path));
check("previous71_identities_literal",eq(invNorm(inv.files),invNorm(JSON.parse(old["inherited_workflow_inventory.json"]).files)));
check("base_inventory_plan_pin",plan.base_authority.inventory_sha256===H.id(f["inherited_workflow_inventory.json"]).sha256&&plan.base_authority.inherited_workflow_count===71);
const w=f["workflow.template.yml.txt"],branch="ci/ffba-qualified-aligned-repair643-20261223";
check("workflow_branch",plan.activation_branch===branch&&w.includes("      - "+branch+"\n")&&w.includes("github.ref == 'refs/heads/"+branch+"'")&&w.includes("github.run_attempt == 1"));
check("workflow_no_dispatch_schedule",!/^\s*(workflow_dispatch|schedule|pull_request):/m.test(w));
check("one_provider_call",(w.match(/python3 -I "\$packet\/copy_original642_selected339.py"/g)||[]).length===1);
check("one_runtime_call",(w.match(/python3 -I "\$packet\/restore_runtime36.py"/g)||[]).length===1);
check("one_harness_call",(w.match(/python3 -I "\$packet\/run_new_targets.py"/g)||[]).length===1);
check("workflow_manifest_pin",w.includes("--manifest-sha "+H.id(f["controls_manifest.json"]).sha256));
check("workflow_roots",["p196_native643_preflight","p196_native643_original642_copy339","p196_native643_runtime36_restore","p196_native643_qualified_aligned_remaining"].every(x=>w.includes(x)));
check("workflow_provider_args",(w.match(/--copy642-work/g)||[]).length===2&&!w.includes("--copy641-work"));
const excludes=w.split("\n").filter(l=>l.trim().startsWith("!"));
check("sole_upload_exclusion",excludes.length===1&&excludes[0].trim()==="!$"+"{{ runner.temp }}/"+plan.upload_only_exclusions[0]&&eq(plan.upload_only_exclusions,["p196_native643_original642_copy339/P196_Original642_52079273754.zip"]));
check("upload_retention",w.includes("if: always()")&&w.includes("include-hidden-files: true")&&w.includes("compression-level: 0")&&w.includes("retention-days: 90"));
check("job_guards",w.includes("cancel-in-progress: false")&&w.includes("timeout-minutes: 120")&&w.includes("timeout-minutes: 45")&&w.includes("persist-credentials: false")&&w.includes('ref: $'+"{{ github.sha }}"));
check("token_only_provider",(w.match(/P196_GITHUB_TOKEN:/g)||[]).length===1);
for(const path of ["run_new_targets.py","restore_runtime36.py","validate_static.py"]){let inverse=f[path];const d=i.executableStages[path];pin("executable_current:"+path,f[path],d.after);pin("executable_prior:"+path,old[path],d.before);
for(const s of d.stages.slice().reverse())for(const p of s.after_positions.slice().reverse()){check("inverse_anchor:"+path+":"+p,inverse.slice(p,p+s.replacement.length)===s.replacement);inverse=inverse.slice(0,p)+s.old+inverse.slice(p+s.replacement.length);}
check("whole_executable_inverse:"+path,inverse===old[path]);}
let wi=w;for(const s of i.workflowStages.slice().reverse())for(const p of s.after_positions.slice().reverse()){check("workflow_inverse_anchor:"+p,wi.slice(p,p+s.replacement.length)===s.replacement);wi=wi.slice(0,p)+s.old+wi.slice(p+s.replacement.length);}
check("whole_workflow_inverse",wi===old["workflow.template.yml.txt"]);
const rec=i.reconstruction,bank=new Map(rec.inverse_bank.map(b=>[b.path,b])),restoredFiles={};
for(const path of rec.old_file_order){const b=bank.get(path);restoredFiles[path]=b?f[b.retained_path]:f[path];check("predecessor_file:"+path,restoredFiles[path]===old[path]);}
const restored={};for(const k of rec.old_key_order)restored[k]=k==="files"?restoredFiles:rec.old_header[k];
check("whole_predecessor_literal",JSON.stringify(restored,null,2)+"\n"===i.oldMapText);
check("predecessor326",rec.old_file_order.length===326&&rec.inverse_bank.length+rec.unchanged_paths.length===326);
check("provider_exact_sealed_source",pf["copy_original642_selected339.py"]===i.providerFiles["copy_original642_selected339.py"]&&H.id(pf["copy_original642_selected339.py"]).git_blob==="037ff0f0f4a14e2c6f722c3c857718941917c515");
pin("adopted_full_Cap9210",f["adopted_peers/native642_cap9210_review.json"],{bytes:38251,sha256:"4cb2dbaaf7daffef6117061c688b9d03dd7499c0decdd105e6a9f9d55d79843f",git_blob:"31a430ea4a012703716271c5816df43aa8564d2e"});
pin("adopted_full_Cap12436",f["adopted_peers/provider337_cap12436_review.json"],{bytes:31487,sha256:"c59d5f3cd379b5735725153a33ed1d687fb0a8ef77f6ab30baa0e2e537d074e7",git_blob:"5e9b142f02ca58c30c121b19c80db460b7d2f04e"});
const all=i.derivation.checks.concat(c);
return{schema:"p196-native643-author-static-validation/v1",status:all.every(x=>x.pass)?"PASS":"FAIL",checks:all,derivation_checks:i.derivation.checks.length,control_checks:c.length,passed:all.filter(x=>x.pass).length,failed:all.filter(x=>!x.pass).length,method:"Exact full source/import/tuple/metadata and reversible control-path checks in V8. Full established peers are adopted; no subject Python import, AST execution, compiler, checker, provider, runtime, original endpoint, executor or ref action.",execution:{python:0,compiler:0,checker:0,provider:0,installer:0,executor:0,original:0,ref:0}};
})