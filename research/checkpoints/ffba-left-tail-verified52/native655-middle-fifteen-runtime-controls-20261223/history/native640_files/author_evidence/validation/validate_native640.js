(function validateNative640(files,previous,providerFiles,repairPeer,H,P) {
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const json=p=>JSON.parse(files[p]),old=p=>JSON.parse(previous[p]);
 const plan=json("target_plan.json"),op=old("target_plan.json"),core=json("core655.json"),oldCore=old("core654.json");
 const closure=json("accepted321_closure.json"),catalog=json("provider_catalog.json"),selection=json("source_selection.json");
 const sourceMap=new Map(plan.targets.map(t=>[t.module,t])),accepted=new Map(core.pairs.map((t,k)=>[t.module,{...t,ordinal:k+1}]));
 check("scope38",plan.targets.length===38);check("scope399",plan.targets.reduce((s,t)=>s+t.theorem_body_count,0)===399);
 check("scope235",plan.targets.reduce((s,t)=>s+t.expected_audits.length,0)===235);check("scope711572",plan.targets.reduce((s,t)=>s+t.source_bytes,0)===711572);
 check("core655",core.accepted_count===655&&core.pairs.length===655);check("old654_literal",eq(core.pairs.slice(0,654),oldCore.pairs));
 check("selected321",closure.pairs.length===321&&closure.pair_count===321);
 check("accepted655_not_target",!sourceMap.has(core.pairs.at(-1).module));
 check("exact_native639_suffix_order",eq(plan.targets.map(t=>t.module),op.targets.slice(1).map(t=>t.module)));
 check("literal_remaining37_records",eq(plan.targets.slice(1),op.targets.slice(2)));
 check("current_first_source432406",plan.targets[0].source_sha256==="432406ec58ac56cc0234160cbe5d44099ce369e1ec0abf0553ff0abb06ce8cda");
 check("scope_no_extra_source",eq(Object.keys(files).filter(p=>p.startsWith("source/")).sort(),plan.targets.map(t=>t.source_file).sort()));
 check("selection_exact_plan",eq(selection.targets,plan.targets));check("resources_literal",eq(plan.resources,op.resources));
 for(const key of Object.keys(op.acceptance))check("acceptance_policy_"+key,eq(plan.acceptance[key],op.acceptance[key]));
 for(const p of ["trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","action_pins.json"])check("immutable_utility_"+p,files[p]===previous[p]);
 const coreId=H.id(files["core655.json"]),closureId=H.id(files["accepted321_closure.json"]);
 check("core_exact_git",coreId.git_blob==="fba88f993fa7c587435a52eca48f25ceb06e8a9c");
 check("core_plan_identity",plan.authority.core_sha256===coreId.sha256&&plan.authority.core_git_blob===coreId.git_blob);
 check("closure_plan_identity",plan.authority.closure_sha256===closureId.sha256&&plan.authority.closure_git_blob===closureId.git_blob);
 check("closure_same_provider_bytes",files["accepted321_closure.json"]===providerFiles["root_authority/accepted321_closure.json"]);
 const reached=new Set(),prior=new Set(),walk=m=>{
 if(!m.startsWith("P196.")||reached.has(m))return;
 const t=accepted.get(m);if(!t)throw Error("Unavailable accepted:"+m);reached.add(m);t.imports.forEach(walk);
 };
 const fullAudit=json("audits/COMPLETE_QUALIFICATION_REVIEW.json"),auditMap=new Map(fullAudit.targets.map(t=>[t.module,t])),allAudits=[];
 plan.targets.forEach((t,k)=>{
 const text=files[t.source_file],id=H.id(text),facts=P.sourceFacts(text),oldTarget=op.targets[k+1];
 check("source_identity_"+k,id.sha256===t.source_sha256&&id.git_blob===t.source_git_blob&&id.bytes===t.source_bytes);
 check("source_imports_"+k,eq(facts.imports,t.direct_imports));check("source_bodies_"+k,facts.bodies.length===t.theorem_body_count);
 check("source_audit_count_"+k,facts.audits.length===t.expected_audits.length);
 check("source_options_"+k,facts.settings.includes("set_option autoImplicit false")&&facts.settings.includes("set_option maxHeartbeats 4000000"));
 check("remaining_audits_literal_"+k,eq(t.expected_audits,oldTarget.expected_audits));
 check("target_not_accepted_"+k,!accepted.has(t.module));
 check("target_topological_"+k,t.direct_imports.every(m=>!m.startsWith("P196.")||prior.has(m)||accepted.has(m)));
 t.direct_imports.filter(m=>!prior.has(m)).forEach(walk);prior.add(t.module);
 const map=auditMap.get(t.module);check("full_printer_evidence_"+k,!!map&&eq(t.expected_audits,map.expected_audits_after));
 for(const [n,name] of t.expected_audits.entries()){
 const short=name.split(".").at(-1),decl=facts.declarations.filter(d=>d.name===short);
 check("public_audit_"+k+"_"+n,decl.length===1&&!decl[0].private&&decl[0].kind==="theorem");
 check("selected_full_audit_"+k+"_"+n,name.startsWith("UniformCapLeftTailDynamics.")&&(facts.audits.includes(short)||facts.audits.includes(name)));
 allAudits.push(name);}
 const review=files[t.source_review.path];check("full_source_peer_"+k,typeof review==="string"&&H.id(review).sha256===t.source_review.sha256&&H.id(review).bytes===t.source_review.bytes);
 if(k>0)check("literal_source_"+k,text===previous[t.source_file]);
 });
 check("unique235_audits",allAudits.length===235&&new Set(allAudits).size===235);
 check("exact_import_closure",eq([...reached].sort(),closure.pairs.map(t=>t.module).sort()));
 check("old320_plus655",eq(closure.pairs.map(t=>t.module).sort(),[...old("accepted320_closure.json").pairs.map(t=>t.module),core.pairs.at(-1).module].sort()));
 const emitted=new Set();
 closure.pairs.forEach((t,k)=>{
 const a=accepted.get(t.module);
 check("closure_unique_"+k,!emitted.has(t.module));check("closure_ordinal_"+k,a&&a.ordinal===t.ordinal);
 for(const key of ["imports","source_sha256","object_sha256"])check("closure_"+key+"_"+k,a&&eq(t[key],a[key]));
 check("closure_order_"+k,t.imports.every(m=>!m.startsWith("P196.")||emitted.has(m)));emitted.add(t.module);
 });

 const provider=plan.providers[0],contract=JSON.parse(providerFiles["consumer_contract.json"]),rows=catalog.providers.original639;
 check("one_provider",plan.providers.length===1&&provider.id==="original639"&&eq(Object.keys(catalog.providers),["original639"]));
 check("provider321",rows.length===321&&provider.pairs===321&&catalog.selected_pairs===321&&catalog.union_pairs===321);
 check("catalog_full_selected_literal",eq(rows,JSON.parse(providerFiles["selected321_pairs.json"])));
 check("receipt_full_contract",eq(provider.receipt_expected,contract.receipt_expected)&&eq(provider.zero_counters,contract.zero_counters));
 check("runtime_full_pin",eq(provider.runtime_archive,contract.runtime_archive));
 check("runtime_historical_suffix",provider.runtime_archive.archive_suffix==="p196_native639_original637_copy320/runtime/P196_Completion36_Runtime_51818078399.zip");
 check("runtime_no_guessed_prefix",provider.runtime_archive.full_archive_member===null&&provider.runtime_archive.crc32===null&&provider.runtime_archive.archive_mode===null);
 check("provider_authority655",provider.receipt_expected.provider_authority_count===655);
 check("provider_exact_script",H.id(providerFiles[provider.script]).sha256===provider.script_sha256);
 check("provider_input_manifest_literal",files[provider.input_manifest_file]===providerFiles["INPUT_MANIFEST.json"]);
 check("provider_input_manifest_hash",H.id(files[provider.input_manifest_file]).sha256===provider.input_manifest_sha256);
 for(const [k,row]of rows.entries()){
 const a=accepted.get(row.module);check("provider_tuple_"+k,a&&row.ordinal===a.ordinal&&eq(row.imports,a.imports)&&row.source_sha256===a.source_sha256&&row.object_sha256===a.object_sha256);
 for(const kind of ["source","object"]){
 const pin=row[kind],ext=kind==="source"?".lean":".olean";
 check("provider_member_"+k+"_"+kind,pin.relative===row.module.replaceAll(".","/")+ext&&pin.archive_suffix==="p196_native639_opening_rows_remaining/lean/"+pin.relative&&pin.sha256===row[kind+"_sha256"]&&pin.mode==="0444"&&pin.full_archive_member===null&&pin.crc32===null&&pin.archive_mode===null);
 }}
 const pairBytes=rows.reduce((s,r)=>s+r.source.bytes+r.object.bytes,0);
 check("proof642_237176409",rows.length*2===642&&pairBytes===237176409&&provider.bytes===pairBytes);
 check("all643_797592987",pairBytes+provider.runtime_archive.bytes===797592987&&provider.receipt_expected.opened_archive_member_bodies===643);
 check("copied_runtime_literal_tools",eq(Object.fromEntries(Object.entries(plan.runtime).filter(([k])=>k!=="transport")),Object.fromEntries(Object.entries(op.runtime).filter(([k])=>k!=="transport"))));
 check("runtime_artifact639",plan.runtime.transport.transport_artifact_id===17955377833&&plan.runtime.transport.transport_zip_sha256==="9eea8e51f81ace0830c3490aca25d7733acc8f21b1b23678a24aa7dec9d3b773"&&plan.runtime.transport.additional_downloads===0);
 const pm=JSON.parse(files[provider.input_manifest_file]);
 for(const row of pm.files){const id=H.id(providerFiles[row.path]);check("provider_input_"+row.path,id.bytes===row.bytes&&id.sha256===row.sha256&&id.git_blob===row.git_blob);}
 const man=json("controls_manifest.json");
 for(const row of man.files){const id=H.id(files[row.path]);check("control_input_"+row.path,id.bytes===row.bytes&&id.sha256===row.sha256);}
 check("manifest_provider_input",eq(man.provider_input_manifests,["provider_inputs/original639.json"]));
 check("manifest_python_scope_literal",eq(man.python_asts,old("controls_manifest.json").python_asts));
 for(const t of plan.targets)check("manifest_source_"+t.module,man.files.some(r=>r.path===t.source_file&&r.sha256===t.source_sha256));
 for(const f of ["core655.json","accepted321_closure.json","target_plan.json","provider_catalog.json","inherited_workflow_inventory.json","adopted_peers/even_opening_432406_cap144_review.json"])check("manifest_required_"+f,man.files.some(r=>r.path===f));
 const inv=json("inherited_workflow_inventory.json"),observed=json("root_authority/base_workflow_contents_response.json"),base=json("root_authority/base_commit_response.json");
 check("base_cad6",base.sha==="cad6af2c9c5199fe35b4183ae3647f6679844e9f"&&base.tree.sha==="37d4c8d33240443e283c434a138b6245603e147d");
 check("base71",inv.count===71&&inv.files.length===71&&observed.length===71);
 for(const r of observed)check("base_observed_"+r.path,inv.files.some(x=>x.path===r.path&&x.git_blob===r.sha&&x.size===r.size&&x.type==="file"));
 for(const r of old("inherited_workflow_inventory.json").files)check("base_inherited_"+r.path,inv.files.some(x=>x.path===r.path&&x.git_blob===r.git_blob&&x.size===r.size));
 check("base_added_only639",inv.files.filter(x=>!old("inherited_workflow_inventory.json").files.some(r=>r.path===x.path)).length===1);
 check("base639_exact_workflow",inv.files.some(x=>x.path===".github/workflows/ffba-opening-rows-native639.yml"&&x.git_blob===H.id(previous["workflow.template.yml.txt"]).git_blob));
 check("base640_absent",!inv.files.some(x=>x.path===".github/workflows/ffba-even-opening-native640.yml"));
 check("base_plan_inventory_hash",plan.base_authority.inventory_sha256===H.id(files["inherited_workflow_inventory.json"]).sha256&&plan.base_authority.commit===base.sha);
 check("scope_plan_hash",plan.scope_revision.root_scope_sha256===H.id(files["root_authority/ROOT_SCOPE.json"]).sha256);
 check("catalog_plan_hash",plan.provider_catalog.sha256===H.id(files["provider_catalog.json"]).sha256);
 check("audit_scope_hash",plan.audit_name_authority.current_source_adoption_sha256===H.id(files["audits/native640_source_scope_adoption.json"]).sha256);
 check("native639_receipt_authority",json("adopted_authority/current_native_acceptance.json").current_accepted_count===655||json("adopted_authority/current_native_acceptance.json").accepted_count===655);
 check("full_cap144_map",H.id(files["adopted_peers/even_opening_432406_cap144_COMPLETE_PEER_MAP.json"]).git_blob==="3c6c7f53427146603cd8eab953d43196f4606bce");
 check("full_cap144_report",H.id(files["adopted_peers/even_opening_432406_cap144_review.json"]).git_blob==="3f6d7da997d01200209cd819710f484f4866f091");
 check("full_cap2448_report",H.id(files["adopted_peers/native639_cap2448_review.json"]).git_blob==="058e03634eae5f34dce144e406cee5485844d1fc");

 function functions(text){const m=[...text.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)],out={};for(let k=0;k<m.length;k++)out[m[k][1]]=text.slice(m[k].index,k+1<m.length?m[k+1].index:text.length);return out;}
 const allowed={"run_new_targets.py":["verify_providers","validate_authority","run","main"],"restore_runtime36.py":["restore","main"],"validate_static.py":["main"]};
 for(const file of Object.keys(allowed)){
 const a=functions(previous[file]),b=functions(files[file]);check("function_names_"+file,eq(Object.keys(a),Object.keys(b)));
 for(const n of Object.keys(a))if(!allowed[file].includes(n))check("literal_function_"+file+"_"+n,a[n]===b[n]);
 check("no_old_current_schema_"+file,!files[file].includes("p196-native639-"));
 check("no_old_current_provider_"+file,!files[file].includes("original637")&&!files[file].includes("copy637")&&!files[file].includes("selected320"));
 }
 const harness=files["run_new_targets.py"],runtime=files["restore_runtime36.py"],preflight=files["validate_static.py"],workflow=files["workflow.template.yml.txt"];
 check("strict_verifier_literal",functions(harness).verify_success===functions(previous["run_new_targets.py"]).verify_success);
 check("harness_plan_pin",harness.includes('PLAN_SHA = "'+H.id(files["target_plan.json"]).sha256+'"'));
 check("runtime_plan_pin",runtime.includes('PLAN_SHA = "'+H.id(files["target_plan.json"]).sha256+'"'));
 check("harness_core_pin",harness.includes('CORE_SHA = "'+H.id(files["core655.json"]).sha256+'"'));
 for(const literal of ['== 655','== 321','== 38','== 235','== 237176409','== 642',
 '"accepted_catalog_unchanged": 655','"selected_accepted_pairs": 321','"new_target_count": 38','"expected_audit_count": 235',
 'PASS_38_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING','--copy639-work',
 'all321_provider_pairs_runtime_zip_and_receipts_unchanged','all321_and38_sources_tools_and_verified_prefix_unchanged'])check("harness_current_"+literal,harness.includes(literal));
 for(const stale of ['== 654','== 320','== 39','== 239','== 234989556','== 640','PASS_39_','all320_'])check("harness_no_stale_"+stale,!harness.includes(stale));
 check("runtime_receipt_id",runtime.includes('rec["transport_artifact_id"] = 17955377833'));
 check("runtime_receipt_label",runtime.includes("ORIGINAL639_PROVIDER_SAVED_RUNTIME_ZIP")&&harness.includes("ORIGINAL639_PROVIDER_SAVED_RUNTIME_ZIP"));
 check("runtime_no_stale_artifact",!runtime.includes("17951717523"));
 check("workflow_branch",workflow.includes("ci/ffba-even-opening-repair640-20261223")&&workflow.includes("github.run_attempt == 1"));
 check("workflow_sha",workflow.includes("ref: ${{ github.sha }}")&&workflow.includes("persist-credentials: false"));
 check("workflow_manifest_pin",workflow.includes("--manifest-sha "+H.id(files["controls_manifest.json"]).sha256));
 check("workflow_main_directory",workflow.includes("native640-even-opening-remaining-runtime-controls-20261223"));
 check("workflow_provider_directory",workflow.includes("original639-selected321-byte-provider-20261223"));
 check("workflow_provider_script",workflow.includes('python3 -I "$packet/copy_original639_selected321.py"'));
 for(const v of Object.values(plan.paths).filter(x=>typeof x==="string"&&x.startsWith("p196_")))check("workflow_root_"+v,workflow.includes(v));
 check("workflow_provider_root",workflow.includes(plan.paths.provider_work_children.original639));
 check("workflow_one_enclosing_exclusion",workflow.split("\n").filter(x=>x.trim().startsWith("!")).length===1&&workflow.includes("!\${{ runner.temp }}/"+plan.upload_only_exclusions[0]));
 check("upload_exclusions_all_equal",eq(man.upload_only_exclusions,plan.upload_only_exclusions)&&eq(json("root_authority/ROOT_SCOPE.json").upload_only_exclusions,plan.upload_only_exclusions));
 check("upload_preserves_runtime",workflow.includes("/dev/shm/p196-native-runtime36-files_manifest.json")&&workflow.includes("/dev/shm/p196-native-runtime36-install-receipt.json"));
 check("upload_preserves_partial",workflow.includes("if: always()")&&workflow.includes("include-hidden-files: true")&&workflow.includes("compression-level: 0")&&workflow.includes("retention-days: 90"));
 check("workflow_no_old_current_root",!workflow.includes("native639")&&!workflow.includes("original637")&&!workflow.includes("copy320"));
 check("workflow_same_timeouts",eq([...workflow.matchAll(/timeout-minutes: (\d+)/g)].map(x=>x[1]),[...previous["workflow.template.yml.txt"].matchAll(/timeout-minutes: (\d+)/g)].map(x=>x[1])));
 check("workflow_same_pinned_actions",eq([...workflow.matchAll(/uses: ([^\n]+)/g)].map(x=>x[1]),[...previous["workflow.template.yml.txt"].matchAll(/uses: ([^\n]+)/g)].map(x=>x[1])));
 const apiOld=P.sourceFacts(previous[op.targets[1].source_file]),apiNew=P.sourceFacts(files[plan.targets[0].source_file]);
 apiOld.declarations.forEach((d,k)=>{check("even_header_"+d.name,apiNew.declarations[k]&&d.header===apiNew.declarations[k].header);if(d.name!=="seven_even_head_scalar")check("even_other_body_"+d.name,d.complete===apiNew.declarations[k].complete);});
 const sourcePeer=JSON.parse(files["adopted_peers/even_opening_432406_cap144_binding.json"]);
 for(const row of sourcePeer.files){const id=H.id(repairPeer.files[row.path]);check("source_peer_bound_"+row.path,id.bytes===row.bytes&&id.sha256===row.sha256&&(row.git_blob===undefined||id.git_blob===row.git_blob));}
 for(const row of JSON.parse(providerFiles["AUTHOR_BINDING.json"]).files){const id=H.id(providerFiles[row.path]);check("provider_sealed_file_"+row.path,id.bytes===row.bytes&&id.sha256===row.sha256&&id.git_blob===row.git_blob);}
 for(const row of old("BINDING.json").files){const id=H.id(previous[row.path]);check("predecessor_bound_"+row.path,id.bytes===row.bytes&&id.sha256===row.sha256&&(row.git_blob===undefined||id.git_blob===row.git_blob));}
 return {schema:"p196-native640-complete-static-author-validation/v1",method:"Pure V8 source/data checks; no Python, Lean, provider, artifact, executor or native action.",check_count:checks.length,all_pass:checks.every(c=>c.pass),failures:checks.filter(c=>!c.pass),checks};
})