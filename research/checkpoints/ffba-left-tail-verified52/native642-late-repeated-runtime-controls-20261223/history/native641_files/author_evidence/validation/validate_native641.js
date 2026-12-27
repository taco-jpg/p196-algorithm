(function validateNative641(i,H,P) {
const c=[],check=(name,pass,detail)=>c.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const f=i.files,old=i.old,pf=i.providerFiles,plan=JSON.parse(f["target_plan.json"]),oldPlan=JSON.parse(old["target_plan.json"]),core=JSON.parse(f["core667.json"]),catalog=JSON.parse(f["provider_catalog.json"]),cc=JSON.parse(pf["consumer_contract.json"]),scope=JSON.parse(f["root_authority/ROOT_SCOPE.json"]),closure=JSON.parse(f["accepted333_closure.json"]),selection=JSON.parse(f["source_selection.json"]),intake=JSON.parse(f["adopted_authority/current_native_acceptance.json"]);
const exact=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const checkPin=(name,text,pin)=>{const actual=H.id(text);check(name+":bytes",actual.bytes===pin.bytes);check(name+":sha256",actual.sha256===pin.sha256);if(pin.git_blob)check(name+":git",actual.git_blob===pin.git_blob);};
check("scope.target26",plan.targets.length===26&&scope.targets===26&&selection.target_count===26);
check("scope.body284",plan.targets.reduce((n,t)=>n+t.theorem_body_count,0)===284&&scope.theorem_bodies===284);
check("scope.audits171",plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===171&&scope.audits===171);
check("scope.source545395",plan.targets.reduce((n,t)=>n+t.source_bytes,0)===545395&&selection.source_bytes===545395);
check("scope.catalog667",plan.accepted_catalog_unchanged===667&&core.accepted_count===667&&core.pairs.length===667);
check("scope.closure333",closure.pairs.length===333&&plan.authority.accepted_pairs===333);
check("scope.catalog333",catalog.union_pairs===333&&catalog.selected_pairs===333&&catalog.providers.original640.length===333);
check("scope.proofbytes",catalog.providers.original640.reduce((n,p)=>n+p.source.bytes+p.object.bytes,0)===251339271);
check("scope.666proof667bodies",scope.selected_body_count===667&&scope.source_object_bytes===251339271&&scope.all_provider_output_bytes===811755849);
check("scope.base",scope.base_commit==="44556d6e47bb19d09c5fc9342bb044609b1ead0c"&&plan.base_authority.commit===scope.base_commit&&scope.base_tree==="e4aac75f51a0a76e79f105b176f6763295e75ec4");
check("scope.original_prefix12",exact(intake.accepted_ordinals,Array.from({length:12},(_,i)=>656+i))&&intake.successful_targets.length===12&&intake.failed_target.position===13&&intake.unattempted_targets.length===25);
check("scope.original_closed",scope.original640.original_console==="CLOSED"&&scope.original640.accepted_prefix.length===12&&scope.original640.failed_original_position===13);
check("scope.current_selection",exact(selection.targets,plan.targets));
check("core.original655_literal",exact(core.pairs.slice(0,655),JSON.parse(old["core655.json"]).pairs));
check("core.hash",H.id(f["core667.json"]).sha256===plan.authority.core_sha256&&H.id(f["core667.json"]).git_blob===plan.authority.core_git_blob);
check("closure.hash",H.id(f["accepted333_closure.json"]).sha256===plan.authority.closure_sha256&&H.id(f["accepted333_closure.json"]).git_blob===plan.authority.closure_git_blob);
check("catalog.hash",H.id(f["provider_catalog.json"]).sha256===plan.provider_catalog.sha256);
check("intake.hash",H.id(f["adopted_authority/current_native_acceptance.json"]).sha256===plan.authority.current_native_acceptance_sha256);
check("scope.hash",H.id(f["root_authority/ROOT_SCOPE.json"]).sha256===plan.scope_revision.root_scope_sha256);
check("provider.onlyoriginal640",plan.providers.length===1&&plan.providers[0].id==="original640"&&exact(Object.keys(catalog.providers),["original640"]));
const pr=plan.providers[0];check("provider.receipt_literal_contract",exact(pr.receipt_expected,cc.receipt_expected));
check("provider.runtime_literal_contract",exact(pr.runtime_archive,cc.runtime_archive));
check("provider.zero_counters_literal",exact(pr.zero_counters,cc.zero_counters));
check("provider.script",pr.script===cc.script&&pr.script_sha256===cc.script_identity.sha256&&H.id(pf[pr.script]).sha256===pr.script_sha256);
check("provider.member_files",pr.receipt_file==="copy640_receipt.json"&&pr.members_file==="selected333_members.json"&&pr.members_sha256_field==="selected333_manifest_sha256");
check("provider.counts",pr.pairs===333&&pr.bytes===251339271&&pr.receipt_expected.selected_bytes===811755849&&pr.receipt_expected.opened_archive_member_bodies===667);
check("provider.artifact",pr.receipt_expected.artifact_id===17957729184&&pr.receipt_expected.artifact_run_id===52065174363&&pr.receipt_expected.artifact_head==="1a27fa7da6fbe3853f82cd62211394c3529b2f33");
check("provider.zip_pin",pr.receipt_expected.expected_zip_bytes===1065866479&&pr.receipt_expected.expected_zip_sha256==="9400332fb24cf709c378a609efc9f041fbe07c0d30e0adb0f119ef8919b5df4d");
check("provider.current_core",pr.receipt_expected.core667_sha256===plan.authority.core_sha256);
check("provider.input_manifest_pin",H.id(f[pr.input_manifest_file]).sha256===pr.input_manifest_sha256);
check("provider.input_manifest_literal",f[pr.input_manifest_file]===pf["INPUT_MANIFEST.json"]);
const pim=JSON.parse(f[pr.input_manifest_file]);for(const r of pim.files)checkPin("provider.input:"+r.path,pf[r.path],r);
check("provider.input_count26",pim.files.length===26);
const spec=JSON.parse(pf["copy640_spec.json"]);for(const [path,pin]of Object.entries(spec.input_pins))checkPin("provider.specinput:"+path,pf[path],pin);
check("provider.no_prefix_crc_invention",catalog.providers.original640.every(p=>["source","object"].every(k=>p[k].full_archive_member===null&&p[k].crc32===null&&p[k].archive_mode===null)));
check("provider.historical_runtime_suffix",pr.runtime_archive.archive_suffix==="p196_native640_original639_copy321/runtime/P196_Completion36_Runtime_51818078399.zip");
check("provider.proof_suffix",catalog.providers.original640.every(p=>p.source.archive_suffix==="p196_native640_even_opening_remaining/lean/"+p.source.relative&&p.object.archive_suffix==="p196_native640_even_opening_remaining/lean/"+p.object.relative));
check("resources.literal",exact(plan.resources,oldPlan.resources));
check("acceptance.literal",exact(plan.acceptance,oldPlan.acceptance));
check("runtime.identity_literal",exact(Object.fromEntries(Object.entries(plan.runtime).filter(([k])=>k!=="transport")),Object.fromEntries(Object.entries(oldPlan.runtime).filter(([k])=>k!=="transport"))));
check("runtime.transport",plan.runtime.transport.kind==="ORIGINAL640_PROVIDER_SAVED_RUNTIME_ZIP"&&plan.runtime.transport.transport_artifact_id===17957729184&&plan.runtime.transport.additional_downloads===0);
for(const path of ["trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","action_pins.json"])check("literal.helper:"+path,f[path]===old[path]);
for(const r of i.functionRows)check("function.delta_scope:"+r.path+":"+r.function,r.literal===!(["run_new_targets.py:verify_providers","run_new_targets.py:validate_authority","run_new_targets.py:run","run_new_targets.py:main","restore_runtime36.py:restore","restore_runtime36.py:main","validate_static.py:main"].includes(r.path+":"+r.function)));
check("verifier.literal",i.functionRows.find(r=>r.function==="verify_success").literal);
const parsedIntake=new Map(intake.successful_targets.map(r=>[r.module,r]));
for(const p of catalog.providers.original640.filter(p=>p.ordinal>=656)){
 const r=parsedIntake.get(p.module);check("accepted_prefix.source:"+p.ordinal,r&&r.source_sha256===p.source_sha256);
 check("accepted_prefix.object:"+p.ordinal,r&&r.object_sha256===p.object_sha256&&r.object_bytes===p.object.bytes);
 check("accepted_prefix.not_target:"+p.ordinal,!plan.targets.some(t=>t.module===p.module));
}
for(const [idx,t]of plan.targets.entries()){
 checkPin("target:"+idx,f[t.source_file],{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob});
 check("target.previous_order:"+idx,t.module===oldPlan.targets[idx+12].module);
 check("target.audits_literal:"+idx,exact(t.expected_audits,oldPlan.targets[idx+12].expected_audits));
 if(idx)check("target.record_literal:"+idx,exact(t,oldPlan.targets[idx+12]));
 checkPin("target.peer:"+idx,f[t.source_review.path],t.source_review);
 check("target.no_placeholder:"+idx,!/\b(sorry|admit)\b/.test(P.maskLean?P.maskLean(f[t.source_file]):P.sourceFacts(f[t.source_file]).clean));
}
const first=plan.targets[0];check("repair.exact",first.source_sha256==="d0b314d9a6584f583f5561d453d64758cca4cde55f59061dc91ea6370b4769ac"&&first.source_bytes===30522);
check("repair.root186",first.source_review.independent_checks===186&&JSON.parse(f[first.source_review.path]).decision==="PASS_NO_LEAN_SOURCE_CORRECTION");
check("repair.full_map_literal",f["adopted_peers/leading_d0b314_root_COMPLETE_PEER_MAP.json"]===i.repairPeerMap);

const manifest=JSON.parse(f["controls_manifest.json"]);
for(const row of manifest.files)checkPin("manifest:"+row.path,f[row.path],row);
check("manifest.count185",manifest.files.length===185);
check("manifest.pathsunique",new Set(manifest.files.map(r=>r.path)).size===manifest.files.length);
check("manifest.pythonasts_literal",exact(manifest.python_asts,JSON.parse(old["controls_manifest.json"]).python_asts));
check("manifest.provideronly",exact(manifest.provider_input_manifests,["provider_inputs/original640.json"]));
const inventory=JSON.parse(f["inherited_workflow_inventory.json"]),raw=JSON.parse(f["root_authority/base_workflow_contents_response.json"]),prior=JSON.parse(old["inherited_workflow_inventory.json"]);
check("base.actual71",raw.length===71&&inventory.files.length===71&&plan.base_authority.inherited_workflow_count===71&&scope.prospective_workflow_count===72);
for(const r of raw){const p=prior.files.find(x=>x.path===r.path);const n=inventory.files.find(x=>x.path===r.path);check("base.literal:"+r.path,!!p&&!!n&&p.git_blob===r.sha&&p.size===r.size&&n.git_blob===r.sha&&(n.bytes??n.size)===r.size&&r.type==="file");}
check("base.no640or641",raw.every(r=>!r.path.includes("native640")&&!r.path.includes("native641")));
check("base.inventory_pin",H.id(f["inherited_workflow_inventory.json"]).sha256===plan.base_authority.inventory_sha256);
const w=f["workflow.template.yml.txt"],exclusion="p196_native641_original640_copy333/P196_Original640_52065174363.zip";
check("workflow.branch",plan.activation_branch==="ci/ffba-six-zero-leading-repair641-20261223"&&w.includes("- "+plan.activation_branch)&&w.includes("refs/heads/"+plan.activation_branch));
check("workflow.attempt1",w.includes("github.run_attempt == 1")&&w.includes("cancel-in-progress: false"));
check("workflow.manifest_pin",w.includes("--manifest-sha "+H.id(f["controls_manifest.json"]).sha256));
check("workflow.copy",w.includes('copy_original640_selected333.py')&&w.includes('--copy640-work "$RUNNER_TEMP/p196_native641_original640_copy333"'));
check("workflow.only_exclusion",w.split("\n").filter(l=>l.trim().startsWith("!")).length===1&&w.includes("!"+String.fromCharCode(36)+"{{ runner.temp }}/"+exclusion)&&exact(plan.upload_only_exclusions,[exclusion])&&exact(manifest.upload_only_exclusions,[exclusion]));
check("workflow.upload_retention",w.includes("if: always()")&&w.includes("compression-level: 0")&&w.includes("include-hidden-files: true")&&w.includes("retention-days: 90"));
check("workflow.action_pins_literal",exact([...w.matchAll(/uses: ([^\n]+)/g)].map(m=>m[1]),[...old["workflow.template.yml.txt"].matchAll(/uses: ([^\n]+)/g)].map(m=>m[1])));
check("workflow.timeouts_literal",exact([...w.matchAll(/timeout-minutes: (\d+)/g)].map(m=>m[1]),[...old["workflow.template.yml.txt"].matchAll(/timeout-minutes: (\d+)/g)].map(m=>m[1])));
for(const [path,delta]of Object.entries(i.transform.executable_stages)){
 let inverse=f[path];for(const s of delta.stages.slice().reverse())for(const p of s.after_positions.slice().reverse()){check("inverse.anchor:"+path+":"+p,inverse.slice(p,p+s.replacement.length)===s.replacement);inverse=inverse.slice(0,p)+s.old+inverse.slice(p+s.replacement.length);}
 check("inverse.whole:"+path,inverse===old[path]);
}
let wi=w;for(const s of i.workflowStages.slice().reverse())for(const p of s.after_positions.slice().reverse()){check("workflow.inverse.anchor:"+p,wi.slice(p,p+s.replacement.length)===s.replacement);wi=wi.slice(0,p)+s.old+wi.slice(p+s.replacement.length);}check("workflow.inverse.whole",wi===old["workflow.template.yml.txt"]);
const r=i.reconstruction;const oldF={};for(const p of r.old_file_order){const b=r.inverse_bank.find(b=>b.path===p);oldF[p]=b?f[b.retained_path]:f[p];check("predecessor.file:"+p,oldF[p]===old[p]);}const om={};for(const k of r.old_key_order)om[k]=k==="files"?oldF:r.old_header[k];check("predecessor.whole8549688",H.id(JSON.stringify(om,null,2)+"\n").sha256===r.old_map.sha256);
const all=i.derivation.checks.concat(c);
return {schema:"p196-native641-author-static-validation/v1",status:all.every(x=>x.pass)?"PASS":"FAIL",checks:all,derivation_checks:i.derivation.checks.length,control_checks:c.length,passed:all.filter(x=>x.pass).length,failed:all.filter(x=>!x.pass).length,method:"Full exact source/import/metadata/forward-inverse and execution-path text validation in V8. No subject Python import, AST execution, provider or native action.",execution:{python:0,compiler:0,checker:0,provider:0,installer:0,executor:0,original:0,ref:0}};
})