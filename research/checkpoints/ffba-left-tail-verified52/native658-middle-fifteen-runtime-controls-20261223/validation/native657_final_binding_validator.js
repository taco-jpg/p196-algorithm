function validateNative657FinalBoundary(C,oldRows,P,reviewed,providerFiles,H,J) {
 const rows=[],check=(name,pass)=>rows.push({name,pass:!!pass});
 const f=C.files,plan=JSON.parse(f["target_plan.json"]),before=JSON.parse(reviewed["target_plan.json"]);
 const id=t=>H.id(t),same=(a,b)=>J(a)===J(b),oldBy=new Map(oldRows.map(r=>[r.path,r]));
 const built=C.buildRows(f),by=new Map(built.rows.map(r=>[r.path,r]));
 const expectedBase="68de8fb62c74579d21880de3c8ec83126dc1a29e";
 check("frozen Root176 commit",plan.base_authority.commit===expectedBase);
 check("frozen Root176 tree",plan.base_authority.tree==="e2f5ee02aecfe1a26082cfd98e6d24bbedb14640");
 check("exact24 targets",plan.targets.length===24);
 check("exact707 authority",plan.accepted_catalog_unchanged===707&&plan.authority.maximum_ordinal===707);
 check("exact370 closure",plan.authority.accepted_pairs===370&&plan.provider_catalog.pairs===370);
 check("exact273 bodies",plan.targets.reduce((n,t)=>n+t.theorem_body_count,0)===273);
 check("exact155 audits",plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===155);
 check("exact691976 source bytes",plan.targets.reduce((n,t)=>n+t.source_bytes,0)===691976);
 check("complete resource dictionary literal",same(plan.resources,before.resources));
 check("all complete source records literal to reviewed successor",same(plan.targets,before.targets));
 check("accepted707 current file unchanged",f["core707.json"]===P["core707.json"]);
 check("accepted370 closure unchanged",f["accepted370_closure.json"]===P["accepted370_closure.json"]);
 check("provider catalog unchanged",f["provider_catalog.json"]===P["provider_catalog.json"]);
 check("source selection unchanged",f["source_selection.json"]===P["source_selection.json"]);
 check("public audit qualification unchanged",f["audits/native657_qualification_table.json"]===P["audits/native657_qualification_table.json"]);
 const restored=JSON.parse(JSON.stringify(plan));
 for(const key of["status","current_control_logic_review"])restored[key]=before[key];
 restored.providers[0].peer=before.providers[0].peer;
 restored.providers[0].author_packet.status=before.providers[0].author_packet.status;
 check("final entire plan inverse only permitted review attachments",J(restored)===reviewed["target_plan.json"]);
 const oldPlan=id(reviewed["target_plan.json"]),newPlan=id(f["target_plan.json"]);
 for(const n of["run_new_targets.py","restore_runtime36.py"]){
  const old=reviewed[n],now=f[n];
  check(n+" one old PLAN_SHA",(old.match(/^PLAN_SHA = "[a-f0-9]{64}"$/gm)||[]).length===1);
  check(n+" one new PLAN_SHA",(now.match(/^PLAN_SHA = "[a-f0-9]{64}"$/gm)||[]).length===1);
  check(n+" exact full reviewed executable inverse",now.replace('PLAN_SHA = "'+newPlan.sha256+'"','PLAN_SHA = "'+oldPlan.sha256+'"')===old);
 }
 check("preflight fully literal",f["validate_static.py"]===P["validate_static.py"]);
 const manifest=JSON.parse(f["controls_manifest.json"]),mid=id(f["controls_manifest.json"]),workflow=f["workflow.template.yml.txt"];
 check("workflow one exact manifest substitution",P["workflow.template.yml.txt"].replace("PENDING_NATIVE657_MANIFEST_SHA",mid.sha256)===workflow);
 check("six Python AST subjects",same(manifest.python_asts,["run_new_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"]));
 check("one provider wrapper",same(manifest.provider_input_manifests,["provider_inputs/original656.json"]));
 check("one enclosing ZIP exclusion",same(manifest.upload_only_exclusions,["p196_native657_original656_copy370/P196_Original656_52195112493.zip"]));
 check("runtime manifest array form",Array.isArray(manifest.files));
 check("runtime manifest unique paths",new Set(manifest.files.map(r=>r.path)).size===manifest.files.length);
 for(const r of manifest.files){
  const actual=by.get(r.path);
  check("runtime "+r.path+" exists",!!actual);
  for(const k of["bytes","sha256","git_blob"])check("runtime "+r.path+" "+k,!!actual&&actual[k]===r[k]);
 }
 const runtimeSet=new Set(manifest.files.map(r=>r.path));
 const oldRuntime=JSON.parse(P["history/native656/controls_manifest.json"]);
 for(const r of oldRuntime.files)check("old runtime input retained "+r.path,runtimeSet.has(r.path));
 for(const t of plan.targets){
  const text=f[t.source_file],actual=typeof text==="string"?id(text):{};
  check(t.module+" full source retained",typeof text==="string");
  check(t.module+" Git",actual.git_blob===t.source_git_blob);
  check(t.module+" SHA",actual.sha256===t.source_sha256);
  check(t.module+" bytes",actual.bytes===t.source_bytes);
  check(t.module+" source literal to provisional",text===P[t.source_file]);
  check(t.module+" runtime pin",runtimeSet.has(t.source_file));
  check(t.module+" exact audit names",same(t.expected_audits,before.targets[t.position-1].expected_audits));
 }
 const provider=plan.providers[0],wrapper=JSON.parse(f[provider.input_manifest_file]),originalInput=JSON.parse(providerFiles["INPUT_MANIFEST.json"]);
 check("one exact provider",plan.providers.length===1&&provider.id==="original656"&&provider.pairs===370);
 check("wrapper current digest",provider.input_manifest_sha256===id(f[provider.input_manifest_file]).sha256);
 check("wrapper distinct from internal provider manifest",provider.input_manifest_sha256!==id(providerFiles["INPUT_MANIFEST.json"]).sha256);
 check("wrapper files is array",Array.isArray(wrapper.files));
 check("wrapper exact40 rows",wrapper.files.length===40);
 check("wrapper exact40 internal pins",Object.keys(originalInput.files).length===40);
 check("wrapper two exact AST names",same(wrapper.python_asts,["copy_original656_selected370.py","historical_inventory_downloader.py"]));
 check("wrapper original provider manifest exact",same(["bytes","sha256","git_blob"].map(k=>wrapper.sealed_provider_input_manifest[k]),["bytes","sha256","git_blob"].map(k=>id(providerFiles["INPUT_MANIFEST.json"])[k])));
 for(const r of wrapper.files){
  const text=providerFiles[r.path],actual=typeof text==="string"?id(text):{},original=originalInput.files[r.path];
  check("provider "+r.path+" complete",typeof text==="string");
  for(const k of["bytes","sha256","git_blob"]){
   check("provider "+r.path+" actual "+k,actual[k]===r[k]);
   check("provider "+r.path+" sealed pin "+k,!!original&&original[k]===r[k]);
  }
 }
 for(const path of wrapper.python_asts)check("provider AST pinned "+path,wrapper.files.some(r=>r.path===path));
 check("provider all76 complete files",Object.keys(providerFiles).length===76);
 check("provider source e299 unchanged",id(providerFiles[provider.script]).git_blob==="e29990b072fa0ed3c320e2c8875b9fc21e24b4d6");
 check("provider specification a13e unchanged",id(providerFiles["copy656_spec.json"]).git_blob==="a13e1d1c25c4bebe757c391c2b89eb6370fecd09");
 check("provider consumer a28d unchanged",id(providerFiles["consumer_contract.json"]).git_blob==="a28d8f37886ff7e3c18e5829a2729c754b69d8bc");
 check("provider exact artifact",provider.receipt_expected.artifact_id===18009727194&&provider.receipt_expected.expected_zip_bytes===1367945465);
 check("provider exact proof bytes",provider.receipt_expected.selected_pair_bytes===306291128);
 check("provider exact total selected bytes",provider.receipt_expected.selected_bytes===866707706);
 check("provider exact opened body count",provider.receipt_expected.opened_archive_member_bodies===741);
 check("provider exact saved runtime suffix",provider.runtime_archive.archive_suffix==="p196_native656_original655_copy368/runtime/P196_Completion36_Runtime_51818078399.zip");
 check("provider copy/replay claims false",provider.receipt_expected.ready_for_new_proof_gate===false&&provider.receipt_expected.new_acceptance_claim===false);
 check("runtime provider transportID join",plan.runtime.transport.transport_artifact_id===provider.receipt_expected.artifact_id);
 check("runtime provider transportSHA join",plan.runtime.transport.transport_zip_sha256===provider.receipt_expected.actual_zip_sha256);
 check("no accepted recompile",plan.acceptance.recompile_accepted===false);
 check("no accepted checker replay",plan.acceptance.replay_accepted===false);
 check("current control peer complete",plan.current_control_logic_review.provider_peer_pending===false&&plan.current_control_logic_review.source_correction_requested===false);
 check("current provider peer complete",provider.peer.source_correction_requested===false&&provider.peer.checks_adopted_not_rerun===6844);
 for(const r of C.provisional_preservation){
  const text=f[r.retained_path];
  check("provisional101 retained "+r.original_path,typeof text==="string"&&text===P[r.original_path]);
 }
 check("exact101 provisional mappings",C.provisional_preservation.length===101);
 for(const r of built.inverse){
  const old=oldBy.get(r.old_path),now=by.get(r.current_path);
  check("old "+r.old_path+" preserved",!!old&&!!now&&["bytes","sha256","git_blob","mode","type"].every(k=>old[k]===now[k]));
 }
 check("whole1412 inverse cardinality",built.inverse.length===1412);
 check("old rows unique",oldBy.size===1412);
 check("new control paths unique",by.size===built.rows.length);
 for(const path of Object.keys(f))check("safe current path "+path,!path.startsWith("/")&&!path.split("/").includes(".."));
 for(const [path,text]of Object.entries(f)){
  const row=by.get(path),actual=id(text);
  check("complete current text row "+path,!!row&&["bytes","sha256","git_blob"].every(k=>row[k]===actual[k])&&row.mode==="100644"&&row.type==="blob");
 }
 return{schema:"p196-native657-final-attachment-semantic-binding-validation/v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,provider_native_compiler_checker_original_ref_calls:0,prior_reviews_adopted_not_rerun:true};
}