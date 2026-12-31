"use strict";
function reviewFinalSeal(X,H){
 const checks=[],ck=(id,v)=>checks.push({id,passed:!!v}),J=k=>JSON.parse(X[k]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob}),pin=(s,p)=>eq(norm(H.pin(s)),norm(p));
 const M=J("final_manifest"),MP=J("final_map"),OLD=J("ref/manifest"),OM=new Map(OLD.files.map(r=>[r.relative_path,r]));
 const V=J("v2/controls/config.json"),VM=new Map(M.files.map(r=>[r.relative_path,r]));
 ck("seal.exact_manifest",H.pin(X.final_manifest).blob==="502b42e9edcd965802de4f87431d4bd60075e7af");
 ck("seal.exact_map",H.pin(X.final_map).blob==="70f8079a3e23aa49c91474493b32cdfd3cfa309c");
 ck("seal.count",M.files.length===124&&VM.size===124);
 ck("seal.manifest_map",pin(X.final_manifest,MP.manifest));
 ck("seal.map_rows",eq(MP.files.filter(r=>r.relative_path!=="controls/manifest.json"),M.files));
 ck("seal.workspace",MP.workspace+"/stage"===V.persistent_evidence_root);
 ck("seal.native_zero",MP.native_actions===0);
 ck("seal.readiness",pin(X["v2/readiness.json"],MP.readiness));
 const chosen=new Map(["README.md","controls/common.py","controls/config.json","controls/ram_guard.py","controls/scope_authority.py","stage/restoration.json","readiness.json","closure_metadata_correction.json"].map(p=>[p,"v2/"+p]));
 chosen.set("readiness_attempt01.json","v2/readiness.json");
 const historical=new Map([["README.md","README.md"],["controls/common.py","controls/common.py"],["controls/config.json","controls/config.json"],["controls/manifest.json","ref/manifest"],["controls/ram_guard.py","controls/ram_guard.py"],["controls/scope_authority.py","controls/scope_authority.py"],["path_map.json","ref/path_map"],["readiness.json","readiness.json"],["readiness_attempt01.json","readiness_attempt01.json"],["readiness_attempt02.json","readiness.json"]].map(([p,k])=>["history/sealed_v1/"+p,k]));
 for(const r of M.files){
  const p=r.relative_path;
  ck("seal.path."+p,!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").includes(".."));
  if(chosen.has(p))ck("seal.selected."+p,pin(X[chosen.get(p)],r));
  else if(historical.has(p))ck("seal.history."+p,pin(X[historical.get(p)],r));
  else ck("seal.unchanged."+p,OM.has(p)&&eq(norm(r),norm(OM.get(p))));
 }
 const removed=OLD.files.filter(r=>!VM.has(r.relative_path));
 ck("seal.only_relocated_old_attempt",removed.length===1&&removed[0].relative_path==="readiness_attempt02.json"&&eq(norm(removed[0]),norm(VM.get("history/sealed_v1/readiness_attempt02.json"))));
 ck("seal.scope",M.existing_accepted_providers===128&&M.new_targets===3&&M.graph_nodes===131&&M.full_theorem_assertions===7&&M.definition_signatures===1&&M.definition_body_assertions===1&&M.axiom_endpoint_count===8&&M.new_required_actions===12);
 ck("seal.no_old_actions",M.accepted_dependency_compilations===0&&M.accepted_dependency_replays===0);
 ck("seal.launch_pin",MP.command==="taskset -c 7 python3 -B "+MP.workspace+"/controls/run_pair.py "+H.pin(X.final_manifest).sha256);
 return {schema:"p196.root121.final-seal-independent-review.v1",status:checks.every(c=>c.passed)?"PASS_FINAL_SELECTED_SEAL_NATIVE_PENDING":"FAIL_FINAL_SELECTED_SEAL",passed:checks.filter(c=>c.passed).length,failed:checks.filter(c=>!c.passed).length,checks,manifest:H.pin(X.final_manifest),control_map:H.pin(X.final_map),native_actions:0,scope:"Only final seal identity and mapping to previously reviewed exact v1/v2 bodies; no repeated mathematics, host preparation or provider proof execution."};
}
