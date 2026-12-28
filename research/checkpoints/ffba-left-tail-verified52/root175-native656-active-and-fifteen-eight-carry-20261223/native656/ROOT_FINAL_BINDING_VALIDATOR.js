function verifyRoot656Final(x,H){
const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),idEq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v, same=(a,b)=>eq(norm(a),norm(b));
const p=x.packet,f=p.files,c=x.construction,ids=x.ids,rows=new Map(c.control_rows.map(r=>[r.path,r])),old=new Map(x.oldRows.map(r=>[r.path,r])),prov=x.provisional.files,plan=JSON.parse(f["target_plan.json"]),pro=JSON.parse(prov["target_plan.json"]);
C("frozen Root171 commit",c.base_commit==="fdbcd772df26320fd09feb9b5c9253bd78643d60");
C("frozen Root171 tree",c.base_tree==="436ea7a76313dfaf52cccc2161accc95d8564c34");
C("complete final construction literal",same(c,p.construction));
C("full26-part transport authenticated",x.transportComplete===true&&x.whole.bytes===23031592&&x.whole.sha256==="7dfbb886a4bbae13defedd6cae1a301e4cb78856481bccb919063208db94f65c");
C("84 complete current texts",Object.keys(f).length===84&&Object.keys(ids).length===84);
C("1412 unique controls",rows.size===1412&&c.control_rows.length===1412);
for(const [path,id] of Object.entries(ids))C("current complete text "+path,idEq(id,rows.get(path)));
for(const r of p.complete_current_text_bindings)C("current author binding "+r.path,idEq(r,ids[r.path]));
C("84 exact author bindings",p.complete_current_text_bindings.length===84&&new Set(p.complete_current_text_bindings.map(r=>r.path)).size===84);
C("all1339 predecessor rows",old.size===1339&&c.old_inverse.length===1339);
for(const r of c.old_inverse){C("exact predecessor identity "+r.old_path,idEq(r,old.get(r.old_path)));C("preserved predecessor destination "+r.old_path,idEq(r,rows.get(r.current_preserved_path)));}
const permitted=["root_authority/ROOT_SCOPE.json","root_authority/ROOT_CURRENT_TARGET_RECORDS.json","inherited_workflow_inventory.json","source_selection.json","README.md","runtime_provider_metadata.json","MANIFEST.json","BINDING.json"];
const hist=new Map(p.authenticated_immutable_metadata_histories.map(r=>[r.path,r]));
C("eight authenticated historical metadata rows",hist.size===8&&[...hist.values()].every(r=>permitted.includes(r.original_path)&&idEq(r,old.get(r.original_path))&&r.actual_git_blob===r.git_blob));
C("17 overwritten predecessors preserved",c.old_overwrites.length===17);
for(const r of c.old_overwrites){const h=hist.get(r.preserved_path);C("complete overwritten source or authenticated metadata "+r.old_path,typeof f[r.preserved_path]==="string"?idEq(ids[r.preserved_path],r.identity):!!h&&h.original_path===r.old_path&&idEq(h,r.identity));}
const a=JSON.parse(JSON.stringify(plan)),b=JSON.parse(JSON.stringify(pro));
for(const q of [a,b]){delete q.status;delete q.current_control_logic_review;delete q.providers[0].peer;delete q.providers[0].author_packet.status;}
C("reviewed executable plan unchanged",same(a,b));
for(const path of ["run_new_targets.py","restore_runtime36.py"]){const nl='PLAN_SHA = "'+ids["target_plan.json"].sha256+'"',ol='PLAN_SHA = "'+H.id(prov["target_plan.json"]).sha256+'"';C("sole final PLAN_SHA substitution "+path,f[path].split(nl).length===2&&f[path].replace(nl,ol)===prov[path]);}
C("preflight literal reviewed source",f["validate_static.py"]===prov["validate_static.py"]);
C("sole workflow manifest substitution",f["workflow.template.yml.txt"].replace(ids["controls_manifest.json"].sha256,"PENDING_FINAL_RUNTIME_MANIFEST_SHA256")===prov["workflow.template.yml.txt"]);
C("exact dedicated activation branch",plan.activation_branch==="ci/ffba-middle-fifteen-native656-20261223");
C("25 distinct targets",plan.targets.length===25&&new Set(plan.targets.map(t=>t.module)).size===25&&plan.targets.every((t,i)=>t.position===i+1));
C("287 bodies 163 audits 715592 source bytes",plan.targets.reduce((n,t)=>n+t.theorem_body_count,0)===287&&plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===163&&plan.targets.reduce((n,t)=>n+t.source_bytes,0)===715592);
const core=JSON.parse(f["core705.json"]),closure=JSON.parse(f["accepted368_closure.json"]),coreMap=new Map(core.pairs.map((r,i)=>[r.module,{...r,ordinal:i+1}]));
C("accepted core705 unchanged",ids["core705.json"].git_blob==="20d1532f140a0457e4e7139c34bd53503d79af5f"&&core.accepted_count===705&&core.pairs.length===705);
C("368 selected accepted pairs",closure.pairs.length===368&&closure.accepted_pairs===368&&new Set(closure.pairs.map(r=>r.module)).size===368);
for(const r of closure.pairs)C("literal accepted tuple "+r.module,same(r,coreMap.get(r.module)));
C("selected new prior accepted701 only",closure.pairs.filter(r=>r.ordinal>700).length===1&&closure.pairs.some(r=>r.ordinal===701));
for(const t of plan.targets){const r=rows.get(t.source_file);C("exact target source "+t.position,r&&r.git_blob===t.source_git_blob&&r.sha256===t.source_sha256&&r.bytes===t.source_bytes);C("target is not accepted replay "+t.position,!coreMap.has(t.module));C("full source review bound "+t.position,idEq(t.source_review,rows.get(t.source_review.path)));}
const mf=JSON.parse(f["MANIFEST.json"]),bf=JSON.parse(f["BINDING.json"]),rm=JSON.parse(f["controls_manifest.json"]);
C("global1410 manifest",mf.files.length===1410&&same(mf.files,c.control_rows.filter(r=>!["MANIFEST.json","BINDING.json"].includes(r.path))));
C("global1411 binding",bf.files.length===1411&&same(bf.files,c.control_rows.filter(r=>r.path!=="BINDING.json")));
C("1044 runtime inputs",rm.files.length===1044&&new Set(rm.files.map(r=>r.path)).size===1044);
for(const r of rm.files)C("bound runtime input "+r.path,idEq(r,rows.get(r.path)));
C("manifest has no control cycles",rm.files.every(r=>!["controls_manifest.json","workflow.template.yml.txt","MANIFEST.json","BINDING.json"].includes(r.path)));
const provider=new Map(c.provider_rows.map(r=>[r.path,r])),custody=new Map(x.providerCustody.files.map(r=>[r.path,r])),pb=JSON.parse(f["provider_authority/Copy368_AUTHOR_BINDING.json"]);
C("138 actual provider files",provider.size===138&&custody.size===138);
for(const [path,r] of provider){const q=custody.get(path);C("actual provider custody "+path,idEq(r,q)&&q.actual_git_blob===r.git_blob);}
C("136 complete provider author payload bindings",Object.keys(pb.files).length===136);for(const [path,r] of Object.entries(pb.files))C("adopted complete provider author binding "+path,idEq(r,provider.get(path)));C("provider binding itself exact",idEq(ids["provider_authority/Copy368_AUTHOR_BINDING.json"],provider.get("BINDING.json")));
C("provider Root33 full-review adoption literal",f["adopted_peers/Copy368_Root33_adoption.json"]===x.root33);
C("runtime Env7515 report literal",f["adopted_peers/native656_Env7515_REPORT.json"]===x.env7515);
C("only original655 provider",plan.providers.length===1&&plan.providers[0].id==="original655");
const pi=JSON.parse(f["provider_inputs/original655.json"]);C("39 provider executable inputs",pi.files.length===39&&ids["provider_inputs/original655.json"].sha256===plan.providers[0].input_manifest_sha256);for(const r of pi.files)C("exact provider executable input "+r.path,idEq(r,provider.get(r.path)));
const entries=new Map(c.entries.map(r=>[r.path,r]));C("1551 unique candidate entries",entries.size===1551&&c.entries.length===1551);
for(const e of c.entries){const r=e.section==="controls"?rows.get(e.relative_path):e.section==="provider"?provider.get(e.relative_path):ids["workflow.template.yml.txt"];C("complete candidate identity "+e.path,idEq(e,r)&&e.mode==="100644"&&e.type==="blob");C("canonical exact candidate destination "+e.path,e.path===(e.section==="controls"?c.control_prefix+"/"+e.relative_path:e.section==="provider"?c.provider_prefix+"/"+e.relative_path:c.workflow_path)&&!e.path.startsWith("/")&&!e.path.split("/").some(v=>["",".",".."].includes(v)));if(e.locator.kind==="ACTUAL_NATIVE655_REUSED_BLOB")C("literal inherited actual locator "+e.path,idEq(e,old.get(e.locator.old_relative_path)));else if(e.locator.kind==="COMPLETE_CURRENT_TEXT")C("full current locator "+e.path,idEq(e,ids[e.locator.text_key]));else C("full provider custody locator "+e.path,e.locator.kind==="COMPLETE_COPY368_AUTHOR_FILE"&&idEq(e,custody.get(e.locator.author_file_path)));}
const ag=JSON.parse(p.final_author_binding_gate.complete_text);C("11325 author checks complete",ag.checks===11325&&ag.passed===11325&&ag.failed.length===0&&ag.rows.length===11325&&ag.rows.every(r=>r.pass));C("full author gate identity",idEq(H.id(p.final_author_binding_gate.complete_text),p.final_author_binding_gate.identity));
C("original655 closed permanently",x.closedThrough===655);C("no controls claim compiler success",JSON.parse(f["author_evidence/native656_AUTHOR_REPORT.json"]).source_native_status==="SOURCE_REVIEWED_COMPILATION_PENDING");
return {schema:"p196-root-native656-complete-final-binding-gate/v1",status:checks.every(r=>r.pass)?"PASS_FINAL_BINDINGS_ACTUAL_TREE_AND_ENV_FINAL_GATE_PENDING":"FAIL",checks_count:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass),checks,base_commit:c.base_commit,base_tree:c.base_tree,complete_current_texts:84,controls:1412,provider:138,workflow:1,targets:25,accepted_pairs:368,originals_closed_through:655,accepted_proof_replay:false,native_execution:false};
}