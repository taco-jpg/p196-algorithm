function validate656Final(x,H){
 const rows=[],ck=(name,pass)=>rows.push({name,pass:!!pass});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),id=t=>H.id(t),pick=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 const o=x.output,t=o.texts,p=JSON.parse(t["target_plan.json"]),pro=x.provisionalPlan,cm=new Map(o.controlRows.map(r=>[r.path,r])),old=new Map(x.oldRows.map(r=>[r.path,r]));
 ck("frozen base",o.construction.base_commit==="fdbcd772df26320fd09feb9b5c9253bd78643d60"&&o.construction.base_tree==="436ea7a76313dfaf52cccc2161accc95d8564c34");
 ck("fixed25 scope",p.targets.length===25&&p.targets.reduce((n,r)=>n+r.theorem_body_count,0)===287&&p.targets.reduce((n,r)=>n+r.expected_audits.length,0)===163&&p.targets.reduce((n,r)=>n+r.source_bytes,0)===715592);
 ck("current authority/provider",p.accepted_catalog_unchanged===705&&p.authority.accepted_pairs===368&&p.providers.length===1&&p.providers[0].id==="original655");
 const a=JSON.parse(JSON.stringify(p)),b=JSON.parse(JSON.stringify(pro));
 for(const q of [a,b]){delete q.status;delete q.current_control_logic_review;delete q.providers[0].peer;delete q.providers[0].author_packet.status;}
 ck("plan only reviewed attachment changes",eq(a,b));
 for(const path of ["run_new_targets.py","restore_runtime36.py"]){
  const final=t[path],before=x.provisionalTexts[path],line='PLAN_SHA = "'+id(t["target_plan.json"]).sha256+'"',oldLine='PLAN_SHA = "'+id(x.provisionalTexts["target_plan.json"]).sha256+'"';
  ck("one final plan pin "+path,final.split(line).length===2);
  ck("whole reviewed Python plus digest only "+path,final.replace(line,oldLine)===before);
 }
 ck("preflight byte-literal",t["validate_static.py"]===x.provisionalTexts["validate_static.py"]);
 ck("workflow manifest-only substitution",t["workflow.template.yml.txt"].replace(id(t["controls_manifest.json"]).sha256,"PENDING_FINAL_RUNTIME_MANIFEST_SHA256")===x.provisionalTexts["workflow.template.yml.txt"]);
 ck("no final manifest placeholder",!t["workflow.template.yml.txt"].includes("PENDING_FINAL_RUNTIME_MANIFEST_SHA256"));
 for(const target of p.targets){const r=cm.get(target.source_file);
  ck("target row "+target.position,!!r&&r.git_blob===target.source_git_blob&&r.sha256===target.source_sha256&&r.bytes===target.source_bytes);
  ck("target source review report "+target.position,cm.get(target.source_review.path)?.git_blob===target.source_review.git_blob);
 }
 ck("complete source peers retained",cm.has("adopted_peers/Q13_Env522_COMPLETE_PEER_MAP.json")&&cm.has("adopted_peers/EarlierPreimages_Root173_COMPLETE_PEER_MAP.json"));
 ck("Root36 exact",cm.get("adopted_peers/Q13_Root36_adoption.json")?.git_blob==="364790375bffde8ce6c0cf4586472fb157da699f");
 ck("all1339 predecessor rows",x.oldRows.length===1339&&o.inverse.length===1339);
 const im=new Map(o.inverse.map(r=>[r.old_path,r]));
 for(const r of x.oldRows){const z=im.get(r.path),q=z&&cm.get(z.current_preserved_path);
  ck("old inverse row "+r.path,!!z&&eq(pick(z),pick(r))&&z.mode===r.mode);
  ck("preserved old actual bytes "+r.path,!!q&&eq(pick(q),pick(r))&&q.mode===r.mode);
 }
 const immutableHistory=new Map((x.immutableHistoryRows||[]).map(r=>[r.path,r]));
 const permittedMetadata=["root_authority/ROOT_SCOPE.json","root_authority/ROOT_CURRENT_TARGET_RECORDS.json","inherited_workflow_inventory.json","source_selection.json","README.md","runtime_provider_metadata.json","MANIFEST.json","BINDING.json"];
 ck("exact eight immutable metadata histories",immutableHistory.size===8&&[...immutableHistory.values()].every(r=>permittedMetadata.includes(r.original_path)));
 for(const h of o.overwrites){const oldText=t[h.preserved_path],known=immutableHistory.get(h.preserved_path);if(typeof oldText==="string")ck("complete overwritten old text "+h.old_path,eq(id(oldText),pick(h.identity)));else ck("authenticated immutable old metadata "+h.old_path,!!known&&known.original_path===h.old_path&&eq(pick(known),pick(h.identity))&&known.mode===h.identity.mode&&permittedMetadata.includes(h.old_path)&&h.preservation_kind==="AUTHENTICATED_ACTUAL_METADATA_BLOB");}
 for(const [path,text]of Object.entries(t)){const r=cm.get(path);ck("current complete text "+path,!!r&&eq(id(text),pick(r))&&r.mode==="100644"&&r.type==="blob");}
 const mf=JSON.parse(t["MANIFEST.json"]),bf=JSON.parse(t["BINDING.json"]),rm=JSON.parse(t["controls_manifest.json"]);
 const expectedManifest=o.controlRows.filter(r=>!["MANIFEST.json","BINDING.json"].includes(r.path)),expectedBinding=o.controlRows.filter(r=>r.path!=="BINDING.json");
 ck("global manifest exact inventory",eq(mf.files,expectedManifest));
 ck("global binding exact inventory",eq(bf.files,expectedBinding));
 ck("manifest binding",eq(pick(bf.manifest),id(t["MANIFEST.json"])));
 ck("full report binding",eq(pick(bf.report),id(t["author_evidence/native656_AUTHOR_REPORT.json"])));
 ck("report actual path",bf.report.path==="author_evidence/native656_AUTHOR_REPORT.json");
 ck("current primaries bound",Object.entries(bf.primary_subjects).every(([path,r])=>eq(r,id(t[path]))));
 const runtimeRows=new Map(rm.files.map(r=>[r.path,r]));
 ck("runtime manifest no duplicates",runtimeRows.size===rm.files.length);
 for(const r of rm.files)ck("runtime input "+r.path,!!cm.get(r.path)&&eq(pick(cm.get(r.path)),pick(r)));
 for(const r of x.oldRuntimeRows)ck("old runtime input retained "+r.path,runtimeRows.has(r.path));
 for(const target of p.targets)ck("runtime includes current target "+target.position,runtimeRows.get(target.source_file)?.git_blob===target.source_git_blob);
 ck("runtime correct provider wrapper",eq(rm.provider_input_manifests,["provider_inputs/original655.json"]));
 ck("runtime excludes cycles",!runtimeRows.has("controls_manifest.json")&&!runtimeRows.has("workflow.template.yml.txt")&&!runtimeRows.has("MANIFEST.json")&&!runtimeRows.has("BINDING.json"));
 ck("runtime six exact AST inputs",eq(rm.python_asts,["run_new_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"]));
 const pm=new Map(o.providerRows.map(r=>[r.path,r])),pi=JSON.parse(t["provider_inputs/original655.json"]);
 ck("provider whole138 retained",pm.size===138&&Object.keys(x.providerFiles).length===138&&o.providerRows.length===138);
 for(const r of o.providerRows)ck("provider exact complete text "+r.path,eq(id(x.providerFiles[r.path]),pick(r)));
 ck("provider39 inputs",pi.files.length===39&&id(t["provider_inputs/original655.json"]).sha256===p.providers[0].input_manifest_sha256);
 for(const r of pi.files)ck("provider selected input "+r.path,!!pm.get(r.path)&&eq(pick(pm.get(r.path)),pick(r)));
 ck("runtime counters zero",[rm.compiler_calls,rm.checker_calls,rm.provider_calls,rm.ref_actions].every(v=>v===0));
 ck("outer counters zero",Object.values(bf.actions).every(v=>v===0));
 ck("native pending",o.report.source_native_status==="SOURCE_REVIEWED_COMPILATION_PENDING");
 const c=o.construction,entryMap=new Map(c.entries.map(r=>[r.path,r]));
 ck("construction unique",entryMap.size===c.entries.length);
 ck("construction exact counts",c.counts.controls===o.controlRows.length&&c.counts.provider===138&&c.counts.workflow===1&&c.counts.total===o.controlRows.length+139&&c.entries.length===c.counts.total);
 for(const e of c.entries){let expected;
  if(e.section==="controls"){expected=cm.get(e.relative_path);ck("control full destination "+e.relative_path,e.path===c.control_prefix+"/"+e.relative_path);}
  else if(e.section==="provider"){expected=pm.get(e.relative_path);ck("provider full destination "+e.relative_path,e.path===c.provider_prefix+"/"+e.relative_path);}
  else{expected={...id(t["workflow.template.yml.txt"]),mode:"100644",type:"blob"};ck("sole workflow destination",e.section==="workflow"&&e.path===c.workflow_path);}
  ck("destination complete identity "+e.path,!!expected&&eq(pick(e),pick(expected))&&e.mode===expected.mode&&e.type==="blob");
  ck("canonical destination "+e.path,!e.path.startsWith("/")&&!e.path.split("/").some(p=>p===".."||p==="."||p==="")&&!e.path.includes("\\\\"));
  if(e.locator.kind==="ACTUAL_NATIVE655_REUSED_BLOB"){const prior=old.get(e.locator.old_relative_path);ck("exact reused locator "+e.path,!!prior&&prior.git_blob===e.git_blob&&prior.bytes===e.bytes&&prior.sha256===e.sha256&&e.locator.old_control_tree===x.oldTree);}
  else if(e.locator.kind==="COMPLETE_CURRENT_TEXT")ck("current text locator "+e.path,typeof t[e.locator.text_key]==="string"&&id(t[e.locator.text_key]).git_blob===e.git_blob&&e.locator.actual_object_claim===false);
  else ck("provider author locator "+e.path,e.locator.kind==="COMPLETE_COPY368_AUTHOR_FILE"&&e.locator.author_file_path===e.relative_path&&id(x.providerFiles[e.relative_path]).git_blob===e.git_blob);
 }
 return{schema:"p196-native656-final-author-binding-validation/v1",checks:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,subject_execution:false};
}
