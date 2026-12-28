function validateNative647Recovered(d,H,final=false){
 const checks=[],eq=(a,b)=>{if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>eq(x,b[i]));const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&eq(a[k],b[k]));};
 const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error("Native647 binding: "+name);};
 const n=d.state,p=n.plan,o=n.o,r=n.r,old=d.oldPlan,core=JSON.parse(o["core678.json"]),cl=JSON.parse(o["accepted345_closure.json"]),cat=JSON.parse(o["provider_catalog.json"]),rows=cat.providers.original646,oldCore=JSON.parse(d.providerFiles["history/core677.json"]),sel=JSON.parse(d.providerFiles["selected345_pairs.json"]);
 const A=new Map(core.pairs.map((x,i)=>[x.module,{...x,ordinal:i+1}])),used=new Set(),prior=new Set(),reach=new Set(),hashCache={};function id(path){if(!hashCache[path])hashCache[path]=H.id(o[path]);return hashCache[path];}
 ck("Root145 sole base",p.base_authority.commit==="29f1f7e6d9c4a424612892c3e19a256cf1e2af4f"&&p.base_authority.tree==="1a369b21887dfa180e89c259f78fd927813a7792");
 ck("exact core678",core.accepted_count===678&&core.pairs.length===678&&A.size===678&&id("core678.json").sha256===p.authority.core_sha256);
 ck("all677 previous tuples literal",eq(core.pairs.slice(0,677),oldCore.pairs));
 ck("Root closure pin",id("accepted345_closure.json").sha256===p.authority.closure_sha256);
 ck("345 exact selected order",rows.length===345&&cl.pairs.length===345&&eq(rows,sel));
 ck("scope47/517/307/1181120",p.targets.length===47&&p.targets.reduce((x,t)=>x+t.theorem_body_count,0)===517&&p.targets.reduce((x,t)=>x+t.expected_audits.length,0)===307&&p.targets.reduce((x,t)=>x+t.source_bytes,0)===1181120);
 for(let i=0;i<rows.length;i++){const x=rows[i],a=A.get(x.module),c=cl.pairs[i];
  ck("selected ordinal "+i,a&&a.ordinal===x.ordinal&&c.ordinal===x.ordinal);
  ck("unique selected "+i,!used.has(x.module));
  for(const k of ["module","imports","source_sha256","object_sha256"]){ck("current tuple "+i+"/"+k,eq(x[k],a[k]));ck("closure tuple "+i+"/"+k,eq(c[k],a[k]));}
  for(const dep of x.imports.filter(y=>y.startsWith("P196.")))ck("prior dependency "+i+"/"+dep,used.has(dep));used.add(x.module);
  for(const kind of ["source","object"]){const m=x[kind],ext=kind==="source"?".lean":".olean";
   ck("relative "+i+"/"+kind,m.relative===x.module.replaceAll(".","/")+ext);
   ck("actual staged suffix "+i+"/"+kind,m.archive_suffix==="p196_native646_middle_fifteen/lean/"+m.relative);
   ck("member hash "+i+"/"+kind,m.sha256===a[kind+"_sha256"]);
   ck("unobserved "+i+"/"+kind,m.full_archive_member===null&&m.crc32===null&&m.archive_mode===null&&m.mode==="0444");
  }
 }
 const oldRows=JSON.parse(d.providerFiles["original646_provider_catalog.json"]).providers.original645;
 ck("old344 plus678",eq(rows.slice(0,344).map(x=>x.module),oldRows.map(x=>x.module))&&rows[344].ordinal===678&&rows[344].module===old.targets[0].module);
 for(let i=0;i<344;i++)for(const k of ["source","object"])ck("old selected bytes "+i+"/"+k,rows[i][k].bytes===oldRows[i][k].bytes);
 ck("new678 exact byte sizes",rows[344].source.bytes===26635&&rows[344].object.bytes===2323464);
 ck("274013192 proof bytes",rows.reduce((v,x)=>v+x.source.bytes+x.object.bytes,0)===274013192);
 const audit=JSON.parse(o["audits/native647_qualification_table.json"]);ck("307 unique audits",audit.bindings.length===307&&new Set(audit.bindings.map(x=>x.global_name)).size===307);
 function visit(m){if(!m.startsWith("P196.")||reach.has(m))return;ck("accepted import "+m,A.has(m));reach.add(m);for(const x of A.get(m).imports)visit(x);}
 for(let i=0;i<p.targets.length;i++){const t=p.targets[i],b=old.targets[i+1],ri=r[t.source_file];
  ck("target position/order "+i,t.position===i+1&&t.previous_native646_position===i+2&&t.module===b.module);
  ck("target not accepted "+i,!A.has(t.module)&&!prior.has(t.module));
  ck("source exact current identity "+i,ri&&ri.bytes===t.source_bytes&&ri.sha256===t.source_sha256&&ri.git_blob===t.source_git_blob);
  ck("imports literal "+i,eq(t.direct_imports,b.direct_imports));
  ck("audit names literal "+i,eq(t.expected_audits,b.expected_audits));
  ck("reviewed body count literal "+i,t.theorem_body_count===b.theorem_body_count);
  ck("audit source bindings "+i,eq(audit.bindings.filter(x=>x.module===t.module).map(x=>x.global_name),t.expected_audits));
  const sr=t.source_review;ck("complete source peer "+i,!!r[sr.path]&&r[sr.path].bytes===sr.bytes&&r[sr.path].sha256===sr.sha256);
  if(i)ck("other46 source bytes literal "+i,ri.bytes===b.source_bytes&&ri.sha256===b.source_sha256&&ri.git_blob===b.source_git_blob);
  else ck("Cap183 repaired source exact",id(t.source_file).git_blob==="5e5a2ed4884a5a0d06d6d861bc22593bfa7e8a5b");
  for(const dep of t.direct_imports)if(dep.startsWith("P196.")&&!prior.has(dep))visit(dep);prior.add(t.module);
 }
 ck("minimal345 closure",reach.size===345&&[...reach].every(x=>used.has(x)));
 ck("accepted Following absent current source folder",!r[old.targets[0].source_file]);
 ck("native resource guards literal",eq(p.resources,old.resources));
 ck("strict success verifier literal",n.functions.find(x=>x.name==="verify_success").changed===false);
 ck("29 functions/7 changed",n.functions.length===29&&n.functions.filter(x=>x.changed).length===7);
 for(const x of n.python_delta){ck(x.path+" full inverse",x.whole_inverse_exact);ck(x.path+" full forward",x.whole_forward_exact);}
 for(const x of n.primary_finalization_delta)ck(x.path+" preliminary exact inverse",x.whole_inverse_exact&&x.whole_forward_exact);
 for(const path of ["run_new_targets.py","restore_runtime36.py"])ck(path+" final plan SHA",o[path].includes('PLAN_SHA = "'+id("target_plan.json").sha256+'"'));
 ck("final core SHA",o["run_new_targets.py"].includes('CORE_SHA = "'+id("core678.json").sha256+'"'));
 const pp=p.providers[0],consumer=JSON.parse(d.providerFiles["consumer_contract.json"]),pm=JSON.parse(o[pp.input_manifest_file]);
 ck("single provider",p.providers.length===1&&pp.id==="original646");
 ck("exact receipt expectation",eq(pp.receipt_expected,consumer.receipt_expected)&&eq(pp.zero_counters,consumer.zero_counters)&&eq(pp.runtime_archive,consumer.runtime_archive));
 ck("provider complete peer",pp.peer.status==="COMPLETE_CAP10759_INDEPENDENT_PROVIDER_PEER_ROOT_ADOPTED");
 ck("provider input wrapper",id(pp.input_manifest_file).sha256===pp.input_manifest_sha256&&eq(pm.python_asts,["copy_original646_selected345.py","historical_inventory_downloader.py"]));
 for(const x of pm.files){const z=H.id(d.providerFiles[x.path]);ck("provider input "+x.path,z.bytes===x.bytes&&z.sha256===x.sha256&&z.git_blob===x.git_blob);}
 ck("source catalog hash",id("provider_catalog.json").sha256===p.provider_catalog.sha256);
 for(const [key,val]of Object.entries(old.runtime).filter(([k])=>k!=="transport"))ck("runtime identity "+key,eq(p.runtime[key],val));
 for(const path of ["trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"])ck(path+" literal actual blob",r[path].git_blob===d.oldRefs[path].git_blob&&r[path].sha256===d.oldRefs[path].sha256);
 ck("exact current native counts",["== 678","== 345","== 47","== 307","== 690","== 274013192","<= 1177848081",">= 2079386715"].every(x=>o["run_new_targets.py"].includes(x)));
 ck("current post-binding flags",o["run_new_targets.py"].includes("all345_provider_pairs_runtime_zip_and_receipts_unchanged")&&o["run_new_targets.py"].includes("all345_and47_sources_tools_and_verified_prefix_unchanged"));
 for(const x of d.actualOld){const z=d.oldRefs[x.path];ck("actual predecessor "+x.path,z&&z.git_blob===x.sha&&z.bytes===x.size&&x.mode==="100644");}
 const gate=d.workflowGate;ck("Root73 gate exact base",gate.base_commit===p.base_authority.commit&&gate.base_tree===p.base_authority.tree&&gate.branch===p.activation_branch&&gate.actual_base_github==="60bc2b9aa698e41171e916fc1798d62a20209b2f");
 const inv=JSON.parse(o["inherited_workflow_inventory.json"]);ck("71 workflow count",inv.files.length===71&&gate.effects.length===71);for(const x of inv.files){const g=gate.effects.find(y=>y.path===x.path);ck("inherited trigger "+x.path,g&&g.actual_git===x.sha&&!g.broad_push&&!g.new_branch_matches);}
 ck("current workflow branch/attempt",o["workflow.template.yml.txt"].includes("refs/heads/"+p.activation_branch)&&o["workflow.template.yml.txt"].includes("github.run_attempt == 1"));
 ck("only one upload exclusion",(o["workflow.template.yml.txt"].match(/^\s+!\$\{\{ runner.temp \}\}/gm)||[]).length===1&&eq(p.upload_only_exclusions,["p196_native647_original646_copy345/P196_Original646_52118158170.zip"])&&o["workflow.template.yml.txt"].includes(p.upload_only_exclusions[0]));
 if(final){const manifest=JSON.parse(o["controls_manifest.json"]);for(const x of manifest.files)ck("manifest "+x.path,!!r[x.path]&&["bytes","sha256","git_blob"].every(k=>r[x.path][k]===x[k]));ck("manifest workflow SHA",o["workflow.template.yml.txt"].includes("--manifest-sha "+id("controls_manifest.json").sha256));ck("six control ASTs",eq(manifest.python_asts,["run_new_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"]));}
 return {schema:"p196-native647-recovered-author-static-validation/v1",status:"PASS",stage:final?"FINAL":"PRELIMINARY",summary:{checks:checks.length,passed:checks.length,failed:0,targets:47,bodies:517,audits:307,source_bytes:1181120,accepted_inputs:345},checks,scope_note:"All checks are text/metadata/inverse bindings. Other46 source body/audit counts use exact unchanged blobs and completed full reviews; no accepted proof or inherited mathematical review is rerun. Historical unsealed12021 is not counted.",executions:{provider:0,native:0,compiler:0,checker:0,executor:0,original_endpoint:0,ref:0}};
}
