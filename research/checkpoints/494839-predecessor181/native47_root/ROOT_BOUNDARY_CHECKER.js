function verifyNative47Boundary(load,H) {
 const b=load("cp181_native_boundary"), c=load("cp181_native_cfg"), m=load("cp181_native_manifest"), ix=load("cp180_successor_index"), inv=load("cp181_native_path_inventory");
 const checks=[]; function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pin3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const get=s=>{const t=load("cp181_blob_"+s)??load("cp180_blob_"+s);check("full text available "+s,typeof t==="string");return t;};
 const pin=p=>check("whole text identity "+p.git_blob,same(pin3(H.pin(get(p.git_blob))),pin3(p)));
 const canon=t=>t.tree.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha})).sort((a,b)=>a.path.localeCompare(b.path));
 const cc=load("cp181_native_candidate_commit"),sc=load("cp181_native_stage_commit");
 check("exact candidate commit/tree",cc.sha===b.candidate.commit&&cc.tree.sha===b.candidate.tree);
 check("candidate sole exact source parent",cc.parents.length===1&&cc.parents[0].sha===b.source_stage.commit);
 check("exact source stage",sc.sha===b.source_stage.commit&&sc.tree.sha===b.source_stage.tree);
 for(const q of b.unchanged_ancestor_boundaries){
  const suffix=q.path===""?"root":q.path.replaceAll("/","_");
  const a=load("cp181_native_stage_"+suffix),z=load("cp181_native_candidate_"+suffix);
  check("untruncated ancestor "+q.path,a?.truncated===false&&z?.truncated===false);
  check("exact ancestor identities "+q.path,a.sha===q.before&&z.sha===q.after);
  const outside=t=>canon(t).filter(x=>!q.allowed_children.includes(x.path));
  check("all unchanged siblings "+q.path,same(outside(a),outside(z))&&outside(a).length===q.unchanged_siblings);
 }
 const a=load("cp181_native_stage_owned"),z=load("cp181_native_candidate_owned"),old=load("cp181_native_old_owned");
 for(const [name,t] of [["stage",a],["candidate",z],["old",old]])check("untruncated owned "+name,t.truncated===false);
 check("owned candidate tree exact",z.sha===b.candidate.owned_tree);
 const leaves=t=>t.tree.filter(x=>x.type==="blob"),zl=leaves(z),al=leaves(a),ol=leaves(old);
 check("owned leaf counts",zl.length===176&&al.length===143&&ol.length===175);
 const zm=new Map(zl.map(x=>[x.path,x]));
 check("complete owned boundary no duplicates",b.owned_files.length===176&&new Set(b.owned_files.map(x=>x.path)).size===176);
 for(const f of b.owned_files){const x=zm.get(f.path);check("owned identity "+f.path,!!x&&x.sha===f.git_blob&&x.size===f.bytes&&x.mode===f.mode&&x.type===f.type);}
 check("complete frozen index count",ix.files.length===175&&new Set(ix.files.map(x=>x.path)).size===175);
 for(const f of ix.files){const x=zm.get(f.path);check("index identity "+f.path,!!x&&x.sha===f.git_blob&&x.size===f.bytes&&x.mode===f.mode&&x.type===f.type);}
 const indexPath="author/FINAL_CANDIDATE_INDEX.json";
 check("index own identity",zm.get(indexPath)?.sha===b.candidate_index.git_blob&&zm.get(indexPath)?.size===b.candidate_index.bytes);pin(b.candidate_index);
 const prefix=b.candidate.owned_prefix+"/",wfPath=b.actual_workflow.path,wfName=wfPath.split("/").at(-1);
 const stageMap=new Map(al.map(x=>[prefix+x.path,x])),newMap=new Map(zl.map(x=>[prefix+x.path,x]));
 const stageW=load("cp181_native_stage_.github_workflows").tree.find(x=>x.path===wfName),newW=load("cp181_native_candidate_.github_workflows").tree.find(x=>x.path===wfName);
 if(stageW)stageMap.set(wfPath,stageW);newMap.set(wfPath,newW);
 check("actual workflow pin",newW?.sha===b.actual_workflow.git_blob&&newW?.size===b.actual_workflow.bytes);
 const added=[],modified=[],deleted=[];
 for(const [path,x]of newMap){const y=stageMap.get(path);if(!y)added.push(path);else if(x.sha!==y.sha||x.mode!==y.mode||x.type!==y.type)modified.push(path);}
 for(const [path]of stageMap)if(!newMap.has(path))deleted.push(path);
 check("exact34 additions",same(added.sort(),b.exact_diff.added.map(x=>x.path).sort())&&added.length===34);
 check("exact2 modifications",same(modified.sort(),b.exact_diff.modified.map(x=>x.path).sort())&&modified.length===2);
 check("no deletions",deleted.length===0&&b.exact_diff.deleted.length===0);
 for(const f of b.exact_diff.added){const x=newMap.get(f.path);check("added leaf pin "+f.path,x?.sha===f.git_blob&&x?.size===f.bytes);pin(f);}
 for(const f of b.exact_diff.modified){check("modified old pin "+f.path,stageMap.get(f.path)?.sha===f.before.git_blob);check("modified new pin "+f.path,newMap.get(f.path)?.sha===f.after.git_blob);pin(f.after);}
 const om=new Map(ol.map(x=>[x.path,x]));
 check("correction only adds required basis",same(zl.filter(x=>!om.has(x.path)).map(x=>x.path),["gate/OFFICIAL_AUTHENTICATION_BASIS.json"]));
 check("correction only updates index",same(zl.filter(x=>om.has(x.path)&&om.get(x.path).sha!==x.sha).map(x=>x.path),[indexPath]));
 check("correction preserves174 other owned leaves",ol.filter(x=>x.path!==indexPath).every(x=>zm.get(x.path)?.sha===x.sha)&&ol.length-1===174);
 check("official basis exact",zm.get("gate/OFFICIAL_AUTHENTICATION_BASIS.json")?.sha==="94bde0aed28def17d7f73a6892972297475c6bfc");
 const inverse=JSON.parse(get(b.binding_inverse.git_blob)),projection=JSON.parse(get(b.ready_projection.git_blob));
 for(const p of [inverse.baseline_inputs,inverse.current_inputs,inverse.baseline_workflow,inverse.current_workflow,projection.ready_inputs,projection.ready_workflow])pin(p);
 const restored=JSON.parse(get(inverse.current_inputs.git_blob));
 check("exact four final binding fields",same(inverse.configuration_operations.map(x=>x.field),["source_stage_commit","source_stage_tree","controller_review","controller_comparison"]));
 for(const op of inverse.configuration_operations){check("binding current value "+op.field,same(restored[op.field],op.after));restored[op.field]=op.before;}
 check("whole four-field config inverse",JSON.stringify(restored,null,2)+"\n"===get(inverse.baseline_inputs.git_blob));
 const inertW=get(inverse.current_workflow.git_blob),baselineW=get(inverse.baseline_workflow.git_blob);
 check("whole workflow one-digest inverse",inertW.split(inverse.current_inputs.sha256).length===2&&inertW.replace(inverse.current_inputs.sha256,inverse.baseline_inputs.sha256)===baselineW);
 const ready=JSON.parse(get(projection.ready_inputs.git_blob));check("inert false and ready true",c.ready===false&&ready.ready===true);ready.ready=false;
 check("whole ready-only config inverse",JSON.stringify(ready,null,2)+"\n"===get(projection.inert_inputs.git_blob));
 const readyW=get(projection.ready_workflow.git_blob);
 check("whole ready one-digest inverse",readyW.split(projection.ready_inputs.sha256).length===2&&readyW.replace(projection.ready_inputs.sha256,projection.inert_inputs.sha256)===inertW);
 check("only exact activation paths",same(projection.planned_changes,[prefix+"gate/INPUTS.json",wfPath]));
 const paths=[{path:prefix+"gate/INPUTS.json",pin:b.current_inputs}];
 for(const [file,key]of [["controller.py","controller"],["tests.py","tests"],["RESTORATION.json","restoration"],["OFFICIAL_AUTHENTICATION_BASIS.json","official_success_authentication_basis"]])paths.push({path:prefix+"gate/"+file,pin:c[key]});
 check("seven metadata paths identical",c.native65_metadata_bindings.length===7&&same(c.native65_metadata_bindings,m.native65_metadata_bindings));
 for(const x of c.native65_metadata_bindings)paths.push({path:prefix+x.path,pin:x.pin});
 for(const x of m.subjects)paths.push({path:prefix+x.stored_source,pin:x.source});
 check("complete59 input paths distinct",paths.length===59&&new Set(paths.map(x=>x.path)).size===59);
 check("inventory contains59+actual workflow",inv.records.length===60&&inv.committed_input_files===59&&inv.additional_actual_workflow===1);
 const pathMap=new Map(inv.records.map(x=>[x.path,x]));
 for(const p of [...paths,{path:wfPath,pin:b.actual_workflow}]){const t=newMap.get(p.path),v=pathMap.get(p.path);check("required path tree "+p.path,!!t&&t.sha===p.pin.git_blob&&t.size===p.pin.bytes&&t.mode==="100644");check("required path inventory "+p.path,!!v&&same(pin3(v.pin),pin3(p.pin)));}
 check("47 distinct source modules",m.subjects.length===47&&new Set(m.subjects.map(x=>x.module)).size===47);
 check("313 exact requested prints",m.subjects.reduce((n,x)=>n+x.axiom_commands.length,0)===313);
 check("18 prior success excluded",c.selected_native65_modules.length===18&&c.selected_native65_modules.every(x=>!m.subjects.some(y=>y.module===x)));
 check("all47 sources unchanged from stage",m.subjects.every(x=>stageMap.get(prefix+x.stored_source)?.sha===x.source.git_blob));
 check("same exact source scope",same(c.scope,m.scope)&&same(c.scope,b.scope)&&same(c.scope,projection.source_scope));
 check("no old recompiles or diagnostic adoption",c.scope.old_source_compiles===0&&c.scope.old_proof_replays===0&&c.scope.diagnostic_object_adoption===0&&c.scope.canonical_acceptance===false&&c.scope.ledger_adoption===false);
 check("Lean4.19 pinned",c.toolchain.tag==="v4.19.0"&&c.toolchain.asset_id===250981932);
 check("required35 fixtures before controller",c.required_synthetic_tests===35&&inertW.indexOf('exit "$fixture_rc"')<inertW.indexOf("185m python3 -u"));
 check("dedicated branch, attempt1, no cancellation",inertW.includes("ci/494839-terminal53-65-remaining47-source-verification")&&inertW.includes('os.environ["GITHUB_RUN_ATTEMPT"] != "1"')&&inertW.includes("cancel-in-progress: false"));
 check("exact checkout and sparse paths",inertW.includes("ref: ${{ github.sha }}")&&inertW.includes("fetch-depth: 3")&&inertW.includes("/"+prefix)&&inertW.includes("/"+wfPath));
 check("fixed file loop exact",inertW.includes('(("controller.py", "controller"), ("tests.py", "tests"), ("RESTORATION.json", "restoration"), ("OFFICIAL_AUTHENTICATION_BASIS.json", "official_success_authentication_basis"))'));
 check("all metadata and subjects hashed before fixture",inertW.includes('verify((root / binding["path"]).read_bytes(), binding["pin"])')&&inertW.includes('verify((root / subject["stored_source"]).read_bytes(), subject["source"])'));
 const ci=JSON.parse(get("db7e8f0e440cb35eba65b18706ef2c7855bdc686"));let comparison="";for(const p of ci.parts){pin(p);comparison+=get(p.git_blob);}
 check("complete executable comparison seven parts",ci.parts.length===7&&same(pin3(H.pin(comparison)),pin3(ci.whole)));
 check("existing947-check source peer retained",ci.check_count===947&&ci.failed_checks===0);
 return {schema:"p196-native47-root-immutable-boundary-review-v1",status:"CLOSED_FOR_EXACT_READY_HASH_ACTIVATION",candidate:b.candidate,source_stage:b.source_stage,checks,check_count:checks.length,failures:0,computed_delta:{added,modified,deleted},required_repository_paths:paths,exact_ready_projection:projection,executable_peer_reused:"0e7c440737dffea17c5e6c45edb97866003d00bb",metadata_peer_reused:"090ad05a48799844f47b0da7b33454e5cbefe8dc",source_invocations:0,fixture_invocations:0,controller_invocations:0,original_endpoint_requests:0,raw_object_decodes:0,activation_performed:false,canonical_acceptance:false,ledger_adoption:false};
}
