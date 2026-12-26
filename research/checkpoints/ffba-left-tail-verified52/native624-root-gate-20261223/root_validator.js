function validateNative624(packet,workflowSources,H){
 const checks=[],check=(name,ok)=>checks.push({name,pass:!!ok});
 const c=packet.sections.controls.files,p=packet.sections.provider.files;
 const plan=JSON.parse(c["target_plan.json"]),old=JSON.parse(p["original621_target_plan.json"]),core=JSON.parse(c["core623.json"]),closure=JSON.parse(c["accepted288_closure.json"]),selected=JSON.parse(p["selected288_pairs.json"]),inverse=JSON.parse(c["complete_execution_inverse.json"]),delta=JSON.parse(c["control_delta.json"]);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ident=(s,r)=>typeof s==="string"&&H.utf8(s).length===r.bytes&&H.sha256(s)===r.sha256&&(!r.git_blob||H.gitBlobOfText(s,H.utf8)===r.git_blob);
 check("82_file_count",packet.binding.files.length===82);
 for(const r of packet.binding.files)check("binding:"+r.section+"/"+r.path,ident(packet.sections[r.section].files[r.path],{...r,git_blob:r.computed_git_blob}));
 check("binding_total_bytes",packet.binding.files.reduce((a,b)=>a+b.bytes,0)===4875741);
 for(const section of ["provider","controls"]){const fs=packet.sections[section].files;for(const r of JSON.parse(fs["MANIFEST.json"]).files)check("manifest:"+section+"/"+r.path,ident(fs[r.path],r));}
 check("current623_authority",H.sha256(c["core623.json"])==="b12c0801401178fa3430f0ce68a412aa37253e2f06060d3e6fd0cd130fa7b9e6"&&core.accepted_count===623&&core.pairs.length===623);
 check("fixed_scope",plan.targets.length===30&&plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===117&&selected.length===288);
 check("repair8898_only",plan.targets[0].source_sha256==="88986b83724100d6128ee9a15ab53632d518fd17bca591812b404b60c6b9720d"&&plan.targets[0].expected_audits.length===3);
 check("old5_to33_literal",eq(plan.targets.slice(1),old.targets.slice(4)));
 check("resource_guards_literal",eq(plan.resources,old.resources));
 const coreMap=new Map(core.pairs.map(r=>[r.module,r])),targetMap=new Map(plan.targets.map(r=>[r.module,r]));
 const needed=new Set(),seen=new Set();
 function need(m){if(!m.startsWith("P196."))return;if(coreMap.has(m)){if(needed.has(m))return;needed.add(m);for(const im of coreMap.get(m).imports)need(im);}else if(targetMap.has(m)){if(seen.has(m))return;seen.add(m);for(const im of targetMap.get(m).direct_imports)need(im);}else throw Error("Missing source dependency "+m);}
 for(const t of plan.targets)need(t.module);
 check("exact_dependency_closure",needed.size===288&&eq([...needed].sort(),closure.pairs.map(x=>x.module).sort())&&eq([...needed].sort(),selected.map(x=>x.module).sort()));
 const tuple=x=>({module:x.module,source_sha256:x.source_sha256,object_sha256:x.object_sha256,imports:x.imports});
 for(const row of selected)check("accepted_tuple:"+row.module,coreMap.has(row.module)&&eq(tuple(row),tuple(coreMap.get(row.module)))&&!targetMap.has(row.module));
 let available=new Set(selected.map(x=>x.module));
 for(const t of plan.targets){
   const s=c[t.source_file],insp=H.inspectLeanSource(s);
   check("new_source:"+t.module,ident(s,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&eq(insp.imports,t.direct_imports)&&eq(insp.audits,t.expected_audits)&&!coreMap.has(t.module));
   check("target_topological:"+t.module,t.direct_imports.every(im=>!im.startsWith("P196.")||available.has(im)));
   available.add(t.module);
 }
 const oldFiles={};
 for(const r of inverse.unchanged_files){oldFiles[r.path]=c[r.path];check("inverse_unchanged:"+r.path,ident(c[r.path],r));}
 for(const r of inverse.changed_files){oldFiles[r.baseline_path]=r.complete_baseline_text;check("inverse_changed:"+r.current_path,ident(r.complete_baseline_text,r.baseline)&&ident(c[r.current_path],r.current));}
 for(const r of inverse.removed_files){oldFiles[r.path]=r.complete_original_text;check("inverse_removed:"+r.path,ident(r.complete_original_text,r)&&!(r.path in c));}
 check("whole_execution_inverse_scope",Object.keys(oldFiles).length===50&&inverse.unchanged_files.length===36&&inverse.changed_files.length===11&&inverse.removed_files.length===3&&inverse.added_files.length===0);
 check("baseline_manifest_authority",H.sha256(oldFiles["controls_manifest.json"])==="9b25c2cb82e1605451b1604d90a25534524f2ebfcb5aa1d7f39f1d4e6fa15b6d");
 for(const r of JSON.parse(oldFiles["controls_manifest.json"]).files)check("baseline_executed_input:"+r.path,ident(oldFiles[r.path],r));
 for(const r of JSON.parse(c["controls_manifest.json"]).files)check("current_execution_input:"+r.path,ident(c[r.path],r));
 function replaceExact(s,row){const count=s.split(row.before).length-1;if(count!==row.occurrences)throw Error("Substitution count "+row.before+": "+count);return s.split(row.before).join(row.after);}
 function parts(s){const ms=[...s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)],out=[{name:"header",s:s.slice(0,ms[0].index)}];for(let i=0;i<ms.length;i++)out.push({name:ms[i][1],s:s.slice(ms[i].index,i+1<ms.length?ms[i+1].index:s.length)});return out;}
 const hs=parts(oldFiles["run_new_targets.py"]);
 for(const row of delta.harness_literal_substitutions){const q=hs.find(x=>x.name===row.section);if(!q)throw Error("Missing section");q.s=replaceExact(q.s,row);}
 check("harness_complete_literal_delta",hs.map(x=>x.s).join("")===c["run_new_targets.py"]);
 let rt=oldFiles["restore_runtime36.py"];for(const row of delta.runtime_literal_substitutions)rt=replaceExact(rt,row);check("runtime_complete_literal_delta",rt===c["restore_runtime36.py"]);
 let wf=p["evidence/original_workflow.yml.txt"];for(const row of delta.workflow_literal_substitutions)wf=replaceExact(wf,row);check("workflow_complete_literal_delta",wf===c["workflow.template.yml.txt"]);
 check("provider_frozen_identity",H.sha256(p["copy_original621_selected288.py"])==="ca2114b447fa86166ad35207655dd1a7f6255221c1a960041ac6dbeb2fe2b170");
 check("selected_pair_bytes",selected.reduce((n,x)=>n+x.source.bytes+x.object.bytes,0)===173040532);
 check("selected_plus_runtime_bytes",selected.reduce((n,x)=>n+x.source.bytes+x.object.bytes,0)+plan.runtime.zip_bytes===733457110);
 check("native_tools",plan.runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&plan.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 check("original_custody",plan.providers.length===1&&plan.providers[0].receipt_expected.artifact_id===17926018862&&plan.providers[0].receipt_expected.download_attempts===1&&plan.runtime.transport.additional_downloads===0&&plan.acceptance.replay_accepted===false&&plan.acceptance.recompile_accepted===false);
 const branch="ci/ffba-three-same-j-repair624-20261223";
 check("inherited_workflow_count",workflowSources.length===59);
 for(const f of workflowSources){
   const m=/^(?:'on'|on):\s*\n  push:\s*\n    branches:\s*(?:\[([^\]]+)\]|\n      - ([^\n]+))/m.exec(f.content);
   const b=m&&(m[1]||m[2]).trim();
   check("excluded_inherited_trigger:"+f.path,!!b&&b!==branch&&!/[*!?]/.test(b)&&!b.includes(",")&&H.gitBlobOfText(f.content,H.utf8)===f.sha);
 }
 check("new_workflow_exact_branch",wf.includes("      - "+branch+"\n")&&wf.includes("github.run_attempt == 1")&&wf.includes("refs/heads/"+branch)&&wf.includes("--manifest-sha 2dd4e068453012475f7d942c094ac4c9155cd633244d347309c589ec772824dc"));
 return {schema:"p196-native624-root-prepublication-data-checks/v1",checks:checks.length,all_pass:checks.every(x=>x.pass),failures:checks.filter(x=>!x.pass),rows:checks,scope:{targets:30,audits:117,accepted_inputs:288,authority:623},runtime_executed:false};
}
