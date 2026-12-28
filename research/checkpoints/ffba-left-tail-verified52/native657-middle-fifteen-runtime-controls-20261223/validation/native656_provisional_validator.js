function validate656(x,H){
 const checks=[],sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),ck=(name,pass)=>checks.push({name,pass:!!pass}),j=p=>JSON.parse(x.files[p]),p=j("target_plan.json"),old=x.previous.plan,targets=p.targets,core=j("core705.json"),cat=j("provider_catalog.json"),cl=j("accepted368_closure.json"),con=JSON.parse(x.providerFiles["consumer_contract.json"]),pr=p.providers[0],pi=j("provider_inputs/original655.json");
 ck("frozen Root171",p.base_authority.commit==="fdbcd772df26320fd09feb9b5c9253bd78643d60"&&p.base_authority.tree==="436ea7a76313dfaf52cccc2161accc95d8564c34");
 ck("exact25/287/163/715592",targets.length===25&&targets.reduce((n,r)=>n+r.theorem_body_count,0)===287&&targets.reduce((n,r)=>n+r.expected_audits.length,0)===163&&targets.reduce((n,r)=>n+r.source_bytes,0)===715592);
 ck("accepted705 identity",core.accepted_count===705&&core.pairs.length===705&&p.accepted_catalog_unchanged===705&&p.authority.core_sha256===H.id(x.files["core705.json"]).sha256&&p.authority.core_git_blob===H.id(x.files["core705.json"]).git_blob);
 ck("exact368 closure binding",cl.current_authority===705&&cl.accepted_pairs===368&&p.authority.accepted_pairs===368&&p.authority.closure_sha256===H.id(x.files["accepted368_closure.json"]).sha256);
 const am=new Map(core.pairs.map((r,i)=>[r.module,{ordinal:i+1,...r}])),pm=new Map(x.selected.map(r=>[r.module,r])),tm=new Map(targets.map(t=>[t.module,t])),done=new Set();
 ck("new Q13 first",targets[0].module==="P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenActualEarlyTrace"&&targets[0].source_git_blob==="6e45e3a371310aaa9bd5fab06f2b72f52b6f2096");
 ck("remaining24 relative order",eq(targets.slice(1).map(t=>t.module),old.targets.slice(5).map(t=>t.module)));
 ck("no accepted target",targets.every(t=>!am.has(t.module))&&tm.size===25);
 for(let i=0;i<targets.length;i++){const t=targets[i];
  ck("position "+t.module,t.position===i+1);
  ck("dependency order "+t.module,t.direct_imports.every(m=>!m.startsWith("P196.")||pm.has(m)||done.has(m)));
  ck("literal proof options "+t.module,t.autoImplicit_false===true&&t.max_heartbeats==="4000000");
  ck("qualified public audit set "+t.module,t.expected_audits.length>0&&new Set(t.expected_audits).size===t.expected_audits.length&&t.expected_audits.every(n=>n.startsWith("UniformCapLeftTailDynamics.")&&!n.includes("_private.")));
  if(i>1)for(const k of ["module","source_sha256","source_git_blob","source_bytes","direct_imports","expected_audits","theorem_body_count","source_review"])ck("literal surviving record "+t.position+":"+k,eq(t[k],old.targets[i+4][k]));
  if(i<2){ck("complete current source "+t.module,eq(H.id(x.files[t.source_file]),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));ck("complete source peer "+t.module,H.id(x.files[t.source_review.path]).git_blob===t.source_review.git_blob);}
  done.add(t.module);
 }
 for(const k of ["module","direct_imports","expected_audits","theorem_body_count","source_file"])ck("Earlier repair literal "+k,eq(targets[1][k],old.targets[5][k]));
 ck("exact05edf successor",targets[1].source_git_blob==="05edf32c3288f7c1806c2c27ee17d2398abc2fce"&&targets[1].source_bytes===25682);
 ck("159 surviving audit labels literal",eq(targets.slice(1).flatMap(t=>t.expected_audits),old.targets.slice(5).flatMap(t=>t.expected_audits)));
 ck("four Q13 audit selectors",eq([...x.files[targets[0].source_file].matchAll(/^#print axioms (\S+)$/gm)].map(m=>"UniformCapLeftTailDynamics."+m[1]),targets[0].expected_audits));
 const reached=new Set(),visiting=new Set();function walk(m){if(reached.has(m))return;if(visiting.has(m))throw Error("Cycle "+m);visiting.add(m);if(pm.has(m)){reached.add(m);for(const d of pm.get(m).imports)if(d.startsWith("P196."))walk(d);}else if(tm.has(m)){for(const d of tm.get(m).direct_imports)if(d.startsWith("P196."))walk(d);}else throw Error("Missing "+m);visiting.delete(m);}
 for(const t of targets)walk(t.module);ck("exact368 required no unused",reached.size===368&&x.selected.length===368&&x.selected.every(r=>reached.has(r.module)));
 for(const r of x.selected)for(const k of ["ordinal","module","imports","source_sha256","object_sha256"])ck("current705 tuple "+r.ordinal+":"+k,eq(r[k],am.get(r.module)[k]));
 ck("only new701 required",x.selected.some(r=>r.ordinal===701)&&x.selected.every(r=>r.ordinal<=701));
 ck("provider selected bytes",x.selected.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0)===304976251&&pr.bytes===304976251&&cat.union_pairs===368&&cat.selected_pairs===368&&cat.current_tuple_authority===705&&eq(cat.providers,{original655:x.selected})&&cat.excluded_superset_modules.length===0);
 ck("catalog identity",p.provider_catalog.sha256===H.id(x.files["provider_catalog.json"]).sha256&&p.provider_catalog.selected_bytes===304976251&&eq(p.provider_catalog.provider_ids,["original655"]));
 ck("one exact provider interface",p.providers.length===1&&pr.id==="original655"&&pr.pairs===368&&pr.script===con.script&&pr.script_sha256===con.script_identity.sha256&&pr.receipt_file===con.receipt_file&&pr.members_file===con.members_file&&pr.members_sha256_field===con.members_sha256_field&&eq(pr.receipt_expected,con.receipt_expected)&&eq(pr.zero_counters,con.zero_counters));
 ck("39 executable provider input rows",pi.files.length===39&&pr.input_manifest_sha256===H.id(x.files["provider_inputs/original655.json"]).sha256&&eq(pi.python_asts,["copy_original655_selected368.py","historical_inventory_downloader.py"]));
 for(const r of pi.files)ck("provider complete input "+r.path,eq(H.id(x.providerFiles[r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 ck("resource dictionary literal",eq(p.resources,old.resources));
 ck("runtime identity literal",eq({...p.runtime,transport:old.runtime.transport},old.runtime));
 ck("runtime provider transport",p.runtime.transport.provider_id==="original655"&&p.runtime.transport.transport_artifact_id===18006290342&&p.runtime.transport.transport_zip_sha256===con.receipt_expected.actual_zip_sha256&&p.runtime.transport.additional_downloads===0);
 ck("builder and no accepted replay",p.builder.sha256===old.builder.sha256&&p.builder.git_blob===old.builder.git_blob&&p.builder.invocation_count===25&&eq(p.acceptance,old.acceptance));
 ck("explicit pending provider/control review",pr.peer.status==="ROOT_INDEPENDENT_COPY368_PEER_PENDING"&&p.current_control_logic_review.final_native_approval===false);
 const run=x.files["run_new_targets.py"],rest=x.files["restore_runtime36.py"],wf=x.files["workflow.template.yml.txt"];
 for(const path of ["run_new_targets.py","restore_runtime36.py"])ck("current plan pin "+path,x.files[path].includes('PLAN_SHA = "'+H.id(x.files["target_plan.json"]).sha256+'"'));
 ck("current core pin",run.includes('CORE_SHA = "'+H.id(x.files["core705.json"]).sha256+'"'));
 ck("literal current25/163/736 counts",run.includes("PASS_25_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING")&&run.includes("Incomplete25-target originals")&&run.includes("Exact25 targets and163 audits required")&&run.includes("len(actual_staged) == 736"));
 ck("exact current artifact bounds",run.includes("<= 1346209992")&&run.includes(">= 2278711685"));
 ck("Root32 transport binding retained",rest.includes('rec["transport_artifact_id"] = provider["receipt_expected"]["artifact_id"]')&&run.includes('runtime["transport_artifact_id"] ==')&&run.includes('runtime["transport_artifact_sha256"] =='));
 ck("workflow6 steps",wf.split("\n").filter(l=>/^      - (name|uses):/.test(l)).length===6);
 ck("dedicated656 branch attempt1",wf.includes("      - ci/ffba-middle-fifteen-native656-20261223\n")&&wf.includes("github.run_attempt == 1")&&!wf.includes("workflow_dispatch"));
 ck("one copy invocation",wf.split('python3 -I "$packet/copy_original655_selected368.py"').length===2);
 ck("same provider work path",wf.split("p196_native656_original655_copy368").length===6&&wf.includes('--copy655-work "$RUNNER_TEMP/p196_native656_original655_copy368"'));
 ck("one exact excluded enclosing ZIP",eq(p.upload_only_exclusions,["p196_native656_original655_copy368/P196_Original655_52184156045.zip"])&&wf.includes(p.upload_only_exclusions[0])&&wf.split("\n").filter(l=>l.trim().startsWith("!")).length===1);
 ck("upload controls literal",wf.includes("compression-level: 0")&&wf.includes("include-hidden-files: true")&&/if:\s*(?:\$\{\{\s*)?always\(\)/.test(wf));
 ck("manifest placeholder only",wf.split("PENDING_FINAL_RUNTIME_MANIFEST_SHA256").length===2);
 ck("no stale current parameters",["run_new_targets.py","restore_runtime36.py","validate_static.py","workflow.template.yml.txt"].every(path=>!/native655|original652|selected367|copy367|Incomplete29|PASS_29_NEW|all367_and29/.test(x.files[path])));
 ck("29 full functions22 literal",x.functions.length===29&&x.functions.filter(r=>r.literal).length===22);
 for(const f of x.functions){ck("before function "+f.path+":"+f.name,eq(H.id(f.before),f.before_identity));ck("after function "+f.path+":"+f.name,eq(H.id(f.after),f.after_identity));if(f.literal)ck("literal function "+f.path+":"+f.name,f.before===f.after);}
 ck("strict verifier literal",x.functions.find(f=>f.name==="verify_success").literal);
 ck("128 numeric tokens24 intended changes",x.numeric.length===128&&x.numeric.filter(r=>r.changed).length===24);
 for(const n of x.numeric)if(n.before.token==="32")ck("CRC32 unchanged "+n.path+":"+n.before.line,!n.changed);
 for(const d of x.deltas){let a=x.previous.primary[d.path],b=x.files[d.path];for(const e of [...d.edits].reverse()){ck("forward interval "+d.path+":"+e.before_offset,a.slice(e.before_offset,e.before_offset+e.before.length)===e.before);a=a.slice(0,e.before_offset)+e.after+a.slice(e.before_offset+e.before.length);ck("inverse interval "+d.path+":"+e.after_offset,b.slice(e.after_offset,e.after_offset+e.after.length)===e.after);b=b.slice(0,e.after_offset)+e.before+b.slice(e.after_offset+e.after.length);}ck("whole forward "+d.path,a===x.files[d.path]);ck("whole inverse "+d.path,b===x.previous.primary[d.path]);}
 const tree=new Map(x.actualOldTree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));ck("actual predecessor1339",tree.size===1339&&x.previous.construction.control_rows.length===1339&&!x.actualOldTree.truncated);
 for(const r of x.previous.construction.control_rows){const a=tree.get(r.path);ck("actual old path "+r.path,!!a&&a.sha===r.git_blob&&a.size===r.bytes&&a.mode===r.mode);}
 const inv=j("inherited_workflow_inventory.json");ck("unchanged71 workflow authority",inv.base_commit===p.base_authority.commit&&inv.base_tree===p.base_authority.tree&&inv.observed_count===71&&p.base_authority.github_subtree==="60bc2b9aa698e41171e916fc1798d62a20209b2f"&&p.base_authority.workflow_subtree==="16aa002efb83788a3cbecfa31c5adf5e96535bfe");
 return{schema:"p196-native656-provisional-static-author-validation/v1",checks:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass),rows:checks,subject_execution:false};
}
