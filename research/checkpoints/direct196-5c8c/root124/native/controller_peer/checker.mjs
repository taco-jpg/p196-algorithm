"use strict";
function reviewControl128(X,I,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=k=>JSON.parse(X[k]);
 const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
 const ck=(id,ok,evidence)=>checks.push({id,passed:!!ok,...(evidence===undefined?{}:{evidence})});
 const pin=(s,p)=>eq(norm(H.pin(s)),norm(p));
 const C=J("controls/config.json"),V=J("v2/controls/config.json"),P=J("input/providers.json"),O=J("ref/old124:providers"),OC=J("ref/old124:config");
 const M=J("ref/manifest"),MP=J("ref/path_map"),G=J("input/dependency_graph.json"),SG=J("input/source_graph_plan.json");
 const mf=new Map(M.files.map(x=>[x.relative_path,x])),std=new Set(["Lean","Std"]);
 const names=["P196.Direct196Overflow.BFifteenTwoFourteenFourthBound","P196.Direct196Overflow.BFifteenTwoFiveObstruction","P196.Direct196Overflow.BSixEightSevenGrowingRefinement"];
 for(const r of I.files)ck("input."+r.key,pin(X[r.key],r));
 ck("manifest114",M.files.length===114&&mf.size===114);
 for(const r of M.files)ck("manifest.path."+r.relative_path,!r.relative_path.startsWith("/")&&!r.relative_path.includes("\\")&&!r.relative_path.split("/").includes(".."));
 for(const r of J("core_map").rows)ck("manifest.core."+r.relative_path,eq(norm(r),norm(mf.get(r.relative_path))));
 ck("manifest.scope",M.existing_accepted_providers===128&&M.new_targets===3&&M.graph_nodes===131&&M.full_theorem_assertions===7&&M.definition_signatures===1&&M.definition_body_assertions===1&&M.axiom_endpoint_count===8&&M.new_required_actions===12);
 ck("manifest.native0",M.accepted_dependency_compilations===0&&M.accepted_dependency_replays===0);
 ck("path_map.manifest",pin(X["ref/manifest"],MP.manifest));
 ck("path_map.files",eq(MP.files.filter(x=>x.relative_path!=="controls/manifest.json"),M.files));
 ck("path_map.CPU7",MP.command.startsWith("taskset -c 7 python3 -B ")&&MP.command.endsWith(H.pin(X["ref/manifest"]).sha256));
 ck("selected.targets_literal",eq(C.targets,V.targets)&&eq(C.targets.map(t=>t.module),names)&&eq(V.fixed_order,names));
 ck("selected.owner",V.execution_owner===V.control_author&&V.control_author==="/root/lean_environment");
 ck("selected.totals",V.fixed_graph_count===131&&V.full_theorem_assertions===7&&V.definition_signatures===1&&V.definition_body_assertions===1&&V.axiom_endpoint_count===8);
 ck("selected.policies",["limits","runtime","allowed_axioms","historical_boundaries"].every(k=>eq(V[k],OC[k])));
 ck("selected.limits",eq(V.limits,{seconds_per_action:1200,address_space_bytes:8589934592,threads:1})&&eq(V.allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 ck("selected.old_retained_literal",Object.entries(OC.retained_acceptances).every(([n,p])=>eq(V.retained_acceptances[n],p)));
 ck("selected.no_replay",V.accepted_proof_replays===0&&V.provider_authority.accepted_dependency_rebuilds===0&&V.provider_authority.accepted_dependency_replays===0);
 ck("selected.no_old_target",names.every(n=>!P.providers[n])&&!names.some(n=>/BTwoEightNine|BOneFiveTen/.test(n)));
 for(const p of C.authority_inputs)ck("authority.frozen."+p.relative_path,mf.has(p.relative_path)&&eq(norm(p),norm(mf.get(p.relative_path))));
 ck("providers128",Object.keys(P.providers).length===128&&Object.keys(O.providers).length===124);
 for(const [n,p]of Object.entries(O.providers))ck("old124.literal."+n,eq(p,P.providers[n]));
 const CP=J("ref/input/recovery/cp162_index.json"),N="P196.Direct196Overflow.BSixEightSevenFourthBound";
 ck("providers.exact_four_additions",eq(Object.keys(P.providers).filter(n=>!O.providers[n]).sort(),CP.additional_providers.map(p=>p.module).concat(N).sort()));
 const graph={},seen=new Set();let pe=0;
 for(const n of P.topological_order){const ds=P.providers[n].imports;ck("topology."+n,!seen.has(n)&&ds.every(d=>seen.has(d)||std.has(d)));seen.add(n);graph[n]=ds;pe+=ds.filter(d=>!std.has(d)).length;}
 const compact=s=>s.replace(/\s+/g,""),imports=s=>Array.from(s.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
 for(const t of C.targets){
  const p=J("ref/"+t.source_plan_path),a=p.target,s=X["ref/target_source:"+t.module],u=X["ref/target_audit:"+t.module],ns=t.module.replace(/^P196\./,"");
  ck("target.pins."+t.module,pin(s,t.source)&&pin(s,a.source)&&pin(u,t.audit)&&pin(u,a.audit)&&pin(X["ref/"+t.source_plan_path],t.plan));
  ck("target.imports."+t.module,eq(imports(s),t.imports)&&eq(t.imports,a.imports)&&eq(imports(u),[t.module])&&t.imports.every(d=>P.providers[d]||std.has(d)));
  ck("target.no_pending."+t.module,p.pending_provider_count===0);
  for(const [n,r]of Object.entries(p.providers))ck("target.literal_parent."+t.module+"::"+n,eq(r,P.providers[n]));
  const th=Array.from(s.matchAll(/^theorem (\w+)/gm),m=>ns+"."+m[1]),defs=Array.from(s.matchAll(/^def (\w+)/gm),m=>ns+"."+m[1]);
  ck("target.public_inventory."+t.module,eq(th,t.theorem_endpoints)&&eq(defs,t.definition_endpoints));
  const eps=Array.from(u.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm),m=>m[1].startsWith("Direct196Overflow.")?m[1]:ns+"."+m[1]);
  ck("target.runner_endpoint_order."+t.module,eq(eps,t.endpoints)&&eq(eps,a.axiom_endpoints));
  ck("target.full_audit_counts."+t.module,(u.match(/^example\b/gm)||[]).length===th.length+2*defs.length);
  for(const e of a.theorem_endpoints){const n=e.name.split(".").at(-1),m=new RegExp("^theorem "+n+"([\\s\\S]*?)\\s*:=","m").exec(s);ck("target.full_type."+t.module+"."+n,m&&compact(m[1])===compact(e.raw_type)&&compact(u).includes(compact("example"+e.raw_type+":=")));}
  for(const d of a.definition_endpoints)ck("target.full_predicate."+t.module,compact(s).includes(compact(d.raw_body))&&compact(u).includes(compact(d.raw_body))&&u.includes(":= rfl")&&compact(u).includes(compact(d.signature)));
  graph[t.module]=t.imports;seen.add(t.module);
 }
 const reached=new Set(),roots=new Set();function visit(n){if(std.has(n)){roots.add(n);return;}if(reached.has(n))return;reached.add(n);for(const d of graph[n]||[])visit(d);}names.forEach(visit);
 const edges=Object.values(graph).reduce((n,ds)=>n+ds.filter(d=>!std.has(d)).length,0);
 ck("graph.exact_minimal",eq(graph,G)&&seen.size===131&&reached.size===131&&eq([...reached].sort(),Object.keys(graph).sort())&&eq([...roots].sort(),["Lean","Std"]));
 ck("graph.declarations",eq(SG.graph,G)&&eq(SG.provider_order,P.topological_order)&&eq(SG.target_order,names)&&SG.pending_providers===0);
 const closure={existing_accepted_providers:128,targets:3,nodes:131,project_provider_edges:198,project_total_edges:203};
 ck("graph.derived_counts",pe===198&&edges===203);
 ck("H121-01.original_observation",eq(C.closure,{existing_accepted_providers:124,targets:2,nodes:126,project_provider_edges:192,project_total_edges:194}));
 ck("H121-01.selected_resolution",eq(V.closure,closure));

 const R=J("stage/restoration.json"),R2=J("v2/stage/restoration.json"),U=J("ref/input/recovery/provider_restoration128.json");
 ck("restoration.v1_counts",R.status==="EXACT128_PAIRS_PLUS_THREE_UNCOMPILED_SOURCES"&&R.source_count===131&&R.object_count===128&&R.new_target_objects===0&&R.native_actions===0&&R.rows.length===262);
 const normalizedR2=JSON.parse(JSON.stringify(R2).split(J("v2/closure_metadata_correction.json").new_context).join(J("v2/closure_metadata_correction.json").original_context));normalizedR2.ram_root=R.ram_root;
 ck("restoration.v2_location_only",eq(normalizedR2,R)&&R2.ram_root===V.ram_stage&&R2.actual_tmpfs===true);
 for(const [n,p]of Object.entries(P.providers))for(const kind of ["source","object"]){
  const r=R2.rows.find(r=>r.module===n&&r.kind===kind),u=U.rows.find(r=>r.module===n&&r.kind===kind);
  ck("restoration.exact_pair."+n+"."+kind,r&&u&&eq(norm(r),norm(p[kind]))&&eq(norm(u),norm(p[kind]))&&eq(r.original_authority,p[kind]));
 }
 for(const t of C.targets)for(const k of ["source","audit"])ck("restoration.new_input."+t.module+"."+k,eq(norm(R2.rows.find(r=>r.module===t.module&&r.kind===k)),norm(t[k])));
 ck("restoration.bytes",R2.rows.reduce((n,r)=>n+r.bytes,0)===R2.bytes_written&&new Set(R2.rows.map(r=>r.relative_path)).size===262);
 ck("restoration.no_proofs",U.status==="RESTORED_EXACT128_WITH_NO_PROOF_EXECUTION"&&U.providers===128&&U.rows.length===256&&U.native_actions===0&&U.accepted_provider_rebuilds===0&&U.accepted_provider_replays===0&&U.original8810==="HOST_LOSS_UNKNOWN_NOT_ACCESSED");
 const RT=J("ref/input/recovery/runtime_restoration.json"),RB=J("ref/input/recovery/runtime_path_binding.json"),RD=J("input/runtime_readiness.json");
 ck("runtime.restoration",RT.status==="EXACT_4617_OFFICIAL_ENTRIES_AND_CHECKER"&&RT.verified_entries===4617&&RT.native_actions===0&&RT.tool_builds===0);
 ck("runtime.tools",RT.compiler.sha256===V.runtime.compiler_sha256&&RT.checker.sha256===V.runtime.checker_sha256&&V.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&V.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 ck("runtime.manifest",eq(norm(RT.official_manifest),norm(V.runtime_manifest))&&RD.manifest_sha256===V.runtime_manifest.sha256);
 ck("runtime.path_relocation",RB.renamed_same_directory===true&&RB.tool_executions===0&&RB.current_root===V.runtime_paths.root&&RB.original_restoration_result_sha256===H.pin(X["ref/input/recovery/runtime_restoration.json"]).sha256);
 ck("runtime.no_execution",RD.status==="EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION"&&RD.native_calls===0&&RD.provider_rebuilds===0&&RD.provider_replays===0);
 const CR=J("ref/input/recovery/cp162_restoration.json");
 ck("cp.three_original_pairs",CR.objects===3&&CR.sources===3&&CR.original_gate_count===9&&CR.new_gate_count===0&&CR.old124_objects_read_or_written===0);
 for(const p of CP.additional_providers){const a=p.original_authority,q=P.providers[p.module];
  ck("cp.identity."+p.module,eq(norm(p.source),norm(q.source))&&eq(norm(p.object),norm(q.object))&&eq(p.imports,q.imports));
  ck("cp.three_gate_qualification."+p.module,a.qualification==="ORIGINAL_RESEARCH_THREE_GATES_1210S"&&a.fourth_gate_imputed===false&&a.canonical_status_imputed===false&&a.accepted_proof_replayed_now===false&&a.stages.length===3&&a.stages.every(s=>s.status==="passed"&&s.exit_code===0&&!s.wall_timeout&&eq(s.limits,{address_space_bytes:8589934592,cpu_seconds:1200,wall_seconds:1210,threads:1})));
 }
 const out=J("ref/input/accepted687/stage/attempts/BSixEightSevenFourthBound/attempt01/outcome.json"),reg=J("ref/input/accepted687/stage/accepted.json");
 ck("687.actual_individual_four",out.status==="SCOPED_RESEARCH_ACCEPTANCE"&&out.module===N&&out.all_actions===4&&eq(Object.keys(reg),[N]));
 ck("687.source_object",eq(norm(out.source),norm(P.providers[N].source))&&eq(norm(out.object),norm(P.providers[N].object))&&eq(reg[N].source,out.source)&&eq(reg[N].object,out.object));
 ck("687.original_actions",eq(out.actions.map(x=>x.name),["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"])&&out.actions.every(a=>a.status==="passed"&&a.exit_code===0&&!a.wall_timeout&&a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1200&&a.address_space_limit_bytes===8589934592&&a.LEAN_NUM_THREADS==="1"));
 ck("687.no_batch_completion",V.retained_acceptances[N].completion_for_partial_batch_imputed===false);
 const meta=J("ref/input/recovery/metadata_inventory.json");ck("old_metadata247",meta.roots.length===2&&meta.roots.reduce((n,r)=>n+r.files.length,0)===247);
 for(const [i,sp]of [["15214",492,18],["1525",495,17],["687refined",1185,29]].entries()){
  const [short,count,math]=sp,p=J("ref/peers/"+short+"/path_map.json"),r=J("ref/peers/"+short+"/review.json"),t=V.targets[i];
  ck("peer.map."+short,pin(X["ref/peers/"+short+"/path_map.json"],V.source_peers[i]));
  for(const f of p.files||p.payloads){const path="peers/"+short+"/"+(f.relative_path||f.name);ck("peer.frozen."+path,mf.has(path)&&eq(norm(f),norm(mf.get(path))));}
  ck("peer.native0."+short,p.native_actions===0);
  if(short!=="687refined"){
   ck("peer.counts."+short,eq(p.checks,{passed:count,failed:0})&&r.status===p.status&&r.mathematical_assessments.length===math);
   ck("peer.roles."+short,p.reviewer==="issue_frontier"&&p.source_author==="Root");
   ck("peer.contract."+short,eq(norm(p.source),norm(t.source))&&eq(norm(p.audit),norm(t.audit))&&eq(norm(p.dependency_plan),norm(t.plan)));
  }else{
   ck("peer.counts."+short,p.summary.checks===1185&&p.summary.failures===0&&p.summary.original_whole_source_checks===1144&&p.summary.selected_normalization_checks===41&&p.summary.mathematical_assessments===29&&r.checks.count===1185&&r.checks.failures===0&&r.mathematical_assessments.count===29);
   ck("peer.roles."+short,p.source_author==="/root"&&p.reviewer==="/root/lean_environment/retained169_scope_check");
   ck("peer.contract."+short,eq(norm(p.subject.source),norm(t.source))&&eq(norm(p.subject.audit),norm(t.audit))&&eq(norm(p.subject.plan),norm(t.plan))&&p.supplier_pending_count===0&&p.findings.length===0);
  }
 }
 function patch(old,diff,inv){
  const src=old.split("\n"),out=[],ls=diff.split("\n");let at=0,i=0;
  while(i<ls.length){const m=/^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@/.exec(ls[i]);if(!m){i++;continue;}
   const start=Number(m[inv?3:1])-1,wantOld=Number(m[inv?4:2]||1),wantNew=Number(m[inv?2:4]||1);while(at<start)out.push(src[at++]);i++;let used=0,made=0;
   while(i<ls.length&&!ls[i].startsWith("@@")){const line=ls[i++];if(line==="")continue;let op=line[0],s=line.slice(1);if(inv)op=op==="+"?"-":op==="-"?"+":op;
    if(op===" "||op==="-"){if(src[at]!==s)throw Error("patch context mismatch");at++;used++;}
    if(op===" "||op==="+"){out.push(s);made++;}if(![" ","-","+"].includes(op))throw Error("patch syntax");
   }if(used!==wantOld||made!==wantNew)throw Error("patch counts");
  }return out.concat(src.slice(at)).join("\n");
 }
 for(const d of J("final_adaptation_diff.json").final_deltas){const old=X["ref/"+d.original_path]||X[d.original_path],now=X[d.selected_path];ck("v1.delta.pins."+d.selected_path,pin(old,d.original)&&pin(now,d.selected));let ok=false,error;try{ok=patch(old,d.diff,false)===now&&patch(now,d.diff,true)===old;}catch(e){error=String(e);}ck("v1.delta.inverse."+d.selected_path,ok,error);}
 const delta=J("v2/closure_metadata_correction.json");
 for(const d of delta.deltas){const old=X[d.relative_path],now=X["v2/"+d.relative_path];ck("v2.delta.pins."+d.relative_path,pin(old,d.original)&&pin(now,d.selected));let ok=false,error;try{ok=patch(old,d.diff,false)===now&&patch(now,d.diff,true)===old;}catch(e){error=String(e);}ck("v2.delta.inverse."+d.relative_path,ok,error);}

 const normalizedV=JSON.parse(JSON.stringify(V).split(delta.new_context).join(delta.original_context));normalizedV.ram_stage=C.ram_stage;normalizedV.closure=C.closure;
 ck("v2.config_scope_and_locations_only",eq(normalizedV,C));
 ck("v2.finding_preserved",delta.finding==="H121-01"&&eq(delta.original_closure,C.closure)&&eq(delta.selected_closure,V.closure)&&delta.native_actions===0&&delta.original_v1_native_actions===0);
 const run=X["controls/run_pair.py"],oldRun=X["ref/reference/runner.original.py"],common=X["controls/common.py"],oldCommon=X["ref/reference/common.original.py"],cm2=X["v2/controls/common.py"];
 const block=s=>s.slice(s.indexOf("     text=action('strict-build'"),s.indexOf("    except BaseException"));
 ck("runner.literal_four_action_registration",block(run)===block(oldRun));
 ck("common.literal_shared_checks",common.slice(common.indexOf("def check_inputs("))===oldCommon.slice(oldCommon.indexOf("def check_inputs("))&&cm2.slice(cm2.indexOf("def check_inputs("))===oldCommon.slice(oldCommon.indexOf("def check_inputs(")));
 ck("common.selected_config_pin",cm2.includes(H.pin(X["v2/controls/config.json"]).sha256));
 const guards=[
 ["three_new_only",run.includes("for index in range(3):")&&run.includes("successful_proof_actions=12")],
 ["receipt_counts",run.includes("inherited_provider_count=125,retained_native_provider_count=3,active_provider_count=128+index")],
 ["fresh_scope",run.includes("assert not ap.exists() and not (E/'attempts').exists()")],
 ["shared_lock",run.includes("lock_path=W.parent/'native_lane.lock'")&&run.includes("fcntl.flock(global_lock,fcntl.LOCK_EX)")],
 ["manifest_cli",run.includes("len(sys.argv)==2 and hashlib.sha256(manifest_path.read_bytes()).hexdigest()==sys.argv[1]")],
 ["each_action_frozen",run.includes("for path,wanted in frozen.items():assert sha(path)==wanted")&&run.includes("verify_completed();check_inputs(completed,full)")],
 ["single_library",run.includes("LEAN_NUM_THREADS='1',LEAN_PATH=str(R/'lib')")],
 ["environment",run.includes("key.startswith(('GIT_','GITHUB_','ACTIONS_'))")&&run.includes("'GH_TOKEN','PYTHONPATH','PYTHONHOME','LEAN_PATH','LEAN_SYSROOT'")],
 ["strict_target_only",run.includes("text=action('strict-build',[str(L),'-j1','-DwarningAsError=true','-o',str(obj),str(srcpath)])")],
 ["object_unchanged",run.includes("assert pin(obj)==receipt['object']")&&run.includes("for e in providers.values():assert pin(Path(e['local_object']['path']))==e['local_object']")],
 ["prior_actual_success",run.includes("q['all_actions']==4")&&run.includes("verify_completed();check_inputs(completed)")],
 ["failure_stop",run.includes("receipt.update(status='FAILED_PRESERVED'")&&run.includes("save();raise")],
 ["completion_after_loop",run.lastIndexOf("u.atomic(E/'completion.json'")>run.indexOf("for index in range(3):")],
 ["unused_helpers_not_run",run.includes("spec_from_file_location('unchanged_reference_gate_utility',U)")&&X["ref/literal_gate_utility"].includes("if __name__ == '__main__': main()")]
 ];
 for(const [id,ok]of guards)ck("runner."+id,ok);
 const util=X["ref/literal_gate_utility"];
 ck("utility.literal_pin",pin(util,V.utility)&&H.pin(util).blob==="deed45c8ca9bcf6ae7815250c20e8e7b1945c673");
 ck("utility.cpu_memory_wall",util.includes("resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))")&&util.includes("resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))")&&util.includes("os.sched_setaffinity(0, {cpu})")&&run.includes("wall=1200"));
 ck("utility.axiom_exact_set",util.includes("assert set(found) == set(endpoints)")&&util.includes("assert all(set(value) <= ALLOWED_AXIOMS for value in found.values())"));
 const rg=X["v2/controls/ram_guard.py"];
 ck("ram.private_owner_tmpfs",rg.includes("stat.S_IMODE(R.stat().st_mode)==0o700")&&rg.includes("R.stat().st_uid==os.getuid()")&&rg.includes("not R.is_symlink()")&&rg.includes("=='tmpfs'")&&rg.includes(V.ram_stage));
 ck("ram.persistent_metadata_root",rg.includes("C['persistent_evidence_root']==str(W/'stage')"));
 const prep=X["prepare_ram.py"];
 ck("preparer.no_tools",!/\b(subprocess|os\.system|Popen)\b/.test(prep));
 ck("preparer.exact_copies",prep.includes("assert pin(b)==normal(p)")&&prep.includes("assert pin(d.read_bytes())==normal(p)")&&prep.includes("q.is_file() and not q.is_symlink()"));
 ck("preparer.single_CPU6_new_RAM",prep.includes("os.sched_getaffinity(0)=={C['preparation_cpu']}")&&prep.includes("assert not R.exists()")&&V.preparation_cpu===6);
 ck("preparation.spelling_inverse",X["reference/prepare_ram.pre_schema_fix.py.txt"].replace("def normal(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}","def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))")===prep);
 const preC=J("reference/config.pre_schema_fix.json.txt"),z=JSON.parse(JSON.stringify(C));z.ram_stage=preC.ram_stage;
 ck("preparation.fresh_RAM_only",eq(z,preC));
 ck("peer.role_fix_exact_inverse",X["reference/source_peer.pre_role_schema_fix.py.txt"].replace("need(p['reviewer']!='/root' and p['source_author']=='/root','distinct author/reviewer')","need(p['reviewer']=='issue_frontier' and p['source_author']=='Root','distinct author/reviewer')")===X["controls/source_peer.py"]);
 const r1=J("readiness.json"),r2=J("v2/readiness.json"),r0=J("readiness_attempt01.json");
 ck("actual_preflight.v1_6243",r1.status==="PASS_NO_NATIVE"&&r1.passed===6243&&r1.failed===0&&r1.checks.length===6243&&r1.checks.every(x=>x.passed)&&r1.native_actions===0);
 ck("actual_preflight.v2_6244",r2.status==="PASS_NO_NATIVE"&&r2.passed===6244&&r2.failed===0&&r2.checks.length===6244&&r2.checks.every(x=>x.passed)&&r2.native_actions===0);
 ck("actual_preflight.no_replay",r1.accepted_provider_replays===0&&r2.accepted_provider_replays===0);
 ck("actual_preflight.original_role_failure",r0.status==="FAILED_PRESERVED_NO_NATIVE"&&r0.passed===5210&&r0.failed===2&&r0.native_actions===0);
 ck("actual_preflight.new_closure_check",r2.checks.some(x=>x.check==="current closure declaration equals actual graph"&&x.passed));
 ck("preparation.first_schema_failure",J("preparation_schema_failure.json").status==="FAILED_PURE_PREPARATION_PRESERVED_NO_NATIVE"&&J("preparation_schema_failure.json").native_actions===0);
 ck("scope.closed_graph_assertion",X["v2/controls/scope_authority.py"].includes("need(C['closure']==actual_closure,'current closure declaration equals actual graph')"));
 const failures=checks.filter(x=>!x.passed);
 return {schema:"p196.root121.independent-control-checks.v2",status:failures.length?"FINDINGS":"PASS_SELECTED_V2_CONTROL_REVIEW_NATIVE_PENDING",passed:checks.length-failures.length,failed:failures.length,checks,findings:failures,resolved_findings:[{id:"H121-01",original_config:"48a2e353ecbce52ae0991e275b6ba8feede3c06d",selected_config:"99ecc8deb6e31640384d78b50a4b9bf323d9484e",original:C.closure,selected:V.closure}],scope:{providers:128,targets:3,nodes:131,provider_edges:pe,total_project_edges:edges,full_theorems:7,predicate_bodies:1,axiom_endpoints:8,new_required_actions:12},native_actions:0,python_execution:0,provider_binary_reads:0,accepted_replays:0,ref_mutations:0,qualification:"Independent pure JavaScript text, metadata and exact-diff checks. Env's actual6243/6244 host preflights are retained as separate evidence, not rerun; selected source mathematics and original provider proofs are not repeated."};
}
