function verifySevenChainRepair(files,reuseRows,H) {
 const checks=[]; const check=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 const J=p=>JSON.parse(files[p]);
 const targets=J("TARGETS.json"),inputs=J("INPUT_BINDINGS.json"),closure=J("EXACT_SOURCE_CLOSURE.json");
 const decls=s=>{const ms=[...s.matchAll(/^(?:private\s+)?(?:theorem|def|abbrev)\s+([A-Za-z0-9_']+)/gm)];return ms.map((m,i)=>{const body=s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length);return{name:m[1],body,header:body.slice(0,body.indexOf(" := "))};});};
 check("five_targets",targets.length===5);
 check("selected_order",targets.map(t=>t.name).join(",")==="seven,zero,thirteenth,exclusion,joint");
 let groupCount=0; const baseGroups=J("deltas/seven.json").groups;
 for(const t of targets){
  const old=files["original/"+t.name+"/Source.lean.txt"],current=files[t.source.file],audit=files[t.audit.file];
  const prior=J("original/"+t.name+"/PUBLIC_TYPES.json"),types=J("contracts/"+t.name+".json"),delta=J("deltas/"+t.name+".json");
  for(const k of ["bytes","sha256","git_blob_sha1","mode"]){
   check(t.name+"/source_"+k,H.fingerprint(current)[k]===t.source[k]);
   check(t.name+"/audit_"+k,H.fingerprint(audit)[k]===t.audit[k]);
   check(t.name+"/original_source_"+k,H.fingerprint(old)[k]===t.original_source[k]);
  }
  check(t.name+"/entire_audit",audit===files["original/"+t.name+"/FullTypeAudit.lean.txt"]);
  let forward=old,inverse=current;
  for(const g of delta.groups){
   check(t.name+"/"+g.name+"/unique_old",forward.split(g.old).length===2);forward=forward.replace(g.old,g.new);
   const b=baseGroups.find(x=>x.name===g.name);
   check(t.name+"/"+g.name+"/exact_failing_copy",!!b&&g.old===b.old);
   check(t.name+"/"+g.name+"/same_correction",!!b&&g.new===b.new);
   if(g.name==="weighted_seven_one")check(t.name+"/"+g.name+"/one_label_only",g.new===g.old.replace("(hb :","(_hb :"));
   else{
    check(t.name+"/"+g.name+"/header_exact",g.new.slice(0,g.new.indexOf(" := "))===g.old.slice(0,g.old.indexOf(" := ")));
    check(t.name+"/"+g.name+"/bounded_high_cut",g.new.includes("have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega"));
    check(t.name+"/"+g.name+"/two_low_cuts",(g.new.match(/have hlow :/g)||[]).length===2);
    check(t.name+"/"+g.name+"/two_low_rewrites",(g.new.match(/rw \[hlow\] at h/g)||[]).length===2);
    check(t.name+"/"+g.name+"/two_high_rewrites",(g.new.match(/rw \[hquot\] at h/g)||[]).length===2);
   }
  }
  for(const g of [...delta.groups].reverse()){check(t.name+"/"+g.name+"/unique_new",inverse.split(g.new).length===2);inverse=inverse.replace(g.new,g.old);}
  groupCount+=delta.groups.length;check(t.name+"/whole_forward",forward===current);check(t.name+"/whole_inverse",inverse===old);
  const od=decls(old),nd=decls(current);
  check(t.name+"/declaration_names",JSON.stringify(od.map(d=>d.name))===JSON.stringify(nd.map(d=>d.name)));
  for(let j=0;j<od.length;j++){
   const b=od[j],n=nd[j],changed=delta.groups.some(g=>g.name===b.name);
   check(t.name+"/header/"+b.name,n.header===(b.name==="weighted_seven_one"&&changed?b.header.replace("(hb :","(_hb :"):b.header));
   if(!changed)check(t.name+"/unchanged_declaration/"+b.name,n.body===b.body);
  }
  const marker="theorem "+t.endpoint.split(".").at(-1);
  check(t.name+"/public_suffix",current.slice(current.indexOf(marker))===old.slice(old.indexOf(marker)));
  check(t.name+"/source_type",current.includes(marker+types.complete_source_type));
  check(t.name+"/audit_type",audit.includes("example"+types.complete_literal_audit_type));
  for(const k of ["module","endpoint","public_telescope","complete_source_type","complete_literal_audit_type","original_binders","original_premises","conclusion_implications","new_premises"])
   check(t.name+"/type_"+k,JSON.stringify(types[k])===JSON.stringify(prior[k]));
  check(t.name+"/original17_14_five",types.original_binders===17&&types.original_premises===14&&types.conclusion_implications===5&&types.new_premises===0);
  for(const kind of ["import","set_option"])check(t.name+"/"+kind,JSON.stringify(current.match(new RegExp("^"+kind+" .+$","gm")))===JSON.stringify(old.match(new RegExp("^"+kind+" .+$","gm"))));
  check(t.name+"/no_banned_terms",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s)/m.test(current));
  check(t.name+"/compile_stdout",(current.match(/^#print axioms /gm)||[]).length===t.compile_print_axioms);
  check(t.name+"/audit_stdout",(audit.match(/^#print axioms /gm)||[]).length===t.audit_print_axioms);
  check(t.name+"/no_admission",t.current_source_review===null&&t.object===null&&t.native_receipt===null);
 }
 check("exact14_groups",groupCount===14);
 check("Thirteenth_exact",files[targets[2].source.file]===files["original/thirteenth/Source.lean.txt"]);
 check("accepted47",inputs.accepted_records.length===47&&inputs.accepted_inputs===47);
 for(const k of ["accepted_records","accepted_provider_maps"])check("unchanged_"+k,JSON.stringify(inputs[k])===JSON.stringify(J("reference/OriginalAccepted47Inputs.json")[k]));
 check("graph52_88_5",closure.nodes===52&&closure.project_edges===88&&closure.standard_edges===5);
 check("node_count",Object.keys(closure.graph).length===52);check("edge_count",closure.edges.length===93);
 for(const r of inputs.accepted_records){
  check("accepted_graph/"+r.module,JSON.stringify(closure.graph[r.module])===JSON.stringify(r.imports));
  const path="reference/accepted_sources/"+r.module.replaceAll(".","/")+".lean";
  const row=reuseRows.find(x=>x.path===path)||(files[path]?{path,...H.fingerprint(files[path])}:null);
  check("accepted_source/"+r.module,!!row&&row.bytes===r.source.bytes&&row.sha256===r.source.sha256);
 }
 for(let j=0;j<targets.length;j++){
  const t=targets[j],imports=[...files[t.source.file].matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  check("target_graph/"+t.name,JSON.stringify(closure.graph[t.module])===JSON.stringify(imports));
  for(const m of imports)check("ordered_dependency/"+t.name+"/"+m,inputs.accepted_records.some(r=>r.module===m)||targets.slice(0,j).some(r=>r.module===m));
 }

 const failure=J("original_failure/ROOT_NATIVE_FAILURE.json"),run=J("original_failure/run.json"),log=files["original_failure/compile.log"];
 check("failed_original_status",failure.status==="AUTHENTICATED_NATIVE_FAILURE_NO_NEW_ACCEPTANCE");
 check("original_run_identity",failure.run===51985392957&&failure.job===160731166023);
 check("one_compile_only",run.status==="failed"&&run.native_processes_started===1&&run.stages.length===1&&run.targets.length===0);
 check("no_replay_or_audit",failure.endpoint_replays===0&&failure.full_type_audits===0&&failure.new_object_count===0);
 check("old47_preserved",failure.accepted_import_count===47&&run.latest_postcheck.status==="passed");
 check("original_counter_preserved",failure.provider_counters.original_job_log_attempts===1&&failure.provider_counters.original_artifact_attempts===0);
 check("all_four_successors_unattempted",failure.unattempted_targets.length===4&&targets.slice(1).every(t=>failure.unattempted_targets.includes(t.module)));
 check("exact_compile_log",H.fingerprint(log).sha256==="80566b63d710fa5db813c754d4c55325861b965207d81202e4fe3b34375540f7");
 for(const line of ["198:48","216:41","222:41","228:41"])check("actual_diagnostic/"+line,log.includes(".lean:"+line+": error:"));
 check("recovery_sorry_not_accepted",log.includes("sorryAx")&&failure.new_accepted_targets.length===0);
 for(const b of J("ORIGINAL_FAILURE_LOCATOR.json").source_audit_bindings)check("actual_original_body/"+b.module+"/"+b.kind,b.current_saved_body_matches_original_blob===true);

 return {schema:1,status:"PASS_AUTHOR_DATA_ONLY",check_count:checks.length,checks,limitations:"String/hash/inverse/graph checks only. No Lean, linter, model or native execution; no current independent review or acceptance implied."};
}
