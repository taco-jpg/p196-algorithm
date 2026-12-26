function verifyAliasRepair(files, reuseRows, H) {
  const checks = [];
  const C = (name, ok) => checks.push({name, passed: !!ok});
  const J = p => JSON.parse(files[p]);
  const equal = (a,b) => H.canon(a) === H.canon(b);
  const pin = (name, text, wanted) => {
    const p = H.pins(text);
    for (const k of ["bytes","sha256","git_blob_sha1"]) C(name+"_"+k,p[k]===wanted[k]);
  };
  const targets=J("TARGETS.json"), delta=J("SOURCE_DELTA.json"), types=J("PUBLIC_TYPES.json");
  const oldTypes=J("prior/PUBLIC_TYPES.json"), oldTargets=J("prior/TARGETS.json");
  const failure=J("original_failure/ROOT_ORIGINAL_FAILURE.json"),run=J("original_failure/run.json");
  C("four_current_targets",targets.length===4);
  C("exact_two_alias_repairs",delta.groups.length===2&&delta.total_added_bytes===56);
  C("actual_zero_failure_only",failure.new_accepted_modules===0&&failure.actual_native_stages===1&&failure.actual_stage.returncode===1&&failure.actual_stage.module===targets[0].module);
  C("three_later_targets_unattempted",equal(failure.unattempted_targets,targets.slice(1).map(x=>x.module)));
  C("actual_run_identity",run.source_commit==="7261e928086e9134b7f68ca1412bbea743b64c4b"&&run.status==="failed"&&run.stages.length===1&&run.targets.length===0);
  C("original_only_one_launch",run.native_launch_attempts===1&&run.native_processes_started===1);
  C("failure_postguards_preserved",failure.actual_stage.postcheck.status==="passed"&&failure.actual_stage.postcheck.accepted_import_count===48&&failure.actual_stage.postcheck.runtime.actual_entries===5151);
  pin("actual_compile_log",files["original_failure/compile.log"],{bytes:340,sha256:"7c0037f71d3b504aa4a3ecea3562a77c08d7ae13a0921da8674a0658631b78b5",git_blob_sha1:"c01649fb895edf0ed8026cd38a486f917f18a438"});
  C("actual_error_line689",files["original_failure/compile.log"].includes(".lean:689:4: error: omega")&&files["original_failure/compile.log"].includes("↑(T B N 9)"));
  const headers=s=>[...s.matchAll(/^(?:private\s+)?(?:theorem|lemma|def|abbrev|structure|inductive)\s+\S+/gm)].map((m,i,a)=>{const b=s.slice(m.index,a[i+1]?.index??s.length);const z=b.indexOf(":=");return b.slice(0,z<0?b.indexOf("\n"):z);});
  for(const t of targets){
    const old=files[t.original_source.file],cur=files[t.source.file],audit=files[t.audit.file],g=delta.groups.find(x=>x.name===t.name);
    const ty=types.targets.find(x=>x.name===t.name),oty=oldTypes.targets.find(x=>x.name===t.name),ot=oldTargets.find(x=>x.name===t.name);
    pin(t.name+"_current_source",cur,t.source);pin(t.name+"_original_source",old,t.original_source);pin(t.name+"_audit",audit,t.audit);
    C(t.name+"_old_original_source_binding",equal(H.pins(old),{bytes:ot.source.bytes,sha256:ot.source.sha256,git_blob_sha1:ot.source.git_blob_sha1}));
    const originalAudit=failure.whole_source_audit_bindings.find(x=>x.module===t.module&&x.kind==="audit");
    pin(t.name+"_audit_actual_original",audit,originalAudit);
    if(g){
      C(t.name+"_unique_forward_span",old.split(g.old).length===2);
      C(t.name+"_unique_inverse_span",cur.split(g.new).length===2);
      C(t.name+"_whole_forward",old.replace(g.old,g.new)===cur);
      C(t.name+"_whole_inverse",cur.replace(g.new,g.old)===old);
      C(t.name+"_single_definitional_line",g.new.replace("    change T B N 9 = _ at h\n","")===g.old);
      C(t.name+"_exact_28_bytes",H.pins(cur).bytes-H.pins(old).bytes===28);
      C(t.name+"_correct_observation",g.classification===(t.name==="zero"?"OBSERVED_COMPILE_FAILURE_REPAIR":"STATIC_ONLY_UNATTEMPTED_COPY_REPAIR"));
    } else C(t.name+"_whole_source_unchanged",cur===old);
    C(t.name+"_all_declaration_headers_exact",equal(headers(cur),headers(old)));
    C(t.name+"_imports_options_exact",equal(cur.split("\n").filter(x=>/^(import |set_option |open |namespace )/.test(x)),old.split("\n").filter(x=>/^(import |set_option |open |namespace )/.test(x))));
    C(t.name+"_full_source_type_exact",ty.complete_source_type===oty.complete_source_type&&cur.includes(ty.complete_source_type));
    C(t.name+"_full_literal_audit_type_exact",ty.complete_literal_audit_type===oty.complete_literal_audit_type&&audit.includes(ty.complete_literal_audit_type));
    C(t.name+"_public_telescope_exact",ty.public_telescope===oty.public_telescope);
    C(t.name+"_types_keep_initial_LF",ty.complete_source_type.startsWith("\n")&&ty.complete_literal_audit_type.startsWith("\n"));
    const n="theorem "+t.endpoint.split(".").pop(),i=old.indexOf(n),k=cur.indexOf(n);
    C(t.name+"_public_suffix_exact",i>=0&&k>=0&&old.slice(i)===cur.slice(k));
    C(t.name+"_original17_14_five",t.original_binders===17&&t.original_premises===14&&t.conclusion_implications===5);
    C(t.name+"_current_source_review_pending",t.current_source_review===null&&t.native_acceptance===null);
    C(t.name+"_type_source_binding",equal(ty.source,t.source)&&equal(ty.audit,t.audit));
  }
  const ib=J("INPUT_BINDINGS.json"),oldIB=J("prior/INPUT_BINDINGS.json"),cl=J("EXACT_SOURCE_CLOSURE.json"),oldCl=J("prior/EXACT_SOURCE_CLOSURE.json"),imports=J("prior/accepted_imports.json");
  C("exact48_accepted_records",ib.accepted_records.length===48&&equal(ib.accepted_records,oldIB.accepted_records));
  C("all_original_provider_maps_exact",equal(ib.accepted_provider_maps,oldIB.accepted_provider_maps));
  C("actual_manifest48",imports.imports.length===48);
  C("source_graph52_88_5",cl.nodes===52&&cl.project_edges===88&&cl.standard_edges===5&&Object.keys(cl.graph).length===52);
  C("graph_and_edges_exact",equal(cl.graph,oldCl.graph)&&equal(cl.edges,oldCl.edges));
  C("48_reuse_rows",reuseRows.length===48&&new Set(reuseRows.map(x=>x.module)).size===48);
  for(const a of reuseRows){
    const b=cl.accepted_source_bindings[a.module],old=oldCl.accepted_source_bindings[a.module];
    C("reuse_"+a.module+"_original_descriptor",equal(a.original_binding,old));
    C("reuse_"+a.module+"_path",b.file===a.path);
    for(const k of ["bytes","sha256","git_blob_sha1","mode"])C("reuse_"+a.module+"_"+k,b[k]===old[k]&&a[k]===old[k]);
    C("reuse_"+a.module+"_old_git_path",a.prior_current_path==="current_repair/"+old.file);
    C("reuse_"+a.module+"_provider_history",equal(b.original_binding,old.original_binding));
  }
  for(const t of targets){const x=cl.targets.find(x=>x.module===t.module);C(t.name+"_closure_source",equal(x.source,t.source));C(t.name+"_closure_audit",equal(x.audit,t.audit));C(t.name+"_actual_import_graph",equal(t.source_imports,cl.graph[t.module]));}
  const api=J("API_BINDINGS.json"),definition=files[api.accepted_definition.file];
  C("accepted_T_definition",typeof definition==="string"&&definition.includes(api.accepted_definition.exact_definition));
  pin("accepted_T_definition_body",definition,api.accepted_definition);
  const prior=J("PRIOR_PACKET_BINDING.json");
  C("prior_genuine_review_historical",prior.review.commit==="020145166ecd658765efa40cfcab9c79aef8c172"&&prior.review.historical===true&&prior.review.current_approval===false);
  pin("whole_prior_review",files[prior.review.file],prior.review);
  const seven=cl.current_seven_admission;pin("genuine_Seven_admission",files[seven.file],seven);
  C("Seven_restore_only",ib.old_source_compilations===0&&ib.old_replays===0&&ib.child_provider_requests===0);
  const failed=checks.filter(x=>!x.passed);
  return {schema:1,status:failed.length?"FAIL":"PASS_UNCOMPILED_DATA_ONLY",check_count:checks.length,failed:failed.length,checks,qualification:"DATA checks do not elaborate Lean or establish native acceptance."};
}
