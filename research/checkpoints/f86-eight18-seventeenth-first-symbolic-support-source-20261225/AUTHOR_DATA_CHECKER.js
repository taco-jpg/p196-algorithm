function verifySeventeenthFirst(files, reuseRows, apiBodies, expectedBodies, H) {
  const checks = [];
  const add = (id, passed, detail) => checks.push({id, passed: Boolean(passed), ...(detail === undefined ? {} : {detail})});
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const memo = new Map();
  const fp = b => { if (!memo.has(b)) memo.set(b,H.fingerprint(b)); return memo.get(b); };
  const J = p => { if (typeof files[p] !== "string") throw new Error("missing DATA body " + p); return JSON.parse(files[p]); };
  const ty = J("PUBLIC_TYPES.json"), s = files[ty.source.file], a = files[ty.audit.file];
  const ib = J("INPUT_BINDINGS.json"), old = J("reference/fifteenth/INPUT_BINDINGS.json");
  const g = J("EXACT_SOURCE_CLOSURE.json"), og = J("reference/fifteenth/EXACT_SOURCE_CLOSURE.json");
  const pt = J("reference/fifteenth/PUBLIC_TYPES.json");
  const z = J("authority/ZEROTAIL_ROOT_ACCEPTANCE.json"), zt = z.targets[0];
  const name = ty.endpoint.split(".").pop(), marker = "columnSum d L 9 = 18 →\n";
  const st = s.indexOf("theorem " + name) + ("theorem " + name).length;
  add("source_present", typeof s === "string");
  add("audit_present", typeof a === "string");
  add("source_full_type_exact", s.slice(st,s.indexOf(" := by",st)) === ty.complete_source_type);
  const ae = a.indexOf("\nexample") + 8;
  add("audit_full_type_exact", a.slice(ae,a.indexOf(" := by",ae)) === ty.complete_literal_audit_type);
  add("public_telescope_unchanged", ty.public_telescope === pt.public_telescope);
  add("original_17_binders", ty.original_binders === 17 && (ty.public_telescope.match(/\([A-Za-z][A-Za-z0-9_']*\s*:/g)||[]).length === 17);
  add("original_14_premises", ty.original_premises === 14);
  add("original_five_implications", ty.conclusion_implications === 5);
  add("no_new_premises", ty.new_premises === 0);
  add("parent_source_type_retained", ty.retained_source_type === pt.complete_source_type);
  add("parent_literal_type_retained", ty.retained_literal_type === pt.complete_literal_audit_type);
  add("retained_source_body_exact", ty.complete_source_type.includes(pt.complete_source_type.split(marker)[1]));
  add("retained_literal_body_exact", ty.complete_literal_audit_type.includes(pt.complete_literal_audit_type.split(marker)[1]));
  add("append_conditional_source_exact", ty.complete_source_type.endsWith(ty.new_conditional));
  add("append_conditional_audit_exact", ty.complete_literal_audit_type.endsWith(ty.new_conditional));
  add("same_conclusion_prefix", ty.complete_source_type.split(marker)[0] === pt.complete_source_type.split(marker)[0]);
  add("source_one_import", (s.match(/^import /gm)||[]).length === 1);
  add("source_import_parent", s.startsWith("import " + pt.module + "\n"));
  add("audit_import_target", a.startsWith("import " + ty.module + "\n"));
  add("source_single_axiom_print", (s.match(/^#print axioms /gm)||[]).length === 1);
  add("audit_single_axiom_print", (a.match(/^#print axioms /gm)||[]).length === 1);
  add("audit_apply_exact_original_args", a.includes("t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  add("audit_no_redundant_intro", !a.includes("intro t ht"));
  add("no_proof_placeholders", !/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom /m.test(s));
  add("no_unavailable_by_contra", !/\bby_contra\b/.test(s));
  add("source_recursion_option", s.includes("set_option maxRecDepth 1024"));
  add("source_heartbeat_option", s.includes("set_option maxHeartbeats 8000000"));
  add("source_autoimplicit_false", s.includes("set_option autoImplicit false"));
  add("source_async_false", s.includes("set_option Elab.async false"));
  add("no_original_tuple_deletion", ty.original_support_tuple_exclusions === 0);
  add("exact_raw_q17", eq(ty.conditional_raw_Q17_values,[11,12,13,14,16]));
  add("exact_four_exclusions", eq(ty.new_conditional_exclusions,[11,12,13,14]));
  add("q17_sixteen_survives", ty.forced_state.Q17 === 16 && ty.forced_state.B17 === 14 && ty.forced_state.C17 === 9);
  add("same_one_earlier_witness", (s.match(/⟨_hLseventeen, _hQsix, _hQseven, _hQeight, _hPaired,/g)||[]).length === 1);
  add("same_actual_future", s.includes("actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
  add("width_internally_derived", s.includes("late_width_room V W L (actual_width_room t d L hcan hpal) hWV hLW"));
  add("lower_nineteen_same_witness", s.includes("incoming_nineteen_lower (columnSum a V) (columnSum p W)"));
  add("upper_nineteen_same_u", s.includes("actual_nineteen_zero_upper (columnSum d L) L"));
  add("false_elim_all_rejected_branches", (s.match(/False\.elim/g)||[]).length >= 4);
  add("accepted_count_47", ib.accepted_inputs === 47 && ib.accepted_records.length === 47);
  add("pending_count_6", ib.pending_inputs === 6 && ib.pending_dependencies.length === 6);
  add("one_new_module_and_endpoint", ib.new_modules === 1 && ib.endpoints === 1);
  add("original46_records_exact", eq(ib.accepted_records.slice(0,46),old.accepted_records));
  add("original_provider_maps_exact", eq(ib.accepted_provider_maps,old.accepted_provider_maps));
  add("original45_spec_exact", eq(ib.original45_spec,old.original45_spec));
  add("no_old_native_replay", ib.old_proof_replays === 0 && ib.native_processes === 0);
  add("zero_tail_genuine_acceptance", z.status === "ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT");
  add("zero_tail_boundary_46_to_47", z.accepted_inputs_before === 46 && z.branch_closure_count_after === 47);
  const zr = ib.accepted_records[46];
  add("zero_tail_exact_original_target_record", eq(zr.original_target_record,zt));
  add("zero_tail_source_pin", zr.source.sha256 === zt.source_sha256 && zr.source.bytes === zt.source_bytes);
  add("zero_tail_object_pin", zr.object.sha256 === zt.object.sha256 && zr.object.bytes === zt.object.bytes && zr.object.git_blob === zt.object.git_blob_sha1);
  add("zero_tail_null_trace", zr.trace_sha256 === null && zt.trace_sha256 === null);
  add("zero_tail_null_key", zr.canonical_replay_key === null && zt.canonical_replay_key === null);
  add("zero_tail_original_mode", zr.object.original_mode === zt.object.original_zip_mode && zr.object.original_mode === 420);
  add("zero_tail_native_three_stages", z.original_run.native_processes_started === 3);
  add("zero_tail_old_reruns_zero", z.original_run.old_source_compilations === 0 && z.original_run.old_replays === 0);
  add("zero_tail_original_counts_preserved", z.original_run.log_attempts === 1 && z.original_run.artifact_attempts === 0);
  add("zero_tail_source_exact_retained", fp(files["reference/zero_tail/Source.lean.txt"]).sha256 === zt.source_sha256);
  add("zero_tail_audit_exact_retained", fp(files["reference/zero_tail/FullTypeAudit.lean.txt"]).sha256 === zt.audit_sha256);
  add("historical_pending_zero_preserved", old.pending_dependencies[0].module === zt.module && old.pending_dependencies[0].object === null);
  add("current_pending_zero_removed", !ib.pending_dependencies.some(x=>x.module === zt.module));
  for (let i=0;i<5;i++) add("remaining_parent_pending_exact_"+i,eq(ib.pending_dependencies[i],old.pending_dependencies[i+1]));
  const pp = ib.pending_dependencies[5], lr = J("reference/fifteenth/LOCAL_INDEPENDENT_SOURCE_REVIEW_PENDING_PUBLICATION.json");
  add("parent_current_source_pin", pp.source.sha256 === pt.source.sha256 && pp.source.bytes === pt.source.bytes);
  add("parent_current_audit_pin", pp.audit.sha256 === pt.audit.sha256 && pp.audit.bytes === pt.audit.bytes);
  add("parent_source_whole_body_exact", fp(files[pp.source.file]).sha256 === pt.source.sha256);
  add("parent_audit_whole_body_exact", fp(files[pp.audit.file]).sha256 === pt.audit.sha256);
  add("parent_local_genuine_review_status", lr.status === "PASS_UNCOMPILED");
  add("parent_local_review_candidate", lr.candidate.commit === pp.candidate);
  add("parent_local_review_exact_source", lr.source.sha256 === pp.source.sha256);
  add("parent_local_review_exact_audit", lr.audit.sha256 === pp.audit.sha256);
  add("parent_genuine_review_publication_bound", pp.independent_source_review.commit === "b11d0bc60b39f893d669da432f0c46dbd01d7672" && pp.completed_local_review.commit === null);
  add("parent_genuine_review_body_unchanged", files[pp.independent_source_review.file] === files[pp.completed_local_review.file]);
  add("parent_genuine_review_pin", eq(fp(files[pp.independent_source_review.file]), {bytes: pp.independent_source_review.bytes, sha256: pp.independent_source_review.sha256, git_blob_sha1: pp.independent_source_review.git_blob_sha1, mode: pp.independent_source_review.mode}));
  const prb = J("reference/fifteenth/INDEPENDENT_SOURCE_REVIEW_READBACK.json");
  add("parent_genuine_review_readback_commit", prb.review_commit === pp.independent_source_review.commit);
  add("parent_genuine_review_readback_pin", fp(files["reference/fifteenth/INDEPENDENT_SOURCE_REVIEW_READBACK.json"]).sha256 === pp.independent_source_review.readback.sha256);
  for (const p of ib.pending_dependencies) {
    add("pending_no_object_"+p.module,p.object === null);
    add("pending_no_native_receipt_"+p.module,p.native_receipt === null);
    add("pending_no_admission_"+p.module,p.admission === null);
    add("pending_source_body_"+p.module,fp(files[p.source.file]).sha256 === p.source.sha256);
    add("pending_audit_body_"+p.module,fp(files[p.audit.file]).sha256 === p.audit.sha256);
  }
  add("graph_current_counts",g.nodes === 54 && g.project_edges === 90 && g.standard_edges === 5);
  add("graph_boundary_counts",g.accepted_inputs === 47 && g.pending_inputs === 6 && g.new_modules === 1);
  add("graph_old_nodes_exact",Object.keys(og.graph).every(n=>eq(g.graph[n],og.graph[n])));
  add("graph_one_new_node",Object.keys(g.graph).length === Object.keys(og.graph).length+1);
  add("graph_one_target_edge",eq(g.graph[ty.module],[pt.module]));
  add("graph_old_edges_exact",eq(g.edges.slice(0,og.edges.length),og.edges));
  add("graph_new_edge_exact",eq(g.edges[og.edges.length],{from:ty.module,to:pt.module,kind:"project"}));
  add("graph_no_other_edges",g.edges.length === og.edges.length+1);
  add("graph_project_edge_count",g.edges.filter(e=>e.kind==="project").length === 90);
  add("graph_standard_edge_count",g.edges.filter(e=>e.kind==="standard").length === 5);
  const reached = new Set();
  const visit = n => { if(reached.has(n)||!(n in g.graph))return; reached.add(n);g.graph[n].forEach(visit); };
  visit(ty.module);
  add("graph_reaches_every_project_node",reached.size===54 && Object.keys(g.graph).every(n=>reached.has(n)));
  add("graph_saved_reachability_exact",eq([...reached].sort(),g.reachable_nodes));
  for(const n of Object.keys(og.graph)) add("graph_inherited_node_"+n,eq(g.graph[n],og.graph[n]));
  add("graph_accepted_bindings_47",Object.keys(g.accepted_source_bindings).length===47);
  for(const [n,r] of Object.entries(og.accepted_source_bindings))
    add("inherited_accepted_binding_"+n,eq(g.accepted_source_bindings[n],r));
  const sourceRows=[...Object.values(g.accepted_source_bindings),...ib.pending_dependencies.map(x=>x.source),ty.source];
  for (const r of sourceRows) {
    if(typeof files[r.file]==="string") {
      add("actual_source_import_body_"+r.file,fp(files[r.file]).sha256===r.sha256);
      const node=r.file===ty.source.file?ty.module:
        Object.keys(g.accepted_source_bindings).find(n=>g.accepted_source_bindings[n].file===r.file) ??
        ib.pending_dependencies.find(n=>n.source.file===r.file)?.module;
      const imports=[...files[r.file].matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
      add("actual_source_import_edges_"+r.file,eq(imports,g.graph[node]));
    }
  }
  const parentMap=new Map(J("reference/fifteenth/SOURCE_MANIFEST.json").files.map(r=>[r.path,r]));
  add("reuse_exact46",reuseRows.length===46);
  const reusePathSet=new Set();
  for(const r of reuseRows) {
    reusePathSet.add(r.path);
    const p=parentMap.get(r.path);
    add("reuse_parent_row_"+r.path,Boolean(p));
    add("reuse_parent_bytes_"+r.path,p?.bytes===r.bytes);
    add("reuse_parent_sha256_"+r.path,p?.sha256===r.sha256);
    add("reuse_parent_git_"+r.path,p?.git_blob_sha1===r.git_blob_sha1);
    add("reuse_parent_mode_"+r.path,p?.mode===r.mode&&r.mode==="100644");
  }
  add("reuse_paths_unique",reusePathSet.size===46);
  const comp=J("SOURCE_COMPOSITION.json");
  add("exact48_private_copies",comp.private_exact_copies.length===48);
  add("one_private_adaptation",comp.explicit_adaptations.length===1);
  for(const r of comp.private_exact_copies) {
    const body=r.exact_copied_body,provider=files[r.provider_file];
    add("copy_current_span_"+r.name,s.slice(r.current_character_offset,r.current_character_offset+body.length)===body);
    add("copy_provider_span_"+r.name,provider.slice(r.provider_character_offset,r.provider_character_offset+body.length)===body);
    add("copy_body_pin_"+r.name,eq(fp(body),r.body_identity));
    add("copy_provider_pin_"+r.name,eq(fp(provider),r.provider_body_identity));
    add("copy_current_utf8_offset_"+r.name,H.utf8(s.slice(0,r.current_character_offset)).length===r.current_utf8_byte_offset);
    add("copy_provider_utf8_offset_"+r.name,H.utf8(provider.slice(0,r.provider_character_offset)).length===r.provider_utf8_byte_offset);
  }
  for(const r of comp.explicit_adaptations) {
    let forward=r.original_body,back=r.current_body;
    let unique=true;
    for(const [oldText,newText] of r.replacements) {
      if(forward.split(oldText).length!==2)unique=false;
      forward=forward.replace(oldText,newText);
    }
    for(const [oldText,newText] of [...r.replacements].reverse()) {
      if(back.split(newText).length!==2)unique=false;
      back=back.replace(newText,oldText);
    }
    add("adaptation_three_groups_"+r.name,r.groups===3&&r.replacements.length===3);
    add("adaptation_unique_spans_"+r.name,unique);
    add("adaptation_forward_"+r.name,forward===r.current_body);
    add("adaptation_inverse_"+r.name,back===r.original_body);
    add("adaptation_original_in_parent_"+r.name,files[r.provider_file].includes(r.original_body));
    add("adaptation_current_in_source_"+r.name,s.includes(r.current_body));
    add("adaptation_original_pin_"+r.name,eq(fp(r.original_body),r.original_identity));
    add("adaptation_current_pin_"+r.name,eq(fp(r.current_body),r.current_identity));
  }
  const decls=J("DECLARATION_BINDINGS.json").declarations;
  add("exact87_declarations",decls.length===87);
  add("declaration_names_unique",new Set(decls.map(x=>x.name)).size===decls.length);
  add("source84_theorems",(s.match(/^(?:private )?theorem /gm)||[]).length===84);
  add("source3_definitions",(s.match(/^(?:private )?(?:def|abbrev|structure) /gm)||[]).length===3);
  for(const r of decls) {
    add("decl_body_span_"+r.name,s.slice(r.character_offset,r.character_offset+r.body.length)===r.body);
    add("decl_header_prefix_"+r.name,r.body.startsWith(r.header));
    add("decl_body_pin_"+r.name,eq(fp(r.body),r.body_identity));
    add("decl_header_pin_"+r.name,eq(fp(r.header),r.header_identity));
    add("decl_utf8_offset_"+r.name,H.utf8(s.slice(0,r.character_offset)).length===r.utf8_byte_offset);
  }
  const apis=J("API_BINDINGS.json").bindings;
  add("exact20_API_headers",apis.length===20);
  for(const r of apis) {
    const b=apiBodies[r.provider_file]??files[r.provider_file];
    add("API_body_pin_"+r.name,eq(fp(b),r.provider));
    add("API_header_span_"+r.name,b.slice(r.character_offset,r.character_offset+r.header.length)===r.header);
    add("API_header_pin_"+r.name,eq(fp(r.header),r.header_identity));
    add("API_utf8_offset_"+r.name,H.utf8(b.slice(0,r.character_offset)).length===r.utf8_byte_offset);
    add("API_name_used_"+r.name,s.includes(r.name));
  }
  const raw=s.slice(s.indexOf("private def SeventeenCases"),s.indexOf("private theorem one_seventeen_cases"));
  const rawRows=[...raw.matchAll(/t = (\d+) ∧ r = (\d+) ∧ q = (\d+) ∧ a = (\d+) ∧ b = (\d+) ∧ c = (\d+) ∧ k = (\d+)/g)]
    .map(m=>m.slice(1).map(Number));
  add("literal_five_raw_rows",eq(rawRows,[[2,5,11,0,1,0,1],[2,5,12,0,1,1,1],[3,6,13,1,0,0,1],[3,6,14,1,0,1,1],[3,7,16,1,1,1,1]]));
  add("retained_incoming_nine_obstruction",comp.private_exact_copies.filter(r=>["IncomingNineState","incoming_nine_step","incoming_nine_impossible"].includes(r.name)).length===3);
  add("two_actual_incoming_nine_uses",(s.match(/exact False\.elim \(incoming_zero_eighteen_impossible/g)||[]).length===2);
  add("future_fourteen_exclusion_present",s.includes("actual_q_seventeen_fourteen_impossible"));
  add("same_thirteen_nineteen_contradiction",s.includes("Nat.le_trans hLower hUpper"));
  add("new_conditional_twelve_conjuncts",(ty.new_conditional.match(/∧/g)||[]).length===11);
  const readiness=J("READINESS.json");
  add("readiness_not_accepted",readiness.status==="NOT_READY_FOR_NATIVE_ACCEPTANCE");
  add("current_target_has_no_object",readiness.current_target_object===null);
  add("current_target_has_no_receipt",readiness.current_target_native_receipt===null);
  add("current_source_review_pending",readiness.source_review===null);
  add("accepted_ZeroTail_restore_only",readiness.accepted_zero_tail_restore_only===true);
  for(const [k,v] of Object.entries(readiness.actions))add("execution_zero_"+k,v===0);
  const inputPaths=new Set();
  for(const r of expectedBodies) {
    const b=files[r.path];inputPaths.add(r.path);
    add("complete_current_body_"+r.path,typeof b==="string");
    const actual=fp(b);
    add("complete_current_bytes_"+r.path,actual.bytes===r.bytes);
    add("complete_current_sha256_"+r.path,actual.sha256===r.sha256);
    add("complete_current_git_"+r.path,actual.git_blob_sha1===r.git_blob_sha1);
    add("complete_current_mode_"+r.path,r.mode==="100644"&&actual.mode===r.mode);
  }
  add("current_input_paths_unique",inputPaths.size===expectedBodies.length);
  const failures=checks.filter(x=>!x.passed);
  return {schema:1,status:failures.length?"FAIL_SOURCE_DATA_ONLY":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",
    check_count:checks.length,checks,failures,source:fp(s),audit:fp(a),
    source_review:false,native_runs:0,model_runs:0,helpers_run:0,provider_acquisitions:0,ref_mutations:0};
}

