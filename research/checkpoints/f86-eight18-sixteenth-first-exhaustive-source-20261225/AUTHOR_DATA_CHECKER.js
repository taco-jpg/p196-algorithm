function verifySixteenthFirstCases(files, reuseRows, inheritedRows, apiBodies, expectedBodies, H) {
  const checks = [], add=(id,passed)=>checks.push({id,passed:Boolean(passed)});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const memo=new Map(), fp=b=>{if(!memo.has(b))memo.set(b,H.fingerprint(b));return memo.get(b);};
  const J=p=>{if(typeof files[p]!=="string")throw Error("missing DATA file "+p);return JSON.parse(files[p]);};
  const ty=J("PUBLIC_TYPES.json"),pt=J("reference/seventeenth/PUBLIC_TYPES.json");
  const s=files[ty.source.file],a=files[ty.audit.file],parent=files["reference/seventeenth/Source.lean.txt"];
  const name=ty.endpoint.split(".").pop(),start=s.indexOf("theorem "+name)+("theorem "+name).length,ae=a.indexOf("\nexample")+8;
  add("source_exact_type",s.slice(start,s.indexOf(" := by",start))===ty.complete_source_type);
  add("audit_exact_literal_type",a.slice(ae,a.indexOf(" := by",ae))===ty.complete_literal_audit_type);
  add("original_telescope_exact",ty.public_telescope===pt.public_telescope);
  add("seventeen_binders",ty.original_binders===17&&(ty.public_telescope.match(/\([A-Za-z][A-Za-z0-9_']*\s*:/g)||[]).length===17);
  add("fourteen_premises",ty.original_premises===14);
  add("five_conclusion_implications",ty.conclusion_implications===5);
  add("zero_new_premises",ty.new_premises===0);
  add("exact_retained_source_type",ty.retained_source_type===pt.complete_source_type);
  add("exact_retained_literal_type",ty.retained_literal_type===pt.complete_literal_audit_type);
  const marker="columnSum d L 9 = 18 →\n";
  add("entire_parent_source_retained",ty.complete_source_type.includes(pt.complete_source_type.split(marker)[1]));
  add("entire_parent_literal_retained",ty.complete_literal_audit_type.includes(pt.complete_literal_audit_type.split(marker)[1]));
  add("new_source_conditional_exact",ty.complete_source_type.endsWith(ty.new_conditional));
  add("new_literal_conditional_exact",ty.complete_literal_audit_type.endsWith(ty.new_literal_conditional));
  add("only_parent_import",s.startsWith("import "+pt.module+"\n")&&(s.match(/^import /gm)||[]).length===1);
  add("audit_target_import",a.startsWith("import "+ty.module+"\n"));
  add("audit_no_reintroduced_binders",!a.includes("intro t ht"));
  add("audit_exact_original_argument_application",a.includes("t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  add("source_no_placeholders",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom /m.test(s));
  add("source_no_by_contra",!/\bby_contra\b/.test(s));
  add("source_recdepth_1024",s.includes("set_option maxRecDepth 1024"));
  add("source_heartbeat_8000000",s.includes("set_option maxHeartbeats 8000000"));
  add("source_autoimplicit_false",s.includes("set_option autoImplicit false"));
  add("source_async_false",s.includes("set_option Elab.async false"));
  add("source_one_axiom_print",(s.match(/^#print axioms /gm)||[]).length===1);
  add("audit_one_axiom_print",(a.match(/^#print axioms /gm)||[]).length===1);
  const literalRows=[[3,6,13,7,0,0,0,0],[3,6,13,8,0,0,1,0],[4,8,17,16,0,0,1,1],[4,8,18,17,0,1,0,1],[4,8,18,18,0,1,1,1]];
  add("five_exact_necessary_rows",eq(ty.necessary_rows,literalRows));
  const pred=s.slice(s.indexOf("def SixteenthFirstCases"),s.indexOf("private theorem sixteenth_scalar_support"));
  const parsed=[...pred.matchAll(/u = (\d+) ∧ t = (\d+) ∧ r = (\d+) ∧ q = (\d+) ∧ a = (\d+) ∧ b = (\d+) ∧ c = (\d+) ∧ k = (\d+)/g)].map(m=>m.slice(1).map(Number));
  add("predicate_exact_rows",eq(parsed,literalRows));
  add("no_original_tuple_deletion",ty.original_support_tuple_exclusions===0);
  add("all_five_first_row_branches_retained",ty.remaining_first_joint_row_branches===5);
  add("same_prior_first_row",s.includes("hPrior.1.2 hUten hQnine hQten hk hU13 hU14"));
  add("width_internal",s.includes("actual_width_room t d L hcan hpal"));
  add("same_reflected_Q_equation",s.includes("high_step (Q U L) L 16 hi16 hQ"));
  add("same_Q_growth_emission",s.includes("grow_step (Q U L) L 15 hi16 hQ hg"));
  add("same_future_B_reflected_equation",s.includes("high_step (nextColumns (Q U L) L) (L + 1) 16 hiB16 hB"));
  add("actual_B_cut_hypothesis",s.includes("(hBHigh16 : carry (nextColumns (Q U L) L) (L + 1 - 16) = 1)"));
  add("dependent_substitution_before_cases",s.indexOf("subst t")<s.indexOf("rcases huCases")&&s.indexOf("subst r")<s.indexOf("rcases huCases")&&s.indexOf("subst q")<s.indexOf("rcases huCases")&&s.indexOf("subst k")<s.indexOf("rcases huCases"));
  add("only_closed_guard_decide_source",s.includes("all_goals unfold SixteenthFirstCases\n  all_goals revert hTZero hROne hFuture\n  all_goals decide"));
  add("source_five_u_values",s.includes("u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4"));
  for(const n of ["haCases","hbCases","hcCases","hsCases"])add("explicit_actual_bit_"+n,s.includes("all_goals rcases "+n+" with rfl | rfl"));
  const ib=J("INPUT_BINDINGS.json"),old=J("reference/seventeenth/INPUT_BINDINGS.json");
  add("current47_accepted",ib.accepted_inputs===47&&ib.accepted_records.length===47);
  add("all47_records_unchanged",eq(ib.accepted_records,old.accepted_records));
  add("provider_maps_unchanged",eq(ib.accepted_provider_maps,old.accepted_provider_maps));
  add("original45_spec_unchanged",eq(ib.original45_spec,old.original45_spec));
  add("current7_pending",ib.pending_inputs===7&&ib.pending_dependencies.length===7);
  add("older6_pending_unchanged",eq(ib.pending_dependencies.slice(0,6),old.pending_dependencies));
  add("one_new_module_endpoint",ib.new_modules===1&&ib.endpoints===1);
  add("no_old_proof_replay",ib.old_proof_replays===0&&ib.native_processes===0);
  const pp=ib.pending_dependencies[6];
  add("parent_commit_exact",pp.candidate==="500188cef96db4eff9c494bada62a8e06e7e757d");
  add("parent_full_source_pin",fp(files[pp.source.file]).sha256===pp.source.sha256&&pp.source.sha256===pt.source.sha256);
  add("parent_full_audit_pin",fp(files[pp.audit.file]).sha256===pp.audit.sha256&&pp.audit.sha256===pt.audit.sha256);
  add("parent_review_honestly_pending",pp.independent_source_review===null);
  for(const r of ib.pending_dependencies){
    add("pending_no_object_"+r.module,r.object===null);
    add("pending_no_native_"+r.module,r.native_receipt===null);
    add("pending_no_admission_"+r.module,r.admission===null);
    add("pending_source_body_"+r.module,fp(files[r.source.file]).sha256===r.source.sha256);
    add("pending_audit_body_"+r.module,fp(files[r.audit.file]).sha256===r.audit.sha256);
  }
  const z=J("authority/ZEROTAIL_ROOT_ACCEPTANCE.json");
  add("current_zero_tail_genuinely_accepted",z.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT");
  add("current_zero_tail_original_object_unchanged",eq(ib.accepted_records[46].original_target_record,z.targets[0]));
  add("genuine_fifteenth_source_review_retained",J("reference/fifteenth/INDEPENDENT_SOURCE_REVIEW.json").status==="PASS_UNCOMPILED");
  const g=J("EXACT_SOURCE_CLOSURE.json"),og=J("reference/seventeenth/EXACT_SOURCE_CLOSURE.json");
  add("graph55_91_5",g.nodes===55&&g.project_edges===91&&g.standard_edges===5);
  add("graph47_7_1",g.accepted_inputs===47&&g.pending_inputs===7&&g.new_modules===1);
  add("old54_nodes_exact",Object.keys(og.graph).every(n=>eq(g.graph[n],og.graph[n])));
  add("one_new_graph_node",Object.keys(g.graph).length===55&&Object.keys(og.graph).length===54);
  add("new_only_parent_edge",eq(g.graph[ty.module],[pt.module]));
  add("older_edges_exact",eq(g.edges.slice(0,og.edges.length),og.edges));
  add("one_new_project_edge",g.edges.length===og.edges.length+1&&eq(g.edges[og.edges.length],{from:ty.module,to:pt.module,kind:"project"}));
  add("project_edge_census",g.edges.filter(x=>x.kind==="project").length===91);
  add("standard_edge_census",g.edges.filter(x=>x.kind==="standard").length===5);
  add("accepted_source_bindings_unchanged",eq(g.accepted_source_bindings,og.accepted_source_bindings));
  const reached=new Set(),visit=n=>{if(reached.has(n)||!(n in g.graph))return;reached.add(n);g.graph[n].forEach(visit);};visit(ty.module);
  add("complete_reachable_graph",reached.size===55&&Object.keys(g.graph).every(n=>reached.has(n)));
  add("stored_reachability_exact",eq([...reached].sort(),g.reachable_nodes));
  for(const r of [...ib.pending_dependencies,{module:ty.module,source:ty.source}]){
    add("actual_import_"+r.module,eq([...files[r.source.file].matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),g.graph[r.module]));
  }
  const parentMap=new Map(J("reference/seventeenth/SOURCE_MANIFEST.json").files.map(r=>[r.path,r]));
  add("46_accepted_reused_sources",reuseRows.length===46);
  for(const r of [...reuseRows,...inheritedRows]){
    const pr=parentMap.get(r.path);
    add("reuse_parent_path_"+r.path,Boolean(pr));
    add("reuse_parent_bytes_"+r.path,pr?.bytes===r.bytes);
    add("reuse_parent_sha256_"+r.path,pr?.sha256===r.sha256);
    add("reuse_parent_git_"+r.path,pr?.git_blob_sha1===r.git_blob_sha1);
    add("reuse_parent_mode_"+r.path,pr?.mode===r.mode&&r.mode==="100644");
  }
  const comp=J("SOURCE_COMPOSITION.json");
  add("nine_exact_private_copies",comp.private_exact_copies.length===9);
  add("no_modified_copy",comp.explicit_adaptations.length===0);
  for(const r of comp.private_exact_copies){
    const b=files[r.provider_file];
    add("copy_current_span_"+r.name,s.slice(r.current_character_offset,r.current_character_offset+r.exact_copied_body.length)===r.exact_copied_body);
    add("copy_provider_span_"+r.name,b.slice(r.provider_character_offset,r.provider_character_offset+r.exact_copied_body.length)===r.exact_copied_body);
    add("copy_body_pin_"+r.name,eq(fp(r.exact_copied_body),r.body_identity));
    add("copy_provider_pin_"+r.name,eq(fp(b),r.provider_body_identity));
    add("copy_current_byte_offset_"+r.name,H.utf8(s.slice(0,r.current_character_offset)).length===r.current_utf8_byte_offset);
    add("copy_provider_byte_offset_"+r.name,H.utf8(b.slice(0,r.provider_character_offset)).length===r.provider_utf8_byte_offset);
  }
  const ds=J("DECLARATION_BINDINGS.json").declarations;
  add("thirteen_declarations",ds.length===13);
  add("twelve_theorems",(s.match(/^(?:private )?theorem /gm)||[]).length===12);
  add("one_public_definition",(s.match(/^def /gm)||[]).length===1);
  add("unique_declaration_names",new Set(ds.map(d=>d.name)).size===13);
  for(const d of ds){
    add("decl_span_"+d.name,s.slice(d.character_offset,d.character_offset+d.body.length)===d.body);
    add("decl_header_"+d.name,d.body.startsWith(d.header));
    add("decl_body_pin_"+d.name,eq(fp(d.body),d.body_identity));
    add("decl_header_pin_"+d.name,eq(fp(d.header),d.header_identity));
    add("decl_byte_offset_"+d.name,H.utf8(s.slice(0,d.character_offset)).length===d.utf8_byte_offset);
  }
  const ap=J("API_BINDINGS.json").bindings;
  add("fourteen_API_headers",ap.length===14);
  for(const r of ap){
    const b=apiBodies[r.provider_file]??files[r.provider_file];
    add("API_full_body_"+r.name,eq(fp(b),r.provider));
    add("API_header_span_"+r.name,b.slice(r.character_offset,r.character_offset+r.header.length)===r.header);
    add("API_header_pin_"+r.name,eq(fp(r.header),r.header_identity));
    add("API_header_byte_offset_"+r.name,H.utf8(b.slice(0,r.character_offset)).length===r.utf8_byte_offset);
    add("API_name_used_"+r.name,s.includes(r.name));
  }
  const ready=J("READINESS.json");
  add("native_readiness_pending",ready.status==="NOT_READY_FOR_NATIVE_ACCEPTANCE");
  add("current_review_pending",ready.source_review===null);
  add("current_object_absent",ready.current_target_object===null);
  add("current_receipt_absent",ready.current_target_native_receipt===null);
  for(const [k,v]of Object.entries(ready.actions))add("no_execution_"+k,v===0);
  const paths=new Set();
  for(const r of expectedBodies){
    const b=files[r.path];paths.add(r.path);
    add("whole_current_body_"+r.path,typeof b==="string");
    const v=fp(b);
    add("whole_current_bytes_"+r.path,v.bytes===r.bytes);
    add("whole_current_sha256_"+r.path,v.sha256===r.sha256);
    add("whole_current_git_"+r.path,v.git_blob_sha1===r.git_blob_sha1);
    add("whole_current_mode_"+r.path,r.mode==="100644"&&v.mode===r.mode);
  }
  add("input_paths_unique",paths.size===expectedBodies.length);
  const failures=checks.filter(c=>!c.passed);
  return {schema:1,status:failures.length?"FAIL_SOURCE_DATA_ONLY":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",check_count:checks.length,checks,failures,source:fp(s),audit:fp(a),proof_or_model_evaluation:false,native_runs:0,provider_acquisitions:0,ref_mutations:0};
}
