function verifyThirteenthSource(input,H) {
 const checks=[];const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const f=input.files,parse=p=>JSON.parse(f[p]),types=parse("PUBLIC_TYPES.json");
 const sp=types.source.file,source=f[sp],audit=f[types.audit.file],endpoint=types.endpoint.split(".").pop();
 const ownType=source.split("theorem "+endpoint)[1].split(" := by")[0];
 const literal=audit.slice(audit.indexOf("example")+7,audit.indexOf(" := by"));
 check("source_identity",JSON.stringify(H.fingerprint(source))===JSON.stringify(input.source_identity));
 check("audit_identity",JSON.stringify(H.fingerprint(audit))===JSON.stringify(input.audit_identity));
 check("exact_full_source_type",ownType===types.complete_source_type);
 check("exact_full_literal_type",literal===types.complete_literal_audit_type);
 check("original_telescope_unchanged",types.public_telescope===input.parent_types.public_telescope);
 check("retained_complete_source_type",types.retained_source_type===input.parent_types.complete_source_type);
 check("retained_complete_literal_type",types.retained_literal_type===input.parent_types.complete_literal_audit_type);
 check("original_17_binders",types.original_binders===17);
 check("original_14_premises",types.original_premises===14);
 check("five_conclusion_implications",types.conclusion_implications===5);
 check("no_new_public_premises",types.new_premises===0);
 check("new_source_unchanged_after_early_freeze",source===input.early_source);
 check("audit_two_exact_repairs",audit===input.early_audit.replace(input.redundant_intro,"").replace("example :\n","example\n"));
 check("audit_no_redundant_intro",!audit.includes(input.redundant_intro));
 check("audit_direct_full_application",audit.includes(" := by\n  exact "+types.endpoint+"\n"));
 check("audit_has_exact_axiom_print",audit.includes("#print axioms "+types.endpoint));
 check("source_has_no_axiom_print",!source.includes("#print axioms"));
 check("no_forbidden_proof_forms",!/\b(sorry|admit|native_decide)\b/.test(source)&&!/^axiom /m.test(source));
 check("single_direct_import",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify([input.parent_module]));
 check("prior_endpoint_same_arguments",source.includes("OuterElevenTenEightEighteenTwelfthZero.actual196_0001000_ten_eight_eighteen_twelfth_zero\n      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine"));
 check("actual_future_same_arguments",source.includes("actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
 check("accepted_width_and_Q8_only",source.includes("have hLseventeen : 17 ≤ L := hEarlier.1")&&source.includes("have hQeight : Q (columnSum d L) L 8 = 0 := hEarlier.2.2.2.1"));
 check("retains_prior_conjunction",source.includes("refine ⟨hPrior, ?_⟩"));
 check("prior_trigger_zero_state",source.includes("hPrior.1.1.2 hUten hQnine hQten hk")&&source.includes("hPrior.2 hUten hQnine hQten hk"));
 const c=parse("EXACT_SOURCE_CLOSURE.json"),i=parse("INPUT_BINDINGS.json");
 check("accepted_inputs_46",c.accepted_inputs===46&&i.accepted_inputs===46);
 check("pending_inputs_3",c.pending_inputs===3&&i.pending_inputs===3);
 check("target_scope_one_one",c.new_modules===1&&i.endpoints===1);
 check("closure_50_86_5",c.nodes===50&&c.project_edges===86&&c.standard_edges===5);
 check("graph_node_count",Object.keys(c.graph).length===50);
 check("project_edge_count",c.edges.filter(x=>x.kind==="project").length===86);
 check("standard_edge_count",c.edges.filter(x=>x.kind!=="project").length===5);
 check("exact_accepted_records",JSON.stringify(i.accepted_records)===JSON.stringify(input.parent_inputs.accepted_records));
 check("exact_accepted_provider_maps",JSON.stringify(i.accepted_provider_maps)===JSON.stringify(input.parent_inputs.accepted_provider_maps));
 check("original45_spec_preserved",JSON.stringify(i.original45_spec)===JSON.stringify(input.parent_inputs.original45_spec));
 check("all_old_graph_nodes_preserved",Object.entries(input.parent_closure.graph).every(([k,v])=>JSON.stringify(c.graph[k])===JSON.stringify(v)));
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of c.graph[m]||[])if(c.graph[d])visit(d);}visit(types.module);
 check("reachable_closure_exact",seen.size===50&&[...seen].every(x=>c.reachable_nodes.includes(x)));
 for(const edge of c.edges){check("edge_from:"+edge.from+":"+edge.to,!!c.graph[edge.from]&&c.graph[edge.from].includes(edge.to));if(edge.kind==="project")check("project_target:"+edge.from+":"+edge.to,!!c.graph[edge.to]);}
 for(const [mod,row]of Object.entries(c.accepted_source_bindings)){
   const old=input.parent_closure.accepted_source_bindings[mod],reuse=input.reuse_rows.find(x=>x.path===row.file);
   check("accepted_record:"+mod,JSON.stringify(row)===JSON.stringify(old));
   check("accepted_source_sha:"+mod,!!reuse&&reuse.sha256===row.sha256);
   check("accepted_source_git:"+mod,!!reuse&&reuse.git_blob_sha1===row.git_blob_sha1);
   check("accepted_source_bytes:"+mod,!!reuse&&reuse.bytes===row.bytes);
   check("accepted_source_mode:"+mod,!!reuse&&reuse.mode===row.mode);
 }
 for(const dep of c.pending_source_bindings){
   for(const field of ["source","audit"]){const b=f[dep[field].file];check("pending_body:"+dep.module+":"+field,typeof b==="string");if(typeof b==="string"){const fp=H.fingerprint(b);check("pending_identity:"+dep.module+":"+field,fp.bytes===dep[field].bytes&&fp.sha256===dep[field].sha256&&fp.git_blob_sha1===dep[field].git_blob_sha1);}}
   check("pending_no_object:"+dep.module,dep.object===null&&dep.native_receipt===null&&dep.admission===null);
 }
 const comp=parse("SOURCE_COMPOSITION.json");check("24_exact_private_copies",comp.copies.length===24);
 for(const copy of comp.copies){
   const ps=f[copy.provider_file];check("copy_provider_identity:"+copy.name,H.fingerprint(ps).sha256===copy.provider_source.sha256);
   check("copy_exact_parent:"+copy.name,ps.slice(copy.provider_start_utf16,copy.provider_start_utf16+copy.exact_declaration.length)===copy.exact_declaration);
   check("copy_exact_current:"+copy.name,source.slice(copy.current_start_utf16,copy.current_start_utf16+copy.exact_declaration.length)===copy.exact_declaration);
   check("copy_hash:"+copy.name,H.fingerprint(copy.exact_declaration).sha256===copy.sha256);
 }
 const decls=parse("DECLARATION_BINDINGS.json").declarations;
 check("28_declarations",decls.length===28);
 for(const d of decls){check("declaration_header:"+d.name,source.slice(d.start_utf16,d.start_utf16+d.header.length)===d.header);check("declaration_header_hash:"+d.name,H.fingerprint(d.header).sha256===d.header_sha256);check("declaration_utf8:"+d.name,H.utf8(source.slice(0,d.start_utf16)).length===d.start_utf8);}
 const ap=parse("API_BINDINGS.json");
 for(const a of ap.apis){
   const body=f[a.provider_source.file]||input.api_provider_bodies[a.provider_source.file],h=a.header||a.exact_definition;
   check("api_provider:"+a.called_as,typeof body==="string");
   if(typeof body==="string"){check("api_provider_identity:"+a.called_as,H.fingerprint(body).sha256===a.provider_source.sha256);check("api_exact_header:"+a.called_as,body.slice(a.start_utf16,a.start_utf16+h.length)===h);check("api_offset:"+a.called_as,H.utf8(body.slice(0,a.start_utf16)).length===a.start_utf8);}
 }
 check("future_scalar_literal_Q_equation",source.includes("have hB13eq : FutureB U L 13 = Q U L 13 % 10 + 7 + carry (Q U L) (L - 13)"));
 check("all_three_reflected_quotients",source.includes("hUHigh hTHigh hRHigh hTe hRe hQe hQ13cases"));
 check("two_correlated_cases",source.includes("(u = 17 ∧ t = 15 ∧ r = 11 ∧ q = 2 ∧ a = 1 ∧ b = 1 ∧ c = 0)")&&source.includes("(u = 18 ∧ t = 17 ∧ r = 15 ∧ q = 11 ∧ a = 1 ∧ b = 1 ∧ c = 1)"));
 check("closed_substitution_precedes_decide",source.includes("subst t r q")&&source.includes("all_goals revert hu ht hr hCases\n  all_goals decide"));
 check("no_model_evaluation",comp.no_model_evaluation===true&&comp.closed_leaf_construction.model_execution===0);
 check("no_original_tuple_exclusion",parse("NOVELTY_AND_SCOPE.json").no_original_tuple_exclusion===true);
 check("current_admission_unchanged",f["authority/QFIVESIX_ROOT_ACCEPTANCE.json"]===input.qfive_acceptance);
 for(const row of input.whole_body_rows){const body=f[row.path];check("whole_body:"+row.path,typeof body==="string");if(typeof body==="string"){const fp=H.fingerprint(body);check("whole_identity:"+row.path,fp.sha256===row.sha256&&fp.bytes===row.bytes&&fp.git_blob_sha1===row.git_blob_sha1);}}
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_DATA_ONLY":"FAILED_DATA_ONLY",check_count:checks.length,checks,qualification:"Author source-string, hash, JSON and graph checks only. No mathematical model, Lean proof, helper, controller, original provider or ref was executed. Ordinary decide leaves are source text only."};
}
