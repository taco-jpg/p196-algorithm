function verifyQ17EightTwentiethPacket(files,H){
  const checks=[]; const ck=(name,pass)=>checks.push({name,pass:!!pass});
  const J=p=>JSON.parse(files[p]); const eq=(a,b)=>H.canon(a)===H.canon(b);
  const fp=(text,row)=>{const f=H.fingerprint(text);return f.bytes===row.bytes&&f.sha256===row.sha256&&f.git_blob_sha1===row.git_blob_sha1&&(row.mode===undefined||f.mode===row.mode);};
  const c=J("EXACT_ENDPOINT_CONTRACT.json"),ret=J("TYPE_RETENTION.json"),p=J(ret.prior_contract_file);
  const s=files[c.source.file],a=files[c.audit.file],old=files["parent_source/"+p.source.file];
  ck("source_exact_early_sha",H.fingerprint(s).sha256==="b7b8a61563a66bdc243424e855c1259628536461dcd83423b86fc75b28469f4d");
  ck("audit_exact_early_sha",H.fingerprint(a).sha256==="7f00d17d0625e4fc01c1bc3c57583d5cd5f68815f156991211b679022c755aeb");
  ck("source_contract_pin",fp(s,c.source));ck("audit_contract_pin",fp(a,c.audit));
  const short=c.endpoint.split(".").at(-1),start=s.indexOf("theorem "+short)+("theorem "+short).length;
  ck("full_source_type_extracted",s.slice(start,s.indexOf(" := by",start))===c.complete_source_type);
  const ae=a.indexOf("example\n")+"example".length;
  ck("full_literal_type_extracted",a.slice(ae,a.indexOf(" := by",ae))===c.complete_literal_audit_type);
  ck("telescope_exact_prior",c.public_telescope===p.public_telescope);
  ck("telescope_serialization_explicit",c.type_serialization.public_telescope_includes_trailing_colon_newline===true);
  ck("original_17_14_5",c.original_binders===17&&c.original_premises===14&&c.original_conclusion_implications===5);
  ck("no_added_public_premises",eq(c.additional_public_premises,[]));
  ck("five_arrows_retained",ret.five_implication_prefix.split("→").length===6);
  const prefix=ret.unchanged_telescope+ret.five_implication_prefix;
  ck("prior_source_reconstruct",prefix+ret.prior_source_conclusion===p.complete_source_type);
  ck("prior_literal_reconstruct",prefix+ret.prior_literal_conclusion===p.complete_literal_audit_type);
  ck("current_source_reconstruct",prefix+ret.wrap_prefix+ret.prior_source_conclusion+ret.wrap_suffix+ret.new_conclusion===c.complete_source_type);
  ck("current_literal_reconstruct",prefix+ret.wrap_prefix+ret.prior_literal_conclusion+ret.wrap_suffix+ret.new_conclusion===c.complete_literal_audit_type);
  ck("exact_retained_prior_types",c.retained_prior_source_type===p.complete_source_type&&c.retained_prior_literal_audit_type===p.complete_literal_audit_type);
  ck("literal_audit_direct_call",a.includes("exact "+c.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  ck("literal_audit_no_extra_intros",!a.includes("intro t ht"));
  ck("literal_audit_print_axioms",a.includes("#print axioms "+c.endpoint));
  ck("source_print_axioms",s.includes("#print axioms "+short));
  ck("single_actual_import",eq(s.split("\n").filter(x=>x.startsWith("import ")),["import "+p.module]));
  ck("no_custom_axioms_or_placeholder",!/\b(?:sorry|admit|axiom|by_contra)\b/.test(s));
  ck("no_warning_suppression",!s.includes("set_option linter"));
  ck("no_new_definitions",!/^def /m.test(s));
  const cp=J("EXACT_PRIVATE_COPIES.json");ck("seven_copy_bodies",cp.count===7&&cp.rows.length===7);
  for(const r of cp.rows){
    const b=files[r.copy_file],provider=files[r.provider_file];
    ck("copy_"+r.name+"_identity",fp(b,r));
    ck("copy_"+r.name+"_provider_span",provider.slice(r.provider_char_start,r.provider_char_start+b.length)===b);
    ck("copy_"+r.name+"_target_span",s.slice(r.target_char_start,r.target_char_start+b.length)===b);
    ck("copy_"+r.name+"_provider_byte_offset",H.utf8(provider.slice(0,r.provider_char_start)).length===r.provider_byte_start);
    ck("copy_"+r.name+"_target_byte_offset",H.utf8(s.slice(0,r.target_char_start)).length===r.target_byte_start);
    ck("copy_"+r.name+"_private_header",(b.startsWith("private theorem "+r.name+" ")||b.startsWith("private theorem "+r.name+"\n")));
  }
  const dh=J("DECLARATION_HEADERS.json");
  ck("headers_18_17_1",dh.count===18&&dh.private_theorems===17&&dh.public_theorems===1&&dh.definitions===0);
  ck("actual_header_count",(s.match(/^(?:private )?theorem /gm)||[]).length===18);
  for(const r of dh.headers){
    ck("header_"+r.name+"_exact",s.slice(r.char_start,r.char_start+r.header.length)===r.header);
    ck("header_"+r.name+"_identity",fp(r.header,r.header_identity));
    ck("header_"+r.name+"_byte_offset",H.utf8(s.slice(0,r.char_start)).length===r.byte_start);
  }
  const nh=J("NEW_LEMMA_BINDINGS.json");ck("ten_new_helpers",nh.count===10&&nh.rows.length===10);
  for(const r of nh.rows){
    ck("new_"+r.name+"_body_identity",fp(s.slice(r.char_start,r.char_start+r.complete_body_char_length),r));
    ck("new_"+r.name+"_uncompiled_author",r.source_author==="/root/uniform_gluing"&&r.compiled===false);
  }
  const ap=J("CURRENT_API_BINDINGS.json");ck("fifteen_exact_api_headers",ap.count===15&&ap.headers.length===15);
  for(const r of ap.headers){
    const body=files[r.provider_file];ck("api_"+r.name+"_provider_identity",fp(body,r.provider_identity));
    ck("api_"+r.name+"_header",body.slice(r.provider_char_start,r.provider_char_start+r.header.length)===r.header);
    ck("api_"+r.name+"_header_identity",fp(r.header,r.header_identity));
    ck("api_"+r.name+"_byte_offset",H.utf8(body.slice(0,r.provider_char_start)).length===r.provider_byte_start);
  }

  const helper=(name)=>{const r=nh.rows.find(x=>x.name===name);return s.slice(r.char_start,r.char_start+r.complete_body_char_length);};
  const digit=helper("strict_rise_reflected_digit_bound"),grow=helper("growing_strict_rise_next_le"),future=helper("future_twelve_zero_impossible");
  ck("digit_wrap_explicit",digit.includes("obtain ⟨hx9, hb1, hc0⟩ := hwrap\n    rw [hx9, hc0]"));
  ck("digit_same_low_recurrence",digit.includes("(hlow : b = (p + a) / 10)"));
  ck("digit_same_high_recurrence",digit.includes("(hhigh : h = (x + c) / 10)"));
  ck("digit_wrap_both_previous_cases",digit.includes("p = 9 ∨ 10 ≤ p")&&digit.includes("p % 10 ≤ (p + a) % 10"));
  ck("growing_no_extra_assumptions",grow.includes("(hi : i + 2 < W)")&&grow.includes("(hrise : U i < U (i + 1))"));
  ck("growing_same_provider",grow.includes("row_grow P W i hP")&&grow.includes("row_grow P W (i + 1) hP"));
  ck("growing_exact_next_bound",grow.includes("U (i + 2) ≤ U (i + 1) + 10"));
  ck("growing_exact_index_join",grow.includes("rw [hi2, hPU (i + 2) (by omega)] at h"));
  ck("growing_first_output_lower_bound",grow.includes("folded_emission_overflow P W i")&&grow.includes("(P i + carry P i) % 10 ≤ U i"));
  ck("future_only_Q19_Q20",future.includes("(h19 : q 19 = 12) (h20 : q 20 = 0) : False")&&!future.includes("q 18"));
  ck("future_B_C_aliases",future.includes("let B := nextColumns q L")&&future.includes("let C := nextColumns B (L + 1)"));
  ck("future_normalized_alias_guards",["change Admissible (L + 1) B at hB","change carry B (L + 1) = 0 at hB0","change carry C (L + 1) = 0 at hC0"].every(x=>future.includes(x)));
  ck("future_low_Q20_one",future.includes("have ql20 : carry q 20 = 1"));
  ck("future_high_Q20_zero",future.includes("have qh20 : carry q (L - 20) = 0"));
  ck("future_B20_three",future.includes("have b20 : B 20 = 3"));
  ck("future_four_actual_bits",["bl20","bb21","cl20","cb21"].every(x=>future.includes("have "+x+" := row_bit")));
  ck("future_C20_six_to_eight",future.includes("have c20lo : 6 ≤ C 20")&&future.includes("have c20hi : C 20 ≤ 8"));
  ck("future_four_remainder_reductions",(future.match(/Nat.mod_eq_of_lt/g)||[]).length===4);
  ck("future_same_D20_small",future.includes("have hd := hsmall 20 (by omega)"));
  ck("zero_low_scalar_all_high",helper("triple_high_zero_low_bound").includes("u = 9 ∧ v = 9 ∧ w = 9 ∧ q = 0"));
  ck("one_low_scalar_false",helper("triple_high_one_low_bound_false").includes("(hw : w = (v + 1) % 10 + (v + b) % 10) : False"));
  ck("two_row_literal_selection",helper("two_twelve_row_selection").includes("unfold EightTwoNineteenthRows at hs"));
  ck("three_row_literal_selection",helper("three_eight_row_selection").includes("unfold EightThreeNineteenthRows at hs"));
  const publicBody=s.slice(s.indexOf(" := by",start)+7,s.indexOf("\n#print axioms",start));
  ck("full_old_conjunct_retained",publicBody.includes("refine ⟨hOld, ?_⟩"));
  ck("single_actual_incoming_call",s.split("OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation").length===2);
  ck("same_actual_P_call",publicBody.includes("hPad h20W hGrowP hPU hRise"));
  ck("width_internal_exact_term",publicBody.includes("exact Nat.le_of_succ_le_succ h"));
  ck("large_old_context_cleared",publicBody.includes("clear hOld"));
  ck("no_old_grandparent_proof_copy",!s.includes("private theorem incoming_prefix")&&!s.includes("private theorem incoming_grandparent"));
  ck("two_future_public_join",publicBody.includes("hQad hBad hL23 hg h0 h1 hSmall hq19 hq20"));
  ck("three_incoming_public_join",publicBody.includes("hUpperJ hUl20 hTl20 hUh20 hTh20 hRh20"));
  ck("new_trigger_preserved",ret.new_conclusion.includes("columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →")&&ret.new_conclusion.includes("Q (columnSum d L) L 17 = 8 →"));
  ck("conditional_Q19_exclusions",ret.new_conclusion.includes("columnSum d L 18 = 2 → Q (columnSum d L) L 19 ≠ 12")&&ret.new_conclusion.includes("columnSum d L 18 = 3 → Q (columnSum d L) L 19 ≠ 8"));
  ck("exact_two_excluded_rows",eq(c.new_exclusions,[{U18:2,removed_tuple:[3,7,15,12,1,1,1],public_result:"Q19 != 12"},{U18:3,removed_tuple:[5,11,3,8,1,1,1],public_result:"Q19 != 8"}]));
  const graph=J("EXACT_SOURCE_CLOSURE.json"),pg=J("parent_source/EXACT_SOURCE_CLOSURE.json");
  ck("scope_59_2_1",graph.accepted_inputs===59&&graph.pending_dependencies===2&&graph.new_modules===1&&graph.endpoints===1);
  ck("graph_62_nodes",Object.keys(graph.graph).length===62&&graph.total_nodes===62);
  ck("graph_99_project",Object.values(graph.graph).flat().filter(x=>x.startsWith("P196.")).length===99&&graph.project_edges===99);
  ck("graph_5_standard",Object.values(graph.graph).flat().filter(x=>!x.startsWith("P196.")).length===5&&graph.standard_edges===5);
  ck("accepted_graph_exact",eq(graph.accepted_graph,pg.accepted_graph)&&Object.keys(graph.accepted_graph).length===59);
  ck("pending_graph_exact",eq(graph.pending_graph,{...pg.pending_graph,...pg.target_graph}));
  ck("target_single_prior_import",eq(graph.target_graph,{[c.module]:[p.module]}));
  ck("all_old_graph_edges_exact",Object.entries(pg.graph).every(([k,v])=>eq(graph.graph[k],v)));
  const seen=new Set(),walk=n=>{if(seen.has(n)||!graph.graph[n])return;seen.add(n);for(const m of graph.graph[n])walk(m);};walk(c.module);
  ck("entire_graph_reachable",seen.size===62);
  for(const [n,edges]of Object.entries(graph.graph))ck("closure_"+n,edges.every(x=>!x.startsWith("P196.")||graph.graph[x]!==undefined));
  ck("accepted_manifest_identity",fp(files[graph.accepted_manifest.file],graph.accepted_manifest));
  ck("accepted_manifest_unchanged",graph.accepted_manifest.sha256===pg.accepted_manifest.sha256);
  const pending=J("PENDING_DEPENDENCIES.json");ck("both_dependencies_pending",pending.dependencies.length===2&&pending.dependencies.every(x=>x.native_acceptance===null&&x.new_object===null));
  ck("target_native_pending",pending.target_native_acceptance===null&&pending.target_new_object===null);

  const pr=J("parent_review/INDEPENDENT_SOURCE_REVIEW.json"),rb=J("CURRENT_PARENT_REVIEW_BINDING.json");
  ck("genuine_parent_candidate",pr.candidate==="a66738c25b2d3d10824b0867a2bdba6f0846bcda");
  ck("genuine_parent_status_preserved",pr.status==="PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED"&&rb.source_status===pr.status);
  ck("genuine_parent_uncompiled",pr.compiled===false&&pr.native_acceptance===null);
  ck("genuine_parent_695_recorded",pr.review.independent_checks===695&&rb.independent_checks===695);
  ck("genuine_parent_source_exact",fp(old,pr.source)&&fp(files["parent_source/"+p.audit.file],pr.audit));
  ck("genuine_parent_report_identity",H.fingerprint(files[rb.local_file]).sha256===rb.authority.sha256);
  const pa=J("PARENT_REVIEW_ACTUAL_GIT.json");
  ck("genuine_parent_actual_commit",pa.raw_commit.sha===rb.authority.commit&&pa.raw_commit.tree.sha===rb.authority.tree);
  ck("genuine_parent_actual_two_parents",eq(pa.raw_commit.parents.map(x=>x.sha),rb.actual_raw_parents)&&rb.actual_raw_parents.length===2);
  ck("genuine_parent_actual_packet",pa.recursive_packet.sha===rb.authority.packet&&!pa.recursive_packet.truncated);
  const g=J("INPUT_GRAFTS.json"),gb=J("GRAFT_BODY_BINDINGS.json"),ge=J("GRAFT_ACTUAL_EVIDENCE.json");
  ck("three_grafts",g.grafts.length===3);ck("330_graft_leaves",gb.count===330&&gb.rows.length===330);
  const byPath=new Map(gb.rows.map(x=>[x.path,x]));ck("unique_graft_paths",byPath.size===330);
  for(const x of g.grafts){
    const rows=gb.rows.filter(y=>y.path.startsWith(x.prefix+"/")).map(y=>({...y,path:y.path.slice(x.prefix.length+1)}));
    const tr=H.buildGitTree(rows,H);ck("graft_"+x.prefix+"_tree",tr.sha===x.packet);ck("graft_"+x.prefix+"_count",rows.length===x.leaves);
  }
  const rawSources={parent_source:ge.parent_source.recursive_packet,parent_readback:ge.parent_readback.recursive_packet};
  for(const row of gb.rows){
    const prefix=row.path.split("/")[0],rel=row.path.slice(prefix.length+1);
    const raw=prefix==="parent_review"?pa.recursive_packet:rawSources[prefix];
    const actual=raw.tree.find(x=>x.path===rel);
    ck("graft_"+row.path+"_blob",!!actual&&actual.type==="blob"&&actual.sha===row.git_blob_sha1);
    ck("graft_"+row.path+"_size_mode",!!actual&&actual.size===row.bytes&&actual.mode===row.mode);
    ck("graft_"+row.path+"_origin",row.origin_path.endsWith("/"+rel)&&row.origin_commit===g.grafts.find(x=>x.prefix===prefix).commit);
  }
  const sourceAliases=pa.recursive_packet.tree.filter(x=>x.type==="blob"&&x.path.startsWith("source/"));
  ck("parent_review_134_input_aliases",sourceAliases.length===134);
  for(const row of sourceAliases){
    const target=byPath.get("parent_source/"+row.path.slice(7));
    ck("review_input_alias_"+row.path,!!target&&target.git_blob_sha1===row.sha&&target.bytes===row.size&&target.mode===row.mode);
  }
  const claim=J("CURRENT_CLAIM_SNAPSHOT.json"),initial=J("CLAIM_SNAPSHOT.json"),own=J("CURRENT_OWNERSHIP.json");
  ck("same_owned_task",claim.taskId===initial.taskId&&claim.taskId==="p196-r64-fourteen-three-nine-q17-eight-twentieth-continuation-source");
  ck("historical_fence1",initial.fence===1&&initial.updatedAt===1798362866059);
  ck("current_recovered_fence2",claim.fence===2&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.updatedAt===1798363871274&&claim.expiresAt===1798364771274);
  ck("frozen_not_live_assertion",own.not_a_live_lease_assertion===true&&claim.status==="active"&&claim.resultEventId===null);
  const early=J("EARLY_PUBLICATION.json");
  ck("early_commit_exact",early.commit==="9142cbc1cc545f8ea457770f85813f5730b7c794");
  ck("early_exact_seven_additions",early.exact_additions.length===7&&early.exact_additions.every(x=>x.status==="added"));
  for(const row of early.complete_reads)ck("early_unchanged_"+row.file,fp(files[row.file],row));
  const fin=J("FINAL_STATUS.json"),role=J("ROLE_AND_EXECUTION_BOUNDARY.json"),nov=J("NOVELTY_AND_SCOPE_CHECK.json");
  ck("complete_source_only_status",fin.status==="SOURCE_ONLY_UNCOMPILED_COMPLETE_PACKET"&&fin.metadata_pending===false&&fin.compiled===false&&fin.native_acceptance===null);
  ck("no_self_independent_approval",fin.current_independent_source_review===null&&role.author_checks_are_not_independent_approval===true);
  ck("no_added_assumptions_final",eq(fin.additional_public_premises,[])&&fin.full_prior_conclusion_retained===true);
  ck("no_native_model_or_original",["Lean","model","native","controller","project_helpers","original_endpoints","refs","main"].every(k=>role.executed[k]===false));
  ck("no_repeated_generic_induction",nov.generic_tail_reproofs===0&&nov.screening_or_model_runs===0);
  ck("necessary_not_realizable",nov.no_realizability_claim===true&&c.no_realizability_assertion===true);
  ck("four_eight_survivors",nov.necessary_survivors.U18_two===4&&nov.necessary_survivors.U18_three===8);
  const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");
  ck("input_paths_unique",new Set(recipe.rows.map(x=>x.path)).size===recipe.rows.length);
  for(const row of recipe.rows)ck("complete_input_"+row.path,typeof files[row.path]==="string"&&fp(files[row.path],row));
  return {schema:1,status:checks.every(x=>x.pass)?"PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED":"FAIL",check_count:checks.length,checks,failed:checks.filter(x=>!x.pass),execution:{kind:"CLOUD_JAVASCRIPT_PURE_TEXT_DATA",Lean:false,model:false,native:false,original_endpoints:false,old_author_suites:false}};
}
