function verifyQ20SeventeenIndependent(input,H) {
  const {files,rows,raw_commit,raw_tree}=input;
  const checks=[], pending=[];
  const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const same=(a,b)=>H.canon(a)===H.canon(b);
  const read=p=>{if(typeof files[p]!=="string"){if(!pending.includes(p))pending.push(p);return null;}return files[p];};
  const json=p=>{const s=read(p);return s===null?null:JSON.parse(s);};
  const pin=(name,s,r)=>{if(s===null)return;const a=H.fingerprint(s);check(name,["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===r[k]));};
  const manifest=json("SOURCE_MANIFEST.json"), recipe=json("AUTHOR_DATA_INPUT_RECIPE.json");
  const actual=new Map(raw_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  const rowMap=new Map(rows.map(x=>[x.path,x]));
  check("candidate.raw_commit",raw_commit.sha==="a902d3efcb919a4bfbf7346b7934964d24e34bd0");
  check("candidate.whole_tree",raw_commit.tree.sha==="c3e241a36153a0383ccf08a7f9096fffb7d4197e");
  check("candidate.sole_parent",same(raw_commit.parents.map(x=>x.sha),["b3bbb68929bdd8f5e11a0f08602b6774af5ecd7c"]));
  check("candidate.packet_tree",raw_tree.sha==="f6c67fb431e5444c72909f6c8ba62a15f20cf9b0"&&raw_tree.truncated===false);
  check("candidate.leaf_count",actual.size===668&&rows.length===668&&rowMap.size===668);
  check("candidate.tree_count",raw_tree.tree.filter(x=>x.type==="tree").length+1===102);
  for(const r of rows){const a=actual.get(r.path);check("actual_git."+r.path,!!a&&a.mode===r.mode&&a.size===r.bytes&&a.sha===r.git_blob_sha1);}
  check("candidate.reconstructed_packet",H.buildGitTree(rows,H).sha===raw_tree.sha);
  check("manifest.count",manifest.total_files===668&&manifest.rows.length===667&&manifest.self_excluded===true);
  for(const r of manifest.rows)check("manifest_row."+r.path,["path","bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===rowMap.get(r.path)?.[k]));
  pin("manifest.complete_body",read("SOURCE_MANIFEST.json"),rowMap.get("SOURCE_MANIFEST.json"));
  check("recipe.ordered_unique_108",recipe.rows.length===108&&new Set(recipe.rows.map(x=>x.path)).size===108);
  for(const r of recipe.rows){check("recipe.actual_binding."+r.path,same(r,rowMap.get(r.path)));pin("whole_recipe."+r.path,read(r.path),r);}
  pin("recipe.complete_body",read("AUTHOR_DATA_INPUT_RECIPE.json"),rowMap.get("AUTHOR_DATA_INPUT_RECIPE.json"));
  const c=json("EXACT_ENDPOINT_CONTRACT.json"), prior=json("parent_source/EXACT_ENDPOINT_CONTRACT.json"), retention=json("TYPE_RETENTION.json");
  const source=read(c.source.file),audit=read(c.audit.file),short=c.endpoint.split(".").at(-1);
  pin("source.complete",source,c.source);pin("audit.complete",audit,c.audit);
  check("source.fixed_identity",c.source.bytes===86395&&c.source.sha256==="666ce7c03319e7c9940d90b942e86f98fa810a57db05dcbbd439e46213daa159");
  check("audit.fixed_identity",c.audit.bytes===19504&&c.audit.sha256==="1a5957ad86328b653d3143736214b5f8535cdcc217ba0a07d87fb8a06e7f61ce");
  const mark="theorem "+short,ss=source.indexOf(mark)+mark.length,se=source.indexOf(" := by",ss);
  const as=audit.indexOf("\nexample")+"\nexample".length,ae=audit.indexOf(" := by",as);
  check("type.one_public_endpoint",source.split(mark).length===2&&ss>=mark.length&&se>ss);
  check("type.full_source_extraction",source.slice(ss,se)===c.complete_source_type&&c.complete_source_type.startsWith("\n"));
  check("type.full_literal_extraction",audit.slice(as,ae)===c.complete_literal_audit_type&&c.complete_literal_audit_type.startsWith("\n"));
  const names=[...c.public_telescope.matchAll(/\(([A-Za-z0-9_]+) :/g)].map(x=>x[1]);
  check("type.seventeen_original_binders",same(names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  check("type.fourteen_original_premises",same(names.filter(x=>!["t","d","L"].includes(x)),["ht","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  check("type.count_fields",c.original_binders===17&&c.original_premises===14&&c.original_conclusion_implications===5);
  check("type.exact_original_telescope",c.public_telescope===prior.public_telescope&&retention.unchanged_telescope===c.public_telescope);
  check("type.telescope_delimiter_qualified",c.public_telescope_includes_trailing_colon_newline===true&&c.public_telescope.endsWith(" :\n"));
  check("type.five_original_implications",(retention.five_implication_prefix.match(/→/g)||[]).length===5);
  check("type.parent_source_whole",prior.complete_source_type===retention.unchanged_telescope+retention.five_implication_prefix+retention.prior_source_conclusion&&c.retained_prior_source_type===prior.complete_source_type);
  check("type.parent_literal_whole",prior.complete_literal_audit_type===retention.unchanged_telescope+retention.five_implication_prefix+retention.prior_literal_conclusion&&c.retained_prior_literal_audit_type===prior.complete_literal_audit_type);
  check("type.current_source_whole",c.complete_source_type===retention.unchanged_telescope+retention.five_implication_prefix+retention.wrap_prefix+retention.prior_source_conclusion+retention.wrap_suffix+retention.new_conclusion);
  check("type.current_literal_whole",c.complete_literal_audit_type===retention.unchanged_telescope+retention.five_implication_prefix+retention.wrap_prefix+retention.prior_literal_conclusion+retention.wrap_suffix+retention.new_conclusion);
  check("type.no_public_premise_added",same(c.additional_public_premises,[])&&retention.no_assumption_added===true);
  check("type.new_exact_conditional",c.new_conclusion===retention.new_conclusion&&c.new_conclusion.includes("columnSum d L 10 = 14")&&c.new_conclusion.includes("columnSum d L 14 = 3")&&c.new_conclusion.includes("columnSum d L 15 = 9")&&c.new_conclusion.includes("Q (columnSum d L) L 17 = 8")&&c.new_conclusion.includes("columnSum d L 18 = 3")&&c.new_conclusion.includes("Q (columnSum d L) L 19 = 13")&&c.new_conclusion.endsWith("Q (columnSum d L) L 20 ≠ 17)"));
  check("source.exact_import",same([...source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),[prior.module]));
  check("source.exact_namespace",source.includes("namespace "+c.module+"\n")&&source.endsWith("end "+c.module+"\n"));
  check("source.no_hole_or_new_axiom",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(source)&&!/^\s*(?:axiom|unsafe)\b/m.test(source));
  check("source.output_names_qualified",!/(?<![.A-Za-z0-9_])output\s*\(/.test(source));
  check("source.no_warning_suppression",!source.includes("linter.unusedVariables false"));
  check("source.axiom_command",source.includes("#print axioms "+short+"\n"));
  check("audit.exact_import",audit.startsWith("import "+c.module+"\n"));
  check("audit.full_direct_application",audit.includes("exact "+c.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  check("audit.axiom_command",audit.includes("#print axioms "+c.endpoint));
  const copyMap=json("EXACT_PRIVATE_COPIES.json"),newMap=json("NEW_LEMMA_BINDINGS.json"),headers=json("DECLARATION_HEADERS.json"),api=json("CURRENT_API_BINDINGS.json");
  check("declarations.partition",copyMap.rows.length===38&&newMap.rows.length===7&&headers.headers.length===46&&headers.private_theorems===45&&headers.public_theorems===1&&headers.definitions===0);
  const actualDeclarations=[...source.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)];
  check("declarations.actual_count",actualDeclarations.length===46&&actualDeclarations.filter(x=>x[1]).length===45);
  check("declarations.unique_names",new Set(actualDeclarations.map(x=>x[2])).size===46);
  for(const h of headers.headers){
    const a=actualDeclarations.find(x=>x[2]===h.name);
    check("header.position."+h.name,!!a&&a.index===h.char_start&&H.utf8(source.slice(0,a.index)).length===h.byte_start);
    check("header.visibility."+h.name,!!a&&!!a[1]===h.private);
    check("header.exact."+h.name,source.slice(h.char_start,h.char_start+h.header.length)===h.header&&source.slice(h.char_start+h.header.length,h.char_start+h.header.length+2)===":=");
    pin("header.identity."+h.name,h.header,h.header_identity);
  }
  for(const r of copyMap.rows){
    const b=read(r.copy_file),provider=read(r.provider_file);
    pin("copy.whole."+r.name,b,r);
    if(b!==null){check("copy.current_span."+r.name,source.slice(r.target_char_start,r.target_char_start+b.length)===b);check("copy.current_utf8_offset."+r.name,H.utf8(source.slice(0,r.target_char_start)).length===r.target_byte_start);check("copy.private."+r.name,b.startsWith("private theorem "+r.name+" ")||b.startsWith("private theorem "+r.name+"\n"));}
    if(b!==null&&provider!==null){pin("copy.provider_whole."+r.name,provider,r.provider_identity);check("copy.provider_span."+r.name,provider.slice(r.provider_char_start,r.provider_char_start+b.length)===b);check("copy.provider_utf8_offset."+r.name,H.utf8(provider.slice(0,r.provider_char_start)).length===r.provider_byte_start);}
  }
  const helperNames=["compatible_twelve_next_large","small_twenty_seventeen","future_thirteen_seventeen_next","three_high_one_zero_zero_not_nine","actual_thirteen_seventeen_twenty","actual_three_high_twenty_first_lower","incoming_fourteen_eleven_upper"];
  check("new_helpers.exact_names",same(newMap.rows.map(x=>x.name),helperNames));
  const helper={};
  for(const r of newMap.rows){const b=read(r.copy_file);helper[r.name]=b;pin("new_helper.whole."+r.name,b,r);if(b!==null){check("new_helper.source_span."+r.name,source.slice(r.char_start,r.char_start+b.length)===b);check("new_helper.offset."+r.name,H.utf8(source.slice(0,r.char_start)).length===r.byte_start);check("new_helper.private_and_uncompiled."+r.name,b.startsWith("private theorem "+r.name)&&r.compiled===false);const e=b.indexOf(":=");pin("new_helper.header."+r.name,b.slice(0,e),r.header_identity);}}
  check("api.eighteen_primary_headers",api.count===18&&api.headers.length===18);
  for(const a of api.headers){pin("api.header."+a.name,a.header,a.header_identity);const p=read(a.provider_file);if(p!==null){pin("api.provider."+a.name,p,a.provider_identity);check("api.exact_span."+a.name,p.slice(a.provider_char_start,a.provider_char_start+a.header.length)===a.header);check("api.offset."+a.name,H.utf8(p.slice(0,a.provider_char_start)).length===a.provider_byte_start);}}
  check("api.accepted_classifier_reused",api.accepted_classifier_reproved===false);
  const composition=json("SOURCE_COMPOSITION.json"),frame=json("INCOMING_FRAME_EXPOSURE.json");
  check("composition.author_disclosure",composition.source_author==="/root/uniform_gluing"&&composition.complete_incoming_exclusion_author==="/root/uniform_gluing"&&composition.Root_proposed_future_support===true);
  check("composition.no_new_assumptions",same(composition.new_public_assumptions,[])&&composition.source_only===true&&frame.new_existential_or_carry_premise===false);
  check("composition.private_frame_exposure",frame.same_witness===true&&frame.public_type_exposes_predecessor===false&&composition.incoming_private_closure.private_count===34);
  const proof=source.slice(se+" := by".length,source.indexOf("\n#print axioms",se));
  check("composition.retained_parent_first",proof.includes("refine ⟨hPrevious, ?_⟩")&&proof.includes("have hProfile := hPrevious.1"));
  check("composition.zero_public_omega",!/\bomega\b/.test(proof)&&composition.public_proof_omega_calls===0);
  check("composition.one_actual_incoming_witness",(proof.match(/actual_grand_three_frame t ht d L/g)||[]).length===1);
  check("composition.same_future_data",proof.includes("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
  check("composition.future_arguments",proof.includes("hQad hBad hL23 hg h0 h1 hSmall hQ19 hQ20"));
  check("composition.same_P_upper",proof.includes("hPad hW22 hGrowP hPU hP19 hPl20 hu20"));
  check("composition.same_P19_join",proof.includes("have h := (hJoinThree hU18three).2")&&proof.includes("rw [hU19] at h"));
  check("composition.width_L_to_W",proof.includes("have h : 23 ≤ W + 1 := by simpa only [hLW] using hL23")&&proof.includes("exact Nat.le_of_succ_le_succ h"));
  check("composition.width_W_to_V",proof.includes("have h : 22 ≤ V + 1 := by simpa only [hWV] using hW22"));
  check("composition.contradiction_same_U21",proof.includes("have hLower : 17 ≤ columnSum d L 21")&&proof.includes("have hUpper : columnSum d L 21 ≤ 16")&&proof.includes("Nat.le_trans hLower hUpper")&&proof.includes("¬ ((17 : Nat) ≤ 16)"));
  check("composition.no_case_witness_substitution",!proof.includes("Classical.choice")&&!proof.includes("sorry"));
  const requiredTokens={
    compatible_twelve_next_large:["Compatible 12 x","7 ≤ x","x = 9","labelClass"],
    small_twenty_seventeen:["u = 10 ∨ u = 11","u = 11","v = 3","w = 8"],
    future_thirteen_seventeen_next:["23 ≤ L","q 19 = 13","q 20 = 17","q 21 = 1 ∨ q 21 = 10","two_nongrowth_profile_adjacent","change carry B (L + 1) = 0 at hB0"],
    three_high_one_zero_zero_not_nine:["q ≠ 9","17 ≤ x","x = 9","v = 9"],
    actual_thirteen_seventeen_twenty:["U 20 = 10 ∨ U 20 = 11","small_twenty_seventeen","row_ng","row_bit"],
    actual_three_high_twenty_first_lower:["Q U L 21 ≠ 9","17 ≤ U 21","row_high U L 21","three_high_one_zero_zero_not_nine"],
    incoming_fourteen_eleven_upper:["22 ≤ W","P 19 = 14","carry P 20 = 1","U 20 = 11","U 21 ≤ 16","row_grow P W 19","row_grow P W 20"]
  };
  for(const [name,tokens]of Object.entries(requiredTokens))for(let i=0;i<tokens.length;i++)check("proof_join."+name+"."+i,helper[name]!==null&&helper[name].includes(tokens[i]),tokens[i]);
  const closure=json("EXACT_SOURCE_CLOSURE.json"),pendingDoc=json("PENDING_DEPENDENCIES.json"),resolution=json("NATIVE_ADMISSION_RESOLUTION.json");
  const accepted=json(closure.accepted_manifest.file),graph=closure.graph;
  pin("accepted.manifest_whole",read(closure.accepted_manifest.file),closure.accepted_manifest);
  check("accepted.original_count59",accepted.imports.length===59&&new Set(accepted.imports.map(x=>x.module)).size===59&&closure.accepted_inputs===59);
  check("accepted.no_proof_reexecution",resolution.accepted_replays===0&&resolution.accepted_source_recompilations===0&&closure.no_accepted_proof_reexecution===true);
  for(const r of accepted.imports)check("accepted.source_graph."+r.module,same(graph[r.module],r.imports));
  check("closure.counts",Object.keys(graph).length===65&&closure.total_nodes===65&&closure.pending_dependencies===5&&closure.new_modules===1&&closure.endpoints===1);
  check("closure.project_edges",Object.values(graph).flat().filter(x=>Object.hasOwn(graph,x)).length===102&&closure.project_edges===102);
  check("closure.standard_edges",Object.values(graph).flat().filter(x=>x==="Std"||x.startsWith("Std.")).length===5&&closure.standard_edges===5);
  const unknown=Object.values(graph).flat().filter(x=>!Object.hasOwn(graph,x)&&x!=="Std"&&!x.startsWith("Std."));
  check("closure.no_unknown_project_import",unknown.length===0);
  const reached=new Set(),active=new Set();let cycle=false;
  function visit(m){if(active.has(m)){cycle=true;return;}if(reached.has(m)||!Object.hasOwn(graph,m))return;active.add(m);for(const n of graph[m])visit(n);active.delete(m);reached.add(m);}
  visit(c.module);
  check("closure.reachable_exact65",reached.size===65&&[...reached].every(x=>Object.hasOwn(graph,x))&&!cycle);
  check("closure.target_import",same(graph[c.module],[prior.module])&&closure.target.module===c.module);
  for(const p of closure.pending_sources){const s=read(p.file);pin("pending_source.whole."+p.module,s,p);if(s!==null)check("pending_source.actual_imports."+p.module,same([...s.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),graph[p.module]));}
  check("pending.five_records",pendingDoc.dependencies.length===5&&pendingDoc.accepted_inputs===59);
  for(const p of pendingDoc.dependencies)check("pending.no_admission."+p.module,p.native_acceptance===null&&p.new_object===null);
  const residue=pendingDoc.dependencies.find(x=>x.source_commit==="ec8af6e33c4765f73a6039b1ce47ee4ba35984e4");
  check("pending.residue_review_not_fabricated",!!residue&&residue.independent_review===null&&residue.status==="UNCOMPILED_SOURCE_AWAITING_INDEPENDENT_REVIEW");
  check("pending.target_not_admitted",pendingDoc.target_native_acceptance===null&&pendingDoc.target_new_object===null&&resolution.target_native_acceptance===null&&closure.native_admission_inferred===false);
  const profileBinding=json("CURRENT_PROFILE_REVIEW_BINDING.json"),profile=json(profileBinding.review.report_file);
  pin("profile.genuine_report_whole",read(profileBinding.review.report_file),profileBinding.review);
  check("profile.exact_review_locator",profileBinding.review.commit==="0a3e1cf364443d20287de82e69fbec8475d3c1f5"&&profileBinding.review.sha256==="c76219f5bef7352d9bee0921725d0dd13387876df6ad8145b5e8f8a26ab6fd65");
  check("profile.actual_schema",profile.schema===1&&profile.status==="PASS_UNCOMPILED"&&profile.candidate.commit==="7e34a365d96038bbf8cc1e872f0b019872a005cb");
  check("profile.no_native_inference",profile.compiled===false&&profile.native_acceptance===null&&profileBinding.current_author_reviewer_suite_reexecuted===false);
  check("profile.original_scope",profile.original_binders===17&&profile.original_premises===14&&profile.original_conclusion_implications===5&&profile.exact_source_scope.new_modules===1&&profile.exact_source_scope.endpoints===1);
  const profileContract=json("parent_source/parent_source/EXACT_ENDPOINT_CONTRACT.json");
  if(profileContract){check("profile.full_type_join",profile.complete_source_type===profileContract.complete_source_type&&profile.complete_literal_audit_type===profileContract.complete_literal_audit_type);check("profile.source_and_audit_join",same(profile.source,profileContract.source)&&same(profile.audit,profileContract.audit));}
  const admitted=read(resolution.latest_admission.file);pin("accepted.latest_admission",admitted,resolution.latest_admission);
  if(admitted!==null){const a=JSON.parse(admitted);check("accepted.latest_actual_status",a.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CARRY_MODULO_NATIVE_ORIGINAL");}
  const role=json("ROLE_AND_EXECUTION_BOUNDARY.json"),status=json("FINAL_STATUS.json"),recovery=json("RECOVERY_INTERRUPTION.json");
  check("role.actual_source_author",role.source_author==="/root/uniform_gluing");
  for(const k of ["Lean_executions","accepted_proof_replays","controller_executions","models_executed","original_endpoint_requests","project_helper_executions","ref_updates"])check("role.zero."+k,role[k]===0);
  check("role.no_self_approval",role.independent_approval===null&&role.portable_wrapper_executed===false);
  check("recovery.lost_run_not_credited",recovery.following_data_call.includes("UNKNOWN")&&recovery.status==="RECOVERED_EXACT_EARLY_SOURCE_NO_COMPLETED_CURRENT_DATA_REPORT");
  check("status.uncompiled",status.status==="COMPLETE_UNCOMPILED_SOURCE_READY_FOR_INDEPENDENT_REVIEW"&&status.current_source_independent_review===null&&status.current_native_acceptance===null&&status.current_object===null);
  check("status.full_scope",status.accepted_inputs===59&&status.pending_dependencies===5&&status.new_modules===1&&status.endpoints===1&&status.nodes===65&&status.project_edges===102&&status.standard_edges===5);
  const saved=read("AUTHOR_DATA_CHECKS.json");
  if(saved!==null&&typeof input.author_reproduced_text==="string"){
    pin("author.saved_whole",saved,rowMap.get("AUTHOR_DATA_CHECKS.json"));
    const report=JSON.parse(saved);
    check("author.current_3098",report.check_count===3098&&report.failed.length===0&&report.status==="PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED");
    check("author.current_report_byte_exact",saved===input.author_reproduced_text);
  }else if(!pending.includes("CURRENT_AUTHOR_REPRODUCTION"))pending.push("CURRENT_AUTHOR_REPRODUCTION");
  check("checks.unique",new Set(checks.map(x=>x.name)).size===checks.length);
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL_INDEPENDENT_DATA":pending.length?"PENDING_WHOLE_INPUTS":"PASS_INDEPENDENT_SOURCE_DATA_UNCOMPILED",candidate:"a902d3efcb919a4bfbf7346b7934964d24e34bd0",check_count:checks.length,failed,pending,checks,coverage:{whole_recipe_inputs:108,actual_git_leaves:668,private_copies:38,new_private_helpers:7,full_public_endpoint:1,original_binders:17,original_premises:14,original_conclusion_implications:5},Lean_executions:0,models_executed:0,controller_executions:0,native_executions:0,original_requests:0,historical_suites_rerun:0};
}
