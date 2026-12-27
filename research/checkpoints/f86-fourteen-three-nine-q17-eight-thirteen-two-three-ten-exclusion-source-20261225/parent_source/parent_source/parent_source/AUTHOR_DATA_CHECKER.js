function verifyQ17ThirteenSeventeenPacket(files,H) {
  const checks=[];
  const check=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
  const read=p=>{if(typeof files[p]!=="string")throw Error("Missing whole text: "+p);return files[p];};
  const json=p=>JSON.parse(read(p));
  const same=(a,b)=>H.canon(a)===H.canon(b);
  const pin=(name,text,row)=>{
    const p=H.fingerprint(text);
    for(const k of ["bytes","sha256","git_blob_sha1","mode"])check(name+"."+k,p[k]===row[k]);
  };
  const recipe=json("AUTHOR_DATA_INPUT_RECIPE.json");
  check("recipe.unique_paths",new Set(recipe.rows.map(x=>x.path)).size===recipe.rows.length);
  for(const r of recipe.rows)pin("whole_input."+r.path,read(r.path),r);
  const c=json("EXACT_ENDPOINT_CONTRACT.json"),ret=json("TYPE_RETENTION.json");
  const source=read(c.source.file),audit=read(c.audit.file);
  pin("target.source",source,c.source);pin("target.audit",audit,c.audit);
  const short=c.endpoint.split(".").at(-1),mark="theorem "+short;
  const start=source.indexOf(mark)+mark.length,end=source.indexOf(" := by",start);
  const astart=audit.indexOf("\nexample")+"\nexample".length,aend=audit.indexOf(" := by",astart);
  check("type.source_exact",source.slice(start,end)===c.complete_source_type);
  check("type.literal_exact",audit.slice(astart,aend)===c.complete_literal_audit_type);
  check("type.original_counts",c.original_binders===17&&c.original_premises===14&&c.original_conclusion_implications===5);
  check("type.no_new_premises",Array.isArray(c.additional_public_premises)&&c.additional_public_premises.length===0);
  const prior=json("parent_source/EXACT_ENDPOINT_CONTRACT.json");
  check("type.telescope_identical",c.public_telescope===prior.public_telescope);
  check("type.prior_source_retained",c.retained_prior_source_type===prior.complete_source_type);
  check("type.prior_literal_retained",c.retained_prior_literal_audit_type===prior.complete_literal_audit_type);
  const binders=[...c.public_telescope.matchAll(/\(([A-Za-z0-9_]+) :/g)].map(x=>x[1]);
  check("type.actual_binder_names",same(binders,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  check("type.delimiter_qualification",c.public_telescope_includes_trailing_colon_newline===true&&c.public_telescope.endsWith(" :\n"));
  check("type.five_arrows",(ret.five_implication_prefix.match(/→/g)||[]).length===5);
  check("type.retained_source_inverse",prior.complete_source_type===ret.unchanged_telescope+ret.five_implication_prefix+ret.prior_source_conclusion);
  check("type.retained_literal_inverse",prior.complete_literal_audit_type===ret.unchanged_telescope+ret.five_implication_prefix+ret.prior_literal_conclusion);
  check("type.current_source_reconstruction",c.complete_source_type===ret.unchanged_telescope+ret.five_implication_prefix+ret.wrap_prefix+ret.prior_source_conclusion+ret.wrap_suffix+ret.new_conclusion);
  check("type.current_literal_reconstruction",c.complete_literal_audit_type===ret.unchanged_telescope+ret.five_implication_prefix+ret.wrap_prefix+ret.prior_literal_conclusion+ret.wrap_suffix+ret.new_conclusion);
  check("type.retention_metadata",ret.full_source_reconstructed===true&&ret.full_literal_reconstructed===true&&ret.no_assumption_added===true);
  check("source.single_import",same([...source.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]),[prior.module]));
  check("source.namespace",source.includes("namespace "+c.module)&&source.endsWith("end "+c.module+"\n"));
  check("source.no_new_axiom_or_hole",!/^\s*(?:axiom|unsafe)\b/m.test(source)&&!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\bby_contra\b)/.test(source));
  check("source.output_qualified",!/(?<![.A-Za-z0-9_])output\s*\(/.test(source));
  check("source.warning_policy",!source.includes("linter.unusedVariables false"));
  check("source.local_axiom_command_in_current_namespace",source.includes("#print axioms "+short+"\n")&&source.includes("namespace "+c.module));
  check("audit.import",audit.startsWith("import "+c.module+"\n"));
  check("audit.direct_full_call",audit.includes("exact "+c.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  check("audit.no_reintro",!audit.includes("intro t ht"));
  check("audit.full_axiom_command",audit.includes("#print axioms "+c.endpoint));
  const copies=json("EXACT_PRIVATE_COPIES.json");
  check("copies.thirty_eight",copies.count===38&&copies.rows.length===38);
  for(const r of copies.rows){
    const body=read(r.copy_file),provider=read(r.provider_file);
    pin("copy."+r.name,body,r);
    pin("copy.provider_identity."+r.name,provider,r.provider_identity);
    check("copy.target."+r.name,source.slice(r.target_char_start,r.target_char_start+body.length)===body);
    check("copy.provider."+r.name,provider.slice(r.provider_char_start,r.provider_char_start+body.length)===body);
    check("copy.target_byte_offset."+r.name,H.utf8(source.slice(0,r.target_char_start)).length===r.target_byte_start);
    check("copy.provider_byte_offset."+r.name,H.utf8(provider.slice(0,r.provider_char_start)).length===r.provider_byte_start);
    check("copy.private_header."+r.name,body.startsWith("private theorem "+r.name+" ")||body.startsWith("private theorem "+r.name+"\n"));
  }
  const hd=json("DECLARATION_HEADERS.json"),actual=[...source.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)];
  check("headers.count",actual.length===46&&hd.count===46&&hd.private_theorems===45&&hd.public_theorems===1&&hd.definitions===0);
  for(const r of hd.headers){
    const i=source.indexOf(":=",r.char_start),header=source.slice(r.char_start,i);
    check("header.exact."+r.name,header===r.header);
    pin("header.pin."+r.name,header,r.header_identity);
    check("header.byte_offset."+r.name,H.utf8(source.slice(0,r.char_start)).length===r.byte_start);
  }
  const nm=json("NEW_LEMMA_BINDINGS.json");check("new_helpers.seven",nm.count===7&&nm.rows.length===7);
  for(const r of nm.rows){
    const body=read(r.copy_file);
    pin("new_helper."+r.name,body,r);
    check("new_helper.source_span."+r.name,source.slice(r.char_start,r.char_start+body.length)===body);
    check("new_helper.author_only."+r.name,r.compiled===false&&r.source_author==="/root/uniform_gluing");
  }
  const api=json("CURRENT_API_BINDINGS.json");check("api.count",api.count===18&&api.headers.length===18);
  for(const r of api.headers){
    const provider=read(r.provider_file);
    pin("api.provider."+r.name,provider,r.provider_identity);
    check("api.header."+r.name,provider.slice(r.provider_char_start,r.provider_char_start+r.header.length)===r.header);
    pin("api.header_pin."+r.name,r.header,r.header_identity);
    check("api.byte_offset."+r.name,H.utf8(provider.slice(0,r.provider_char_start)).length===r.provider_byte_start);
    if(r.complete_definition!==undefined){
      check("api.definition."+r.name,provider.slice(r.provider_char_start,r.provider_char_start+r.complete_definition.length)===r.complete_definition);
      pin("api.definition_pin."+r.name,r.complete_definition,r.definition_identity);
    }
  }
  check("api.classifier_not_reproved",api.accepted_classifier_reproved===false);
  const ap=json("ACCEPTED_PROFILE_API.json"),manifest=json(ap.accepted_manifest);
  check("accepted.manifest_59",manifest.imports.length===59);
  check("accepted.api_records_two",ap.accepted_records.length===2);
  for(const r of ap.accepted_records){
    check("accepted.record_exact."+r.module,same(r,manifest.imports.find(x=>x.module===r.module)));
    const b=ap.whole_sources.find(x=>x.module===r.module);
    pin("accepted.api_source."+r.module,read(b.file),b);
    check("accepted.original_source."+r.module,b.bytes===r.source.bytes&&b.sha256===r.source.sha256);
    check("accepted.original_object_retained."+r.module,r.object.bytes>0&&typeof r.object.sha256==="string"&&r.object.sha256.length===64);
    check("accepted.no_new_ledger."+r.module,r.original_acceptance.new_ledger_membership===false);
  }
  check("accepted.api_is_existing",ap.used_profile==="two_nongrowth_profile_adjacent"&&ap.classification_reproved===false&&ap.accepted_proofs_reexecuted===false);
  const closure=json("EXACT_SOURCE_CLOSURE.json"),oldClosure=json("parent_source/EXACT_SOURCE_CLOSURE.json");
  pin("closure.accepted_manifest",read(closure.accepted_manifest.file),closure.accepted_manifest);
  check("closure.counts",closure.accepted_inputs===59&&closure.pending_dependencies===5&&closure.new_modules===1&&closure.endpoints===1);
  check("closure.65_nodes",Object.keys(closure.graph).length===65&&closure.total_nodes===65);
  check("closure.project_edges",Object.values(closure.graph).flat().filter(x=>Object.hasOwn(closure.graph,x)).length===102&&closure.project_edges===102);
  check("closure.standard_edges",Object.values(closure.graph).flat().filter(x=>x==="Std"||x.startsWith("Std.")).length===5&&closure.standard_edges===5);
  for(const r of manifest.imports)check("closure.accepted_imports."+r.module,same(closure.accepted_graph[r.module],r.imports));
  for(const [name,imports] of Object.entries(oldClosure.graph))check("closure.prior_node_unchanged."+name,same(closure.graph[name],imports));
  for(const r of closure.pending_sources){
    const body=read(r.file);pin("closure.pending."+r.module,body,r);
    const imports=[...body.matchAll(/^import ([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
    check("closure.pending_actual_imports."+r.module,same(imports,closure.graph[r.module]));
  }
  check("closure.target_import",same(closure.graph[c.module],[prior.module]));
  const seen=new Set(),active=new Set();let cycle=false,unknown=false;
  function visit(name){if(active.has(name)){cycle=true;return;}if(seen.has(name))return;seen.add(name);active.add(name);for(const dep of closure.graph[name]||[]){if(Object.hasOwn(closure.graph,dep))visit(dep);else if(!(dep==="Std"||dep.startsWith("Std.")))unknown=true;}active.delete(name);}
  visit(c.module);check("closure.reachable_65",seen.size===65);check("closure.acyclic",!cycle);check("closure.no_unknown_import",!unknown);
  check("closure.no_admission_inferred",closure.native_admission_inferred===false&&closure.no_accepted_proof_reexecution===true);
  const graft=json("INPUT_GRAFTS.json"),gb=json("GRAFT_BODY_BINDINGS.json"),ge=json("GRAFT_ACTUAL_EVIDENCE.json");
  check("grafts.count",graft.grafts.length===2&&gb.count===579&&gb.rows.length===579);
  for(const g of graft.grafts){
    const evidence={raw_commit:ge[g.prefix+"_raw_commit"]},actual=ge[g.prefix+"_packet"],rows=gb.rows.filter(x=>x.path.startsWith(g.prefix+"/")),leaves=actual.tree.filter(x=>x.type==="blob");
    check("graft.packet."+g.prefix,actual.sha===g.packet&&!actual.truncated);
    check("graft.count."+g.prefix,rows.length===g.leaves&&leaves.length===g.leaves);
    check("graft.commit."+g.prefix,evidence.raw_commit.sha===g.commit);
    for(const r of rows){
      const rel=r.path.slice(g.prefix.length+1),a=leaves.find(x=>x.path===rel);
      check("graft.identity."+r.path,!!a&&a.sha===r.git_blob_sha1&&a.mode===r.mode&&a.size===r.bytes);
      check("graft.coverage."+r.path,r.coverage==="EXACT_AUTHENTICATED_PARENT_GIT_IDENTITY_REUSE"||r.coverage==="CURRENT_RECOVERED_COMPLETE_WHOLE_TEXT");
    }
    check("graft.tree_hash."+g.prefix,H.buildGitTree(rows.map(x=>({...x,path:x.path.slice(g.prefix.length+1)})),H).sha===g.packet);
  }
  const pending=json("PENDING_DEPENDENCIES.json");check("pending.five",pending.dependencies.length===5);
  for(const r of pending.dependencies){
    check("pending.no_object."+r.module,r.native_acceptance===null&&r.new_object===null);
    if(r.review_file)check("pending.review_locator."+r.module,(Object.hasOwn(files,r.review_file)||gb.rows.some(x=>x.path===r.review_file)));
    if(r.independent_review?.report_file)check("pending.nested_review_locator."+r.module,(Object.hasOwn(files,r.independent_review.report_file)||gb.rows.some(x=>x.path===r.independent_review.report_file)));
  }
  check("pending.current_target",pending.target_native_acceptance===null&&pending.target_new_object===null);
  const adm=json("NATIVE_ADMISSION_RESOLUTION.json");
  pin("accepted.latest_admission",read(adm.latest_admission.file),adm.latest_admission);
  check("accepted.same59_boundary",adm.accepted_count===59&&adm.pending_modules===5&&adm.target_native_acceptance===null);
  check("accepted.no_reexecution",adm.accepted_replays===0&&adm.accepted_source_recompilations===0&&adm.original_endpoint_requests===0);
  const incoming=json("INCOMING_PRIVATE_DEPENDENCY_CLOSURE.json"),exposure=json("INCOMING_FRAME_EXPOSURE.json");
  const oldIncoming=read(incoming.source_file),decls=[...oldIncoming.matchAll(/^(private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)],priv=new Map();
  for(let i=0;i<decls.length;i++){const d=decls[i];if(d[1])priv.set(d[2],oldIncoming.slice(d.index,i+1<decls.length?decls[i+1].index:oldIncoming.length).trimEnd());}
  const reached=new Set();
  function walk(name){if(reached.has(name))return;reached.add(name);const body=priv.get(name);if(typeof body!=="string")throw Error("Private supplier "+name);for(const word of body.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[])if(priv.has(word)&&word!==name)walk(word);}
  incoming.seeds.forEach(walk);
  check("incoming.six_seeds",incoming.seeds.length===6);
  check("incoming.thirty_four",incoming.private_count===34&&reached.size===34);
  check("incoming.exact_textual_closure",same([...reached].sort(),incoming.private_names.slice().sort()));
  for(const name of incoming.private_names)check("incoming.copy."+name,copies.rows.some(r=>r.name===name&&r.provider_file===incoming.source_file));
  const oldType=json(exposure.provider_contract_file).complete_source_type;
  pin("incoming.public_type",oldType,exposure.public_type_identity);
  check("incoming.no_public_P_A",!oldType.includes("columnSum p W")&&!oldType.includes("columnSum a V"));
  check("incoming.same_witness_no_added_premise",exposure.same_witness===true&&exposure.new_existential_or_carry_premise===false&&incoming.public_fact_not_assumed===true);
  const pb=json("CURRENT_PROFILE_REVIEW_BINDING.json"),pr=json(pb.review.report_file),rb=json(pb.review.readback_file);
  pin("profile.genuine_main",read(pb.review.report_file),pb.review);
  const raw=json(pb.raw_commit_file),tree=json(pb.actual_tree_file),listing=json(pb.readback_listing_file),pc=json("parent_source/parent_source/EXACT_ENDPOINT_CONTRACT.json");
  check("profile.raw_parent",raw.sha===pb.review.commit&&raw.parents.length===1&&raw.parents[0].sha===pb.source_candidate);
  check("profile.candidate",pr.candidate.commit===pb.source_candidate&&pr.candidate_commit===pb.source_candidate);
  check("profile.source_only",pr.schema===1&&pr.status==="PASS_UNCOMPILED"&&pr.compiled===false&&pr.native_acceptance===null&&pr.new_object===null);
  pin("profile.source",read("parent_source/parent_source/"+pb.source.file),pb.source);
  pin("profile.audit",read("parent_source/parent_source/"+pb.audit.file),pb.audit);
  check("profile.complete_types",pr.complete_source_type===pc.complete_source_type&&pr.complete_literal_audit_type===pc.complete_literal_audit_type);
  check("profile.boundary",pr.original_binders===17&&pr.original_premises===14&&pr.original_conclusion_implications===5&&same(pr.additional_public_premises,[]));
  check("profile.reported_counts",pr.static_verification.check_count===824&&pr.static_verification.current_author_checks===1868&&pr.static_verification.review_schema_checks===22&&pr.static_verification.failed===0);
  const leaves=tree.tree.filter(x=>x.type==="blob"),rrows=rb.actual_current_review_rows;
  check("profile.ninety_actual_rows",leaves.length===90&&rrows.length===90&&tree.sha===rb.review.packet&&!tree.truncated);
  for(const r of rrows){const a=leaves.find(x=>x.path===r.path);check("profile.git."+r.path,!!a&&a.sha===r.git_blob_sha1&&a.mode===r.mode&&a.size===r.bytes);}
  check("profile.tree_hash",H.buildGitTree(rrows,H).sha===tree.sha&&raw.tree.sha===rb.review.tree);
  pin("profile.readback_main",read(pb.review.report_file),rb.review.main);
  const rpin=H.fingerprint(read(pb.review.readback_file)),rl=listing.find(x=>x.name==="SOURCE_READBACK.json");
  check("profile.readback_actual_pin",!!rl&&rl.sha===rpin.git_blob_sha1&&rl.size===rpin.bytes&&rpin.sha256==="d8676bc24756e4c8a9269b63ad1e3f8c79dc9c0c910d2b31c90149de9f853019");
  check("profile.coverage_qualified",pb.current_author_whole_main_and_readback===true&&pb.current_author_reviewer_suite_reexecuted===false&&pb.current_author_fresh_whole_review_auxiliary_claim===false&&pb.original_pending_labels_preserved===true);
  const recovery=json("RECOVERY_EARLY_BODY_PINS.json"),interruption=json("RECOVERY_INTERRUPTION.json");
  check("early.exact_identity",recovery.raw_commit.sha==="c1efd52ef8e17ab5cedcd84a6a9fd3dbfd886b6a"&&recovery.raw_commit.parents.length===1&&recovery.raw_commit.parents[0].sha==="8997c68691ae9e1e25d7697a02f2263c7e771137");
  check("early.seven_whole",recovery.rows.length===7&&recovery.whole_read_count===7&&recovery.all_exact===true);
  for(const r of recovery.rows)pin("early.unchanged."+r.path,read(r.path),r);
  check("recovery.no_prior_unknown_credit",interruption.status==="RECOVERED_EXACT_EARLY_SOURCE_NO_COMPLETED_CURRENT_DATA_REPORT"&&interruption.following_data_call.includes("Outcome UNKNOWN"));
  check("recovery.no_source_edit",interruption.source_changes===0&&interruption.audit_changes===0);
  const claim=json("CURRENT_CLAIM_SNAPSHOT.json"),own=json("CURRENT_OWNERSHIP.json");
  check("authority.task",claim.taskId==="p196-r64-fourteen-three-nine-q17-eight-twentieth-continuation-source"&&same(own.snapshot,claim));
  check("authority.issuance",claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===2&&claim.updatedAt===1798363871274&&claim.expiresAt===1798364771274&&claim.status==="active"&&claim.resultEventId===null);
  check("authority.no_live_or_native_claim",own.native_or_ref_authority_delegated===false&&own.qualification.includes("no native or current live lease is asserted"));
  const comp=json("SOURCE_COMPOSITION.json");
  check("composition.counts",comp.copied_private_count===38&&comp.new_private_helpers.length===7&&comp.public_proof_omega_calls===0);
  check("composition.existing_classifier",comp.accepted_classifier_reproved===false&&comp.accepted_profile_api==="two_nongrowth_profile_adjacent");
  check("composition.author_role",comp.source_author==="/root/uniform_gluing"&&comp.complete_incoming_exclusion_author==="/root/uniform_gluing"&&comp.Root_proposed_future_support===true&&comp.source_only===true&&same(comp.new_public_assumptions,[]));
  for(const r of comp.new_private_helpers)pin("composition.helper."+r.name,read(r.file),r);
  const future=read("new_helpers/future_thirteen_seventeen_next.lean.txt");
  check("future.no_extra_q18",future.includes("(h19 : q 19 = 13) (h20 : q 20 = 17)")&&!future.includes("q 18"));
  check("future.explicit_aliases",future.includes("change Admissible (L + 1) B at hB")&&future.includes("change carry B (L + 1) = 0 at hB0"));
  check("future.same_accepted_profile",future.includes("two_nongrowth_profile_adjacent B (L + 1) hB.2.2.1 hB.2.2.2.1")&&future.includes("hB0 hC0 hsmall 20"));
  check("future.correlation",future.includes("have b20 : B 20 = 12")&&future.includes("have b21lower : 7 ≤ B 21")&&future.includes("have b21 : B 21 = 9")&&future.includes("have q21cases : q 21 = 1 ∨ q 21 = 10"));
  const scalar=read("new_helpers/three_high_one_zero_zero_not_nine.lean.txt");
  check("scalar.wrap_separated",scalar.includes("by_cases hx9 : x = 9")&&scalar.includes("have hv0 : v = 0")&&scalar.includes("by_cases hvNine : v = 9"));
  check("scalar.available_cases_and_false_elimination",scalar.includes("by_cases h17 : 17 ≤ x")&&scalar.includes("exact False.elim (hNotNine hq9)")&&!scalar.includes("by_contra"));
  const a20=read("new_helpers/actual_thirteen_seventeen_twenty.lean.txt"),a21=read("new_helpers/actual_three_high_twenty_first_lower.lean.txt"),upper=read("new_helpers/incoming_fourteen_eleven_upper.lean.txt");
  check("actual20.same_three_rows",a20.includes("small_twenty_seventeen (U 20) (T U L 20) (R U L 20)")&&a20.includes("hU20 ub tb rb te re qe"));
  check("actual20.low_cuts",a20.includes("row_low U 20, hu, hUl20")&&a20.includes("row_low (T U L) 20, ht, hTl20")&&a20.includes("row_low (R U L) 20, hr, hRl20"));
  check("actual21.exact_high_indices",a21.includes("row_high U L 21 hU")&&a21.includes("row_high (T U L) L 21 hT")&&a21.includes("row_high (R U L) L 21 hR"));
  check("actual21.same_scalar_joins",a21.includes("ub tb rb uh th rh te re qe hNotNine"));
  check("incoming.exact_data",upper.includes("(hP19 : P 19 = 14) (hPl20 : carry P 20 = 1)")&&upper.includes("(hU20 : U 20 = 11) : U 21 ≤ 16"));
  check("incoming.p20_cases",upper.includes("P 20 = 5 ∨ P 20 = 6 ∨ P 20 = 15 ∨ P 20 = 16"));
  check("incoming.same_emissions",upper.includes("row_grow P W 19 hP")&&upper.includes("row_grow P W 20 hP")&&upper.includes("rw [hPU 21 (by omega)] at h"));
  const pub=source.slice(end+" := by".length,source.indexOf("\n#print axioms",end));
  check("public.prior_conclusion_retained",pub.includes(prior.module.split(".").at(-1)+"."+prior.endpoint.split(".").at(-1))&&pub.includes("refine ⟨hPrevious, ?_⟩"));
  check("public.no_omega",!/\bomega\b/.test(pub));
  check("public.one_incoming_witness",pub.split("actual_grand_three_frame t ht d L").length===2&&pub.includes("obtain ⟨a, p, V, W, ha, hp"));
  check("public.original_future",pub.includes("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
  check("public.width_derived",pub.includes("have hW22 : 22 ≤ W")&&pub.includes("have hV21 : 21 ≤ V")&&pub.includes("Nat.le_of_succ_le_succ h"));
  check("public.same_P19_join",pub.includes("have h := (hJoinThree hU18three).2")&&pub.includes("rw [hU19] at h")&&pub.includes("hPad hW22 hGrowP hPU hP19 hPl20 hu20"));
  check("public.same_U21_contradiction",pub.includes("have hLower : 17 ≤ columnSum d L 21")&&pub.includes("have hUpper : columnSum d L 21 ≤ 16")&&pub.includes("Nat.le_trans hLower hUpper")&&pub.includes("exact (by decide : ¬ ((17 : Nat) ≤ 16)) hbad"));
  const role=json("ROLE_AND_EXECUTION_BOUNDARY.json"),status=json("FINAL_STATUS.json"),novel=json("NOVELTY_AND_SCOPE_CHECK.json");
  for(const k of ["Lean_executions","models_executed","controller_executions","project_helper_executions","original_endpoint_requests","ref_updates","accepted_proof_replays"])check("execution.zero."+k,role[k]===0);
  check("execution.author_only",role.source_author==="/root/uniform_gluing"&&role.independent_approval===null&&role.portable_wrapper_executed===false);
  check("status.uncompiled",status.status==="COMPLETE_UNCOMPILED_SOURCE_READY_FOR_INDEPENDENT_REVIEW"&&status.current_source_independent_review===null&&status.current_native_acceptance===null&&status.current_object===null);
  check("status.full_original_boundary",status.original_binders===17&&status.original_premises===14&&status.original_conclusion_implications===5&&same(status.additional_public_premises,[]));
  check("status.scope",status.accepted_inputs===59&&status.pending_dependencies===5&&status.new_modules===1&&status.endpoints===1&&status.nodes===65&&status.project_edges===102&&status.standard_edges===5);
  check("status.supersession",status.supersedes_only_early_metadata_pending_note===true);
  check("novelty.qualified",novel.global_repository_absence_claim===false&&novel.realizability_assertion===false&&novel.new_facts.length===5);
  check("checks.unique_names",new Set(checks.map(x=>x.name)).size===checks.length);
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL_AUTHOR_STRUCTURAL_DATA":"PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED",scope:"Exact text/type/copy/API/closure and source-only boundary DATA. No Lean, model, native or project code execution.",check_count:checks.length,checks,failed};
}
