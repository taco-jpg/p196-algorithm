function verifyQ17ThirteenNinePacket(files,H) {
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
  check("copies.nine",copies.count===9&&copies.rows.length===9);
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
  check("headers.count",actual.length===15&&hd.count===15&&hd.private_theorems===14&&hd.public_theorems===1&&hd.definitions===0);
  for(const r of hd.headers){
    const i=source.indexOf(":=",r.char_start),header=source.slice(r.char_start,i);
    check("header.exact."+r.name,header===r.header);
    pin("header.pin."+r.name,header,r.header_identity);
    check("header.byte_offset."+r.name,H.utf8(source.slice(0,r.char_start)).length===r.byte_start);
  }
  const nm=json("NEW_LEMMA_BINDINGS.json");check("new_helpers.five",nm.count===5&&nm.rows.length===5);
  for(const r of nm.rows){
    const body=read(r.copy_file);
    pin("new_helper."+r.name,body,r);
    check("new_helper.source_span."+r.name,source.slice(r.char_start,r.char_start+body.length)===body);
    check("new_helper.author_only."+r.name,r.compiled===false&&r.source_author==="/root/uniform_gluing");
  }
  const api=json("CURRENT_API_BINDINGS.json");check("api.count",api.count===15&&api.headers.length===15);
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
  check("closure.counts",closure.accepted_inputs===59&&closure.pending_dependencies===7&&closure.new_modules===1&&closure.endpoints===1);
  check("closure.67_nodes",Object.keys(closure.graph).length===67&&closure.total_nodes===67);
  check("closure.project_edges",Object.values(closure.graph).flat().filter(x=>Object.hasOwn(closure.graph,x)).length===104&&closure.project_edges===104);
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
  visit(c.module);check("closure.reachable_67",seen.size===67);check("closure.acyclic",!cycle);check("closure.no_unknown_import",!unknown);
  check("closure.no_admission_inferred",closure.native_admission_inferred===false&&closure.no_accepted_proof_reexecution===true);
  const graft=json("INPUT_GRAFTS.json"),gb=json("GRAFT_BODY_BINDINGS.json"),ge=json("GRAFT_ACTUAL_EVIDENCE.json");
  check("grafts.count",graft.grafts.length===2&&gb.count===730&&gb.rows.length===730);
  for(const g of graft.grafts){
    const evidence={raw_commit:ge[g.prefix+"_raw_commit"]},actual=ge[g.prefix+"_packet"],rows=gb.rows.filter(x=>x.path.startsWith(g.prefix+"/")),leaves=actual.tree.filter(x=>x.type==="blob");
    check("graft.packet."+g.prefix,actual.sha===g.packet&&!actual.truncated);
    check("graft.count."+g.prefix,rows.length===g.leaves&&leaves.length===g.leaves);
    check("graft.commit."+g.prefix,evidence.raw_commit.sha===g.commit);
    for(const r of rows){
      const rel=r.path.slice(g.prefix.length+1),a=leaves.find(x=>x.path===rel);
      check("graft.identity."+r.path,!!a&&a.sha===r.git_blob_sha1&&a.mode===r.mode&&a.size===r.bytes);
      check("graft.coverage."+r.path,r.coverage==="EXACT_AUTHENTICATED_PARENT_GIT_IDENTITY_REUSE"||r.coverage==="EXACT_PARENT_WHOLE_READBACK_BODY_REUSE");
    }
    check("graft.tree_hash."+g.prefix,H.buildGitTree(rows.map(x=>({...x,path:x.path.slice(g.prefix.length+1)})),H).sha===g.packet);
  }
  const pending=json("PENDING_DEPENDENCIES.json");check("pending.seven",pending.dependencies.length===7);
  for(const r of pending.dependencies){
    check("pending.no_object."+r.module,r.native_acceptance===null&&r.new_object===null);
    if(r.review_file)check("pending.review_locator."+r.module,(Object.hasOwn(files,r.review_file)||gb.rows.some(x=>x.path===r.review_file)));
    if(r.independent_review?.report_file)check("pending.nested_review_locator."+r.module,(Object.hasOwn(files,r.independent_review.report_file)||gb.rows.some(x=>x.path===r.independent_review.report_file)));
  }
  check("pending.current_target",pending.target_native_acceptance===null&&pending.target_new_object===null);
  const adm=json("NATIVE_ADMISSION_RESOLUTION.json");
  pin("accepted.latest_admission",read(adm.latest_admission.file),adm.latest_admission);
  check("accepted.same59_boundary",adm.accepted_count===59&&adm.pending_modules===7&&adm.target_native_acceptance===null);
  check("accepted.no_reexecution",adm.accepted_replays===0&&adm.accepted_source_recompilations===0&&adm.original_endpoint_requests===0);
  const ps=json("PARENT_SOURCE_STATUS.json"),parentReport=json(ps.parent_report.file),parentPub=json(ps.parent_publication_report.file);
  check("parent.exact_candidate",ps.parent_candidate==="0820a6fbce9f3c34ac51af6cfe98476846c153ab"&&ps.parent_packet==="709313dc7bb7b943ac8045534affce8683240053");
  pin("parent.report_whole",read(ps.parent_report.file),ps.parent_report);
  pin("parent.publication_whole",read(ps.parent_publication_report.file),ps.parent_publication_report);
  check("parent.author_report_bound_only",parentReport.check_count===2245&&parentReport.failed.length===0&&parentReport.checks.length===2245&&ps.parent_report.author_only===true&&ps.parent_suites_reexecuted===false);
  check("parent.publication_report_bound",parentPub.check_count===3038&&parentPub.failed.length===0);
  check("parent.no_invented_approval",ps.parent_independent_review===null&&ps.parent_native_acceptance===null);
  const early=json("EARLY_PUBLICATION.json");
  check("early.raw_identity",early.raw_commit.sha===early.commit&&early.raw_commit.tree.sha===early.tree);
  check("early.sole_prior_readback_parent",early.raw_commit.parents.length===1&&early.raw_commit.parents[0].sha==="01d0fde4070da4a6060a9b5c6fa6f3385c16f299");
  check("early.packet",early.actual_packet.sha===early.packet&&!early.actual_packet.truncated);
  check("early.exact_seven_additions",early.actual_delta.files.length===7&&early.actual_delta.files.every(x=>x.status==="added"&&x.filename.startsWith(early.root+"/")));
  check("early.saved_checks",early.structural_checks.check_count===52&&early.structural_checks.failed.length===0&&early.publication_checks.check_count===21&&early.publication_checks.failed.length===0);
  check("early.whole_seven",early.whole_reads.length===7);
  for(const r of early.whole_reads)pin("early.unchanged."+r.path,read(r.path),r);
  const claim=json("CURRENT_CLAIM_SNAPSHOT.json"),own=json("CURRENT_OWNERSHIP.json");
  check("authority.same_task",claim.taskId==="p196-r64-q17-eight-thirteen-nine-exclusion-source"&&same(own.snapshot,claim));
  check("authority.frozen_f1",claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&claim.updatedAt===1798372021968&&claim.expiresAt===1798372921968&&claim.status==="active"&&claim.resultEventId===null);
  check("authority.no_current_live_inference",own.native_or_ref_authority_delegated===false&&own.qualification.includes("current live status is not inferred"));

  const comp=json("SOURCE_COMPOSITION.json"),future=read("new_helpers/future_ten_thirteen_nine_next.lean.txt");
  const small=read("new_helpers/small_twenty_nine.lean.txt"),upper=read("new_helpers/three_high_one_zero_zero_not_eighteen.lean.txt");
  const actual20=read("new_helpers/actual_thirteen_nine_twenty.lean.txt"),actual21=read("new_helpers/actual_three_high_twenty_first_not_eighteen.lean.txt");
  check("composition.nine_copies_five_new",comp.copied_private_count===9&&comp.copied_private_rows.length===9&&comp.new_private_helpers.length===5&&comp.incoming_private_frame_copies===0);
  check("composition.existing_profile",comp.accepted_profile_api==="two_nongrowth_profile_adjacent"&&comp.accepted_classifier_reproved===false);
  check("composition.author_source_only",comp.source_author==="/root/uniform_gluing"&&comp.source_only===true&&same(comp.new_public_assumptions,[]));
  check("composition.no_public_omega",comp.public_proof_omega_calls===0);
  for(const r of comp.copied_private_rows)pin("composition.original_fragment."+r.name,read(r.provider),r);
  for(const r of comp.new_private_helpers)pin("composition.new_helper."+r.name,read("new_helpers/"+r.name+".lean.txt"),r);
  check("adaptations.two_actual_wrappers",comp.qualified_adaptations.length===2);
  for(const a of comp.qualified_adaptations){
    check("adaptation.original_whole."+a.name,read(a.provider)===a.before);
    let forward=a.before,reverse=a.after;
    for(const [i,op] of a.operations.entries()){check("adaptation.unique_forward."+a.name+"."+i,forward.split(op.before).length===2);forward=forward.replace(op.before,op.after);}
    for(const [i,op] of [...a.operations].reverse().entries()){check("adaptation.unique_inverse."+a.name+"."+i,reverse.split(op.after).length===2);reverse=reverse.replace(op.after,op.before);}
    check("adaptation.exact_forward."+a.name,forward===a.after);
    check("adaptation.exact_inverse."+a.name,reverse===a.before);
    check("adaptation.current_body."+a.name,read("new_helpers/"+a.name+".lean.txt")===a.after);
    check("adaptation.unique_source."+a.name,source.split(a.after).length===2);
  }
  check("future.exact_three_columns",future.includes("(h18 : q 18 = 10) (h19 : q 19 = 13) (h20 : q 20 = 9) : q 21 = 18"));
  check("future.no_q17_premise",!future.includes("q 17")&&!future.includes("h17"));
  check("future.exact_B_C_aliases",future.includes("let B := nextColumns q L")&&future.includes("let C := nextColumns B (L + 1)")&&future.includes("change carry C (L + 1) = 0 at hC0"));
  check("future.C_admissibility_same_B",future.includes("NormalizationBridge.admissible_next B (L + 1) hB"));
  check("future.same_profile",future.includes("two_nongrowth_profile_adjacent B (L + 1) hB.2.2.1 hB.2.2.2.1")&&future.includes("hB0 hC0 hsmall 20"));
  check("future.modulus_restriction",future.includes("have hnot : B 20 % 5 ≠ 3 := hCompat.2.2.1"));
  check("future.Q_high20_one",future.includes("have qh20 : carry q (L - 20) = 1"));
  check("future.Q_high21_one",future.includes("have qh21 : carry q (L - 21) = 1"));
  check("future.B19_B20",future.includes("have b19 : B 19 = 5")&&future.includes("have b20 : B 20 = 4"));
  check("future.B21_actual_emission",future.includes("have b21eq : B 21 = (q 21 + 1) % 10")&&future.includes("row_grow q L 20 hq"));
  check("future.B21_bound",future.includes("have b21upper : B 21 ≤ 9"));
  check("future.C19_correct_reflection",future.includes("have c19 : C 19 = 10 + carry B 19")&&future.includes("(B 19 + carry B ((L + 1) - 20)) % 10"));
  check("future.lowC20_actual",future.includes("have cl20 : carry C 20 = 1")&&future.includes("row_low C 19"));
  check("future.C20_actual",future.includes("have c20 : C 20 = 8 + carry B ((L + 1) - 21)"));
  check("future.D20_forces_B_cut",future.includes("have bh21 : carry B ((L + 1) - 21) = 1")&&future.includes("rw [de20, c20, cl20] at d20"));
  check("future.B21_forced_nine",future.includes("have b21 : B 21 = 9")&&future.includes("row_high B (L + 1) 21 hB"));
  check("future.actual_Q21_upper",future.includes("have q21upper : q 21 ≤ 18 := hq.2.2.1 21"));
  check("future.actual_Q21_lower",future.includes("have q21lower : 9 ≤ q 21")&&future.includes("row_high q L 21 hq"));
  check("future.excludes_eight_explicitly",future.includes("rw [qh21] at h")&&future.includes("rw [b21] at b21eq"));
  check("scalar.original_U20_cases",small.includes("(hx : x = 10 ∨ x = 11)")&&small.includes("rcases hx with h10 | h11"));
  check("scalar.exact_10_1_4",small.includes("x = 10 ∧ v = 1 ∧ w = 4 ∧ a = 1 ∧ b = 1 ∧ c = 1"));
  check("scalar.exact_Q20_nine",small.includes("(hq : 9 = w % 10 + (w + c) % 10)"));
  check("scalar.false_elimination",small.includes("exact False.elim hbad"));
  check("upper.reuses_exact_three_high",upper.includes("three_high_one_zero_zero_not_nine x v w q a b c"));
  check("upper.same_x_bound",upper.includes("(hx : x ≤ 18)")&&upper.includes("have hx17 : 17 ≤ x"));
  check("upper.explicit_ranges",upper.includes("have hv15 : 15 ≤ v")&&upper.includes("have hv18 : v ≤ 18")&&upper.includes("have hw10 : 10 ≤ w")&&upper.includes("have hw17 : w ≤ 17"));
  check("upper.explicit_Q21_contradiction",upper.includes("have hq15 : q ≤ 15")&&upper.includes("have hbad : (18 : Nat) ≤ 15")&&upper.includes("¬ ((18 : Nat) ≤ 15)"));
  check("actual20.same_rows",actual20.includes("row_ng U L 20 hU")&&actual20.includes("row_ng (T U L) L 20 hT")&&actual20.includes("row_ng (R U L) L 20 hR"));
  check("actual20.low_carries_derived",actual20.includes("row_low U 20")&&actual20.includes("row_low (T U L) 20")&&actual20.includes("row_low (R U L) 20"));
  check("actual21.same_upper",actual21.includes("have hUpper : U 21 ≤ 18 := hU.2.2.1 21"));
  check("actual21.actual_high_recurrences",actual21.includes("row_high U L 21 hU")&&actual21.includes("row_high (T U L) L 21 hT")&&actual21.includes("row_high (R U L) L 21 hR"));
  check("actual21.actual_emissions",actual21.includes("row_ng U L 21 hU")&&actual21.includes("row_ng (T U L) L 21 hT")&&actual21.includes("row_ng (R U L) L 21 hR"));
  const pub=source.slice(end+" := by".length,source.indexOf("\n#print axioms",end));
  check("public.full_parent_return",pub.includes("refine ⟨hPrevious, ?_⟩"));
  check("public.current_parent",pub.includes("OuterElevenTenEightSeventeenFourteenThreeNineQ17EightThirteenEightExclusionSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_q17_eight_thirteen_eight_exclusion_support"));
  check("public.inherited_width",pub.includes("obtain ⟨hL23, _hRowsTwo, hRowsThree⟩ := hBase.2 hUten hU14 hU15 hQ17eight"));
  check("public.inherited_U20_cases",pub.includes("(hProfile.2 hUten hU14 hU15 hQ17eight).2.2 hU18three hQ19"));
  check("public.original_Q18_alternative",pub.includes("(hBase.1.1.2 hUten hU14 hU15).2 hQ17eight")&&pub.includes("exact hThree.2.2.2"));
  check("public.row_selection",pub.includes("thirteen_row_selection")&&pub.includes("(hRowsThree hU18three) hQ19"));
  check("public.same_original_future",pub.includes("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
  check("public.same_Q21",pub.includes("have hQ21 : Q (columnSum d L) L 21 = 18")&&pub.includes("hQad hBad hL23 hg h0 h1 hSmall hQ18 hQ19 hQ20"));
  check("public.same_actual_contradiction",pub.includes("exact actual_three_high_twenty_first_not_eighteen (columnSum d L) L")&&pub.includes("hUh21 hTh21 hRh21 hQ21"));
  check("public.no_omega_or_incoming_copy",!/\bomega\b/.test(pub)&&!source.includes("private theorem actual_grand_three_frame"));
  const history=json("author_history/PREPARATION_HISTORY.json");
  check("history.DATA_only_observations",history.records.length===3&&history.records.every(x=>x.source_or_audit_changed===false)&&history.current_source_and_audit_unchanged===true);
  check("history.failed_header_selector_preserved",json("author_history/EARLY_HEADER_SELECTOR_FAILED.json").failed.length===6);
  check("history.failed_tree_selector_preserved",json("author_history/EARLY_RECURSIVE_SELECTOR_FAILED.json").failed.length===1);

  const role=json("ROLE_AND_EXECUTION_BOUNDARY.json"),status=json("FINAL_STATUS.json"),novel=json("NOVELTY_AND_SCOPE_CHECK.json");
  for(const k of ["Lean_executions","models_executed","controller_executions","project_helper_executions","accepted_proof_replays","original_endpoint_requests","ref_updates"])check("execution.zero."+k,role[k]===0);
  check("execution.author_only",role.source_author==="/root/uniform_gluing"&&role.current_independent_review===null&&role.native_acceptance===null&&role.portable_wrapper_executed===false);
  check("status.uncompiled",status.status==="COMPLETE_UNCOMPILED_SOURCE_READY_FOR_INDEPENDENT_REVIEW"&&status.current_source_independent_review===null&&status.current_native_acceptance===null&&status.current_object===null);
  check("status.scope",status.accepted_inputs===59&&status.pending_dependencies===7&&status.new_modules===1&&status.endpoints===1&&status.nodes===67&&status.project_edges===104&&status.standard_edges===5);
  check("status.original_boundary",status.original_binders===17&&status.original_premises===14&&status.original_conclusion_implications===5&&same(status.additional_public_premises,[]));
  check("novelty.qualified",novel.global_repository_absence_claim===false&&novel.no_realizability_assertion===true&&novel.computational_screening_performed===false&&novel.no_incoming_private_frame_copy===true);
  check("checks.unique_names",new Set(checks.map(x=>x.name)).size===checks.length);
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL_AUTHOR_STRUCTURAL_DATA":"PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED",scope:"Current exact source/type/copy/API/graph/authority DATA only; no Lean, model, native or project execution.",check_count:checks.length,checks,failed};
}
