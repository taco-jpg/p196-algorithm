function verifyQ17EightTwentiethProfilePacket(files,H) {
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
  check("copies.seven",copies.count===7&&copies.rows.length===7);
  for(const r of copies.rows){
    const body=read(r.copy_file),provider=read(r.provider_file);
    pin("copy."+r.name,body,r);
    check("copy.target."+r.name,source.slice(r.target_char_start,r.target_char_start+body.length)===body);
    check("copy.provider."+r.name,provider.slice(r.provider_char_start,r.provider_char_start+body.length)===body);
    check("copy.target_byte_offset."+r.name,H.utf8(source.slice(0,r.target_char_start)).length===r.target_byte_start);
    check("copy.provider_byte_offset."+r.name,H.utf8(provider.slice(0,r.provider_char_start)).length===r.provider_byte_start);
    check("copy.private_header."+r.name,body.startsWith("private theorem "+r.name+" ")||body.startsWith("private theorem "+r.name+"\n"));
  }
  const hd=json("DECLARATION_HEADERS.json"),actual=[...source.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)];
  check("headers.count",actual.length===14&&hd.count===14&&hd.private_theorems===13&&hd.public_theorems===1&&hd.definitions===0);
  for(const r of hd.headers){
    const i=source.indexOf(":=",r.char_start),header=source.slice(r.char_start,i);
    check("header.exact."+r.name,header===r.header);
    pin("header.pin."+r.name,header,r.header_identity);
    check("header.byte_offset."+r.name,H.utf8(source.slice(0,r.char_start)).length===r.byte_start);
  }
  const nm=json("NEW_LEMMA_BINDINGS.json");check("new_helpers.six",nm.count===6&&nm.rows.length===6);
  for(const r of nm.rows){
    const body=read(r.copy_file);
    pin("new_helper."+r.name,body,r);
    check("new_helper.source_span."+r.name,source.slice(r.char_start,r.char_start+body.length)===body);
    check("new_helper.author_only."+r.name,r.compiled===false&&r.source_author==="/root/uniform_gluing");
  }
  const api=json("CURRENT_API_BINDINGS.json");check("api.count",api.count===16&&api.headers.length===16);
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
  check("closure.counts",closure.accepted_inputs===59&&closure.pending_dependencies===3&&closure.new_modules===1&&closure.endpoints===1);
  check("closure.63_nodes",Object.keys(closure.graph).length===63&&closure.total_nodes===63);
  check("closure.project_edges",Object.values(closure.graph).flat().filter(x=>Object.hasOwn(closure.graph,x)).length===100&&closure.project_edges===100);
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
  visit(c.module);check("closure.reachable_63",seen.size===63);check("closure.acyclic",!cycle);check("closure.no_unknown_import",!unknown);
  check("closure.no_admission_inferred",closure.native_admission_inferred===false&&closure.no_accepted_proof_reexecution===true);
  const pending=json("PENDING_DEPENDENCIES.json");check("pending.three",pending.dependencies.length===3);
  for(const r of pending.dependencies)check("pending.no_object."+r.module,r.native_acceptance===null&&r.new_object===null);
  check("pending.current_target",pending.target_native_acceptance===null&&pending.target_new_object===null);
  const adm=json("NATIVE_ADMISSION_RESOLUTION.json");
  pin("accepted.latest_admission",read(adm.latest_admission.file),adm.latest_admission);
  check("accepted.same59_boundary",adm.accepted_count===59&&adm.pending_modules===3&&adm.target_native_acceptance===null);
  check("accepted.no_reexecution",adm.accepted_replays===0&&adm.accepted_source_recompilations===0&&adm.original_endpoint_requests===0);
  const graft=json("INPUT_GRAFTS.json"),gb=json("GRAFT_BODY_BINDINGS.json"),ge=json("GRAFT_ACTUAL_EVIDENCE.json");
  check("grafts.count",graft.grafts.length===3&&gb.count===462&&gb.rows.length===462);
  for(const g of graft.grafts){
    const evidence=ge[g.prefix];
    const actual=evidence.actual_packet,rows=gb.rows.filter(x=>x.path.startsWith(g.prefix+"/"));
    const leaves=actual.tree.filter(x=>x.type==="blob");
    check("graft.packet."+g.prefix,actual.sha===g.packet&&!actual.truncated);
    check("graft.count."+g.prefix,rows.length===g.leaves&&leaves.length===g.leaves);
    check("graft.commit."+g.prefix,evidence.raw_commit.sha===g.commit);
    for(const r of rows){
      const rel=r.path.slice(g.prefix.length+1),a=leaves.find(x=>x.path===rel);
      check("graft.identity."+r.path,!!a&&a.sha===r.git_blob_sha1&&a.mode===r.mode&&a.size===r.bytes);
      check("graft.coverage."+r.path,r.coverage==="EXACT_PREVIOUS_GIT_IDENTITY_REUSE"||r.coverage==="EXACT_PREVIOUS_WHOLE_READ_REUSE");
    }
    const rebuilt=H.buildGitTree(rows.map(x=>({...x,path:x.path.slice(g.prefix.length+1)})),H);
    check("graft.tree_hash."+g.prefix,rebuilt.sha===g.packet);
  }
  const early=json("EARLY_PUBLICATION.json");
  check("early.sole_parent",early.raw_commit.parents.length===1&&early.raw_commit.parents[0].sha==="d21cbeb08e2efa65832b936e2faa2baaaea2d8e8");
  check("early.raw_identity",early.raw_commit.sha===early.candidate&&early.raw_commit.tree.sha===early.tree);
  check("early.packet_identity",early.actual_packet.sha===early.packet&&!early.actual_packet.truncated);
  check("early.exact_seven_additions",early.actual_delta.files.length===7&&early.actual_delta.files.every(x=>x.status==="added"&&x.filename.startsWith(early.root+"/")));
  check("early.all_pass",early.all_pass===true);
  for(const [path,row] of Object.entries(early.whole_reads)){pin("early.preserved."+path,read(path==="TYPE_RETENTION.json"?"author_history/EARLY_TYPE_RETENTION.json":path),row);check("early.whole."+path,row.whole_read===true&&row.exact===true);}
  const tc=json("TYPE_RETENTION_PATH_CORRECTION.json"),oldRet=json(tc.historical_file),newRet=json(tc.current_file);
  pin("type_locator.original",read(tc.historical_file),tc.before_identity);pin("type_locator.current",read(tc.current_file),tc.after_identity);
  check("type_locator.forward",oldRet.prior_contract_file===tc.before_value&&newRet.prior_contract_file===tc.after_value&&same({...oldRet,prior_contract_file:tc.after_value},newRet));
  check("type_locator.inverse",same({...newRet,prior_contract_file:tc.before_value},oldRet));
  check("type_locator.actual_file",tc.after_value==="parent_source/EXACT_ENDPOINT_CONTRACT.json"&&typeof files[tc.after_value]==="string");
  check("type_locator.no_proof_change",tc.source_changes===0&&tc.audit_changes===0&&tc.other_fields_unchanged===true);
  const claim=json("CURRENT_CLAIM_SNAPSHOT.json"),own=json("CURRENT_OWNERSHIP.json");
  check("authority.same_task",claim.taskId==="p196-r64-fourteen-three-nine-q17-eight-twentieth-continuation-source"&&own.task===claim.taskId);
  check("authority.frozen_f2",claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===2&&claim.updatedAt===1798363871274&&claim.expiresAt===1798364771274);
  check("authority.frozen_status",claim.status==="active"&&claim.resultEventId===null);
  check("authority.no_live_inference",own.frozen_snapshot_is_not_live_assertion===true&&own.native_authority_delegated===false);
  const ps=json("PARENT_SOURCE_STATUS.json");
  check("parent.exact_candidate",ps.parent_candidate==="f576785cac084762f8e871f856298e1219d0fa58"&&ps.parent_packet==="27cff32b04f08e05720630bacc8c675e4dfa1f1f");
  check("parent.no_synthetic_approval",ps.parent_independent_review.commit==="df9543a991096f02f8a0cf0caa7b66d341696a9c"&&ps.parent_native_acceptance===null&&ps.current_independent_review===null&&ps.current_native_acceptance===null);
  const priorReview=read(ps.prior_genuine_a667_review_file);
  check("parent.prior_genuine_hash",H.fingerprint(priorReview).sha256==="4829a4b6b0503872fd83764aa888df294b619da783fb06e93ae04035e25cadf6");
  check("parent.prior_genuine_scope",json(ps.prior_genuine_a667_review_file).candidate==="a66738c25b2d3d10824b0867a2bdba6f0846bcda");
  const cr=json("CURRENT_PARENT_REVIEW_BINDING.json"),crText=read(cr.authority.report_file),crMain=JSON.parse(crText);
  pin("parent.current_genuine_report",crText,cr.authority);
  check("parent.current_genuine_status",crMain.status==="PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED"&&crMain.candidate===ps.parent_candidate&&crMain.compiled===false);
  check("parent.current_full_types",crMain.complete_source_type===prior.complete_source_type&&crMain.complete_literal_audit_type===prior.complete_literal_audit_type);
  check("parent.current_exact_source",same(crMain.source,prior.source)&&same(crMain.audit,prior.audit));
  check("parent.current_counts",crMain.review.independent_checks===77&&crMain.review.author_checks_reproduced===1541&&crMain.review.author_report_byte_exact===true);
  check("parent.current_no_reexecution",cr.current_author_reexecuted_parent_suites===false&&cr.current_target_independent_review===null&&cr.native_acceptance===null);
  check("parent.current_early_qualification",ps.early_pending_review_labels_preserved===true);
  const composition=json("SOURCE_COMPOSITION.json");
  check("composition.seven_copies_six_helpers",composition.copied_private_count===7&&composition.new_private_helpers.length===6);
  check("composition.accepted_profile",composition.accepted_profile_api==="P196.Actual196NongrowthAdjacency.two_nongrowth_profile_adjacent"&&composition.accepted_classifier_reproved===false);
  check("composition.no_new_premises",same(composition.new_public_assumptions,[]));
  const s12=read("new_helpers/future_twelve_nine_impossible.lean.txt"),s13=read("new_helpers/future_thirteen_eighteen_impossible.lean.txt");
  for(const [name,s] of [["twelve_nine",s12],["thirteen_eighteen",s13]]){
    check("interface.same_profile."+name,s.includes("two_nongrowth_profile_adjacent B (L + 1) hB.2.2.1 hB.2.2.2.1"));
    check("interface.same_zeros_small."+name,s.includes("hB0 hC0 hsmall 20"));
    check("interface.no_q18."+name,!s.includes("q 18")&&!s.includes("h18"));
    check("interface.explicit_alias."+name,s.includes("change Admissible (L + 1) B at hB")&&s.includes("change carry B (L + 1) = 0 at hB0"));
  }
  check("interface.twelve_pair",s12.includes("(h19 : q 19 = 12) (h20 : q 20 = 9)"));
  check("interface.thirteen_pair",s13.includes("(h19 : q 19 = 13) (h20 : q 20 = 18)"));
  check("interface.twelve_profile_corollary",s12.includes("compatible_two_next_small (B 21) hCompat"));
  check("interface.thirteen_forbidden_residue",s13.includes("have b20 : B 20 = 13")&&s13.includes("hCompat.2.2.1"));
  const scalar=read("new_helpers/one_low_high_zero_zero_support.lean.txt");
  check("interface.scalar_no_unneeded_upper",!scalar.includes("u ≤ 16")&&!scalar.includes("(hb : b ≤ 1)")&&!scalar.includes("(hc : c ≤ 1)"));
  check("interface.scalar_forbidden_q18",scalar.includes("(hq18 : q ≠ 18)")&&scalar.includes(": u = 10 ∨ u = 11"));
  check("interface.scalar_explicit_mod_reduction",scalar.includes("Nat.mod_eq_of_lt hvLow")&&scalar.includes("Nat.mod_eq_of_lt hvHigh"));
  check("interface.scalar_false_elimination",scalar.includes("False.elim"));
  const pub=source.slice(end+" := by".length,source.indexOf("\n#print axioms",end));
  check("public.retained_previous_call",pub.includes(prior.module.split(".").at(-1)+"."+prior.endpoint.split(".").at(-1)));
  check("public.same_actual_future",pub.includes("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
  check("public.original_third_nongrowth",pub.includes("hg h0 h1 h2 hpal"));
  check("public.inherited_width",pub.includes("hL23")&&pub.includes("hOld.2 hUten hU14 hU15 hQ17eight"));
  check("public.row_same_U",pub.includes("(hRowsThree hU18three) hQ19"));
  check("public.no_extra_incoming_witness",!pub.includes("rcases hexP")&&!pub.includes("choose P"));
  const sc=json("author_history/AXIOM_SELECTOR_CORRECTION.json"),initialChecker=read(sc.initial_checker),initialReport=json(sc.initial_report);
  check("selector_history.original_failure",initialReport.check_count===1853&&initialReport.failed.length===1&&initialReport.failed[0].name==="source.full_axiom_command");
  check("selector_history.exact_replacement",initialChecker.includes(sc.before)&&read("AUTHOR_DATA_CHECKER.js").includes(sc.after));
  check("selector_history.no_source_change",sc.source_changes===0&&sc.audit_changes===0);
  const role=json("ROLE_AND_EXECUTION_BOUNDARY.json"),status=json("FINAL_STATUS.json"),novel=json("NOVELTY_AND_SCOPE_CHECK.json");
  for(const key of ["lean_executions","model_evaluations","project_helper_executions","controller_executions","original_endpoint_requests","ref_updates","accepted_proof_replays","accepted_source_compilations"])check("execution.zero."+key,role[key]===0);
  check("execution.author_only",role.independent_review===null&&role.native_acceptance===null&&role.portable_wrappers_executed===false);
  check("status.uncompiled",status.status==="COMPLETE_SOURCE_PACKET_UNCOMPILED_AWAITING_INDEPENDENT_REVIEW"&&status.source_review===null&&status.native_acceptance===null&&status.new_object===null);
  check("status.exact_scope",status.accepted_inputs===59&&status.pending_dependencies===3&&status.new_modules===1&&status.total_nodes===63&&status.project_edges===100&&status.standard_edges===5);
  check("status.early_supersession",status.early_scope_superseded_for_metadata_completion_only===true&&status.source_and_audit_unchanged_from_early===true);
  check("novelty.no_model_or_realizability",novel.computational_screening_performed===false&&novel.tuple_realizability_claim===false&&novel.future_pair_helpers_require_Q18===false);
  check("checks.unique_names",new Set(checks.map(x=>x.name)).size===checks.length);
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL_AUTHOR_STRUCTURAL_DATA":"PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED",scope:"Current exact source/type/API/copy/dependency/graph DATA; no Lean or model execution",check_count:checks.length,checks,failed};
}
