function verifyQ17EightTwentiethResiduePacket(files,H) {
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
  check("copies.six",copies.count===6&&copies.rows.length===6);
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
  check("headers.count",actual.length===9&&hd.count===9&&hd.private_theorems===8&&hd.public_theorems===1&&hd.definitions===0);
  for(const r of hd.headers){
    const i=source.indexOf(":=",r.char_start),header=source.slice(r.char_start,i);
    check("header.exact."+r.name,header===r.header);
    pin("header.pin."+r.name,header,r.header_identity);
    check("header.byte_offset."+r.name,H.utf8(source.slice(0,r.char_start)).length===r.byte_start);
  }
  const nm=json("NEW_LEMMA_BINDINGS.json");check("new_helpers.two",nm.count===2&&nm.rows.length===2);
  for(const r of nm.rows){
    const body=read(r.copy_file);
    pin("new_helper."+r.name,body,r);
    check("new_helper.source_span."+r.name,source.slice(r.char_start,r.char_start+body.length)===body);
    check("new_helper.author_only."+r.name,r.compiled===false&&r.source_author==="/root/uniform_gluing");
  }
  const api=json("CURRENT_API_BINDINGS.json");check("api.count",api.count===13&&api.headers.length===13);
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
  check("closure.counts",closure.accepted_inputs===59&&closure.pending_dependencies===4&&closure.new_modules===1&&closure.endpoints===1);
  check("closure.64_nodes",Object.keys(closure.graph).length===64&&closure.total_nodes===64);
  check("closure.project_edges",Object.values(closure.graph).flat().filter(x=>Object.hasOwn(closure.graph,x)).length===101&&closure.project_edges===101);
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
  visit(c.module);check("closure.reachable_64",seen.size===64);check("closure.acyclic",!cycle);check("closure.no_unknown_import",!unknown);
  check("closure.no_admission_inferred",closure.native_admission_inferred===false&&closure.no_accepted_proof_reexecution===true);
  const graft=json("INPUT_GRAFTS.json"),gb=json("GRAFT_BODY_BINDINGS.json"),ge=json("GRAFT_ACTUAL_EVIDENCE.json");
  check("grafts.count",graft.grafts.length===2&&gb.count===526&&gb.rows.length===526);
  for(const g of graft.grafts){
    const evidence=ge[g.prefix],actual=evidence.actual_packet,rows=gb.rows.filter(x=>x.path.startsWith(g.prefix+"/")),leaves=actual.tree.filter(x=>x.type==="blob");
    check("graft.packet."+g.prefix,actual.sha===g.packet&&!actual.truncated);
    check("graft.count."+g.prefix,rows.length===g.leaves&&leaves.length===g.leaves);
    check("graft.commit."+g.prefix,evidence.raw_commit.sha===g.commit);
    for(const r of rows){
      const rel=r.path.slice(g.prefix.length+1),a=leaves.find(x=>x.path===rel);
      check("graft.identity."+r.path,!!a&&a.sha===r.git_blob_sha1&&a.mode===r.mode&&a.size===r.bytes);
      check("graft.coverage."+r.path,r.coverage==="EXACT_PREVIOUS_GIT_IDENTITY_REUSE"||r.coverage==="EXACT_PREVIOUS_WHOLE_READ_REUSE");
    }
    check("graft.tree_hash."+g.prefix,H.buildGitTree(rows.map(x=>({...x,path:x.path.slice(g.prefix.length+1)})),H).sha===g.packet);
  }
  const pending=json("PENDING_DEPENDENCIES.json");check("pending.four",pending.dependencies.length===4);
  for(const r of pending.dependencies){
    check("pending.no_object."+r.module,r.native_acceptance===null&&r.new_object===null);
    if(r.review_file)check("pending.review_locator."+r.module,gb.rows.some(x=>x.path===r.review_file));
    if(r.independent_review?.report_file)check("pending.nested_review_locator."+r.module,gb.rows.some(x=>x.path===r.independent_review.report_file));
  }
  check("pending.current_target",pending.target_native_acceptance===null&&pending.target_new_object===null);
  const adm=json("NATIVE_ADMISSION_RESOLUTION.json");
  pin("accepted.latest_admission",read(adm.latest_admission.file),adm.latest_admission);
  check("accepted.same59_boundary",adm.accepted_count===59&&adm.pending_modules===4&&adm.target_native_acceptance===null);
  check("accepted.no_reexecution",adm.accepted_replays===0&&adm.accepted_source_recompilations===0&&adm.original_endpoint_requests===0);
  const early=json("EARLY_PUBLICATION.json");
  check("early.sole_parent",early.raw_commit.parents.length===1&&early.raw_commit.parents[0].sha==="81c5e02d57c3231b4a1a369c2267a25ebc0d1b2b");
  check("early.raw_identity",early.raw_commit.sha===early.candidate&&early.raw_commit.tree.sha===early.tree);
  check("early.packet_identity",early.actual_packet.sha===early.packet&&!early.actual_packet.truncated);
  check("early.exact_seven_additions",early.actual_delta.files.length===7&&early.actual_delta.files.every(x=>x.status==="added"&&x.filename.startsWith(early.root+"/")));
  check("early.all_pass",early.all_pass===true);
  for(const [path,row]of Object.entries(early.whole_reads)){pin("early.unchanged."+path,read(path),row);check("early.whole."+path,row.whole_read===true&&row.exact===true);}
  const claim=json("CURRENT_CLAIM_SNAPSHOT.json"),own=json("CURRENT_OWNERSHIP.json");
  check("authority.same_task",claim.taskId==="p196-r64-fourteen-three-nine-q17-eight-twentieth-continuation-source"&&own.task===claim.taskId);
  check("authority.frozen_f2",claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===2&&claim.updatedAt===1798363871274&&claim.expiresAt===1798364771274);
  check("authority.frozen_status",claim.status==="active"&&claim.resultEventId===null);
  check("authority.no_live_inference",own.frozen_snapshot_is_not_live_assertion===true&&own.native_authority_delegated===false);
  const ps=json("PARENT_SOURCE_STATUS.json");
  check("parent.exact_candidate",ps.parent_candidate==="7e34a365d96038bbf8cc1e872f0b019872a005cb"&&ps.parent_packet==="f47dcd1b26b125feda4c5d68f7c9b195ae53045a");
  check("parent.no_synthetic_approval",ps.parent_independent_review===null&&ps.parent_native_acceptance===null&&ps.current_independent_review===null&&ps.current_native_acceptance===null);
  const ar=read(ps.ancestor_genuine_review.report_file),aro=JSON.parse(ar);
  pin("parent.ancestor_review",ar,ps.ancestor_genuine_review);
  check("parent.ancestor_exact_scope",aro.candidate==="f576785cac084762f8e871f856298e1219d0fa58"&&aro.status==="PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED"&&aro.compiled===false);
  const comp=json("SOURCE_COMPOSITION.json");
  check("composition.six_copies_two_helpers",comp.copied_private_count===6&&comp.new_private_helpers.length===2);
  check("composition.accepted_profile",comp.accepted_profile_api==="P196.Actual196NongrowthAdjacency.two_nongrowth_profile_adjacent"&&comp.accepted_classifier_reproved===false);
  check("composition.root_proposal_disclosed",comp.Root_proposed_four_pairs===true&&comp.source_author==="/root/uniform_gluing");
  check("composition.no_new_premises",same(comp.new_public_assumptions,[]));
  const scalar=read("new_helpers/four_pairs_emit_eight.lean.txt"),future=read("new_helpers/future_eight_profile_pairs_impossible.lean.txt");
  check("scalar.stated_four_pairs",scalar.includes("(x = 12 ∧ (y = 5 ∨ y = 14))")&&scalar.includes("(x = 13 ∧ (y = 4 ∨ y = 13))"));
  check("scalar.explicit_quotient_values",scalar.includes("have hlo1 : lo = 1")&&scalar.includes("have hhi0 : hi = 0")&&scalar.includes("have hhi1 : hi = 1"));
  check("scalar.separate_recurrences",scalar.includes("(hlo : lo = (x + l) / 10)")&&scalar.includes("(hhi : hi = (y + k) / 10)")&&scalar.includes("(hb : b = (y + lo) % 10 + (x + hi) % 10)"));
  check("scalar.no_classifier_reproof",!scalar.includes("edgeB")&&!scalar.includes("masks_compatible")&&!scalar.includes("labelClass"));
  check("future.accepted_profile",future.includes("two_nongrowth_profile_adjacent B (L + 1) hB.2.2.1 hB.2.2.2.1"));
  check("future.same_zeros_small",future.includes("hB0 hC0 hsmall 20"));
  check("future.no_q18",!future.includes("q 18")&&!future.includes("h18"));
  check("future.explicit_alias",future.includes("change Admissible (L + 1) B at hB")&&future.includes("change carry B (L + 1) = 0 at hB0"));
  check("future.scalar_call_same_q",future.includes("four_pairs_emit_eight (q 19) (q 20) (carry q 19)")&&future.includes("ql19 qb21 low20 high20 emit20 hs"));
  check("future.eight_residue",future.includes("have hEight : B 20 = 8")&&future.includes("hCompat.2.2.1")&&future.includes("rw [hEight] at hmod"));
  const pub=source.slice(end+" := by".length,source.indexOf("\n#print axioms",end));
  check("public.retained_parent_call",pub.includes(prior.module.split(".").at(-1)+"."+prior.endpoint.split(".").at(-1)));
  check("public.inherited_width",pub.includes("have hBase := hPrevious.1.1")&&pub.includes("(hBase.2 hUten hU14 hU15 hQ17eight).1"));
  check("public.same_actual_future",pub.includes("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
  check("public.all_four_or_joins",pub.includes("Or.inl ⟨h19, Or.inl h20⟩")&&pub.includes("Or.inl ⟨h19, Or.inr h20⟩")&&pub.includes("Or.inr ⟨h19, Or.inl h20⟩")&&pub.includes("Or.inr ⟨h19, Or.inr h20⟩"));
  check("public.no_new_history_witness",!pub.includes("choose P")&&!pub.includes("rcases hexP"));
  const role=json("ROLE_AND_EXECUTION_BOUNDARY.json"),status=json("FINAL_STATUS.json"),novel=json("NOVELTY_AND_SCOPE_CHECK.json");
  for(const key of ["lean_executions","model_evaluations","project_helper_executions","controller_executions","original_endpoint_requests","ref_updates","accepted_proof_replays","accepted_source_compilations"])check("execution.zero."+key,role[key]===0);
  check("execution.author_only",role.independent_review===null&&role.native_acceptance===null&&role.portable_wrappers_executed===false&&role.Root_proposed_four_numeric_pairs===true);
  check("status.uncompiled",status.status==="COMPLETE_SOURCE_PACKET_UNCOMPILED_AWAITING_INDEPENDENT_REVIEW"&&status.source_review===null&&status.native_acceptance===null&&status.new_object===null);
  check("status.exact_scope",status.accepted_inputs===59&&status.pending_dependencies===4&&status.new_modules===1&&status.total_nodes===64&&status.project_edges===101&&status.standard_edges===5);
  check("status.early_supersession",status.early_scope_superseded_for_metadata_completion_only===true&&status.source_and_audit_unchanged_from_early===true);
  check("novelty.exact_four_pairs",same(novel.new_forbidden_pairs,[[12,5],[12,14],[13,4],[13,13]]));
  check("novelty.no_model_or_realizability",novel.computational_screening_performed===false&&novel.tuple_realizability_claim===false&&novel.Q18_premise===false&&novel.accepted_classifier_reproved===false);
  check("checks.unique_names",new Set(checks.map(x=>x.name)).size===checks.length);
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL_AUTHOR_STRUCTURAL_DATA":"PASS_AUTHOR_STRUCTURAL_DATA_UNCOMPILED",scope:"Current exact text/type/API/copy/dependency/graph DATA; no Lean or model execution",check_count:checks.length,checks,failed};
}
