function verifySixteenthThreePruning(F, reuse, H) {
  const checks=[], ck=(name,passed)=>checks.push({name,passed:!!passed}), J=p=>JSON.parse(F[p]), same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const rows=new Map(reuse.map(r=>[r.path,r]));
  for(const [p,s] of Object.entries(F)) rows.set(p,{path:p,...H.fingerprint(s)});
  const identity=(s,r)=>typeof s==="string"&&["bytes","sha256","git_blob_sha1","mode"].every(k=>H.fingerprint(s)[k]===r[k]);
  const bound=(name,r)=>{const a=rows.get(r.file);ck(name+"_present",!!a);for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck(name+"_"+k,!!a&&a[k]===r[k]);};
  const T=J("PUBLIC_TYPES.json"),P=J("historical/four_pruning/PUBLIC_TYPES.json"),s=F[T.source.file],a=F[T.audit.file],old=F["historical/four_pruning/"+P.source.file];
  ck("source_identity",identity(s,T.source));ck("audit_identity",identity(a,T.audit));
  ck("public_type_literal",s.includes("theorem "+T.endpoint.split(".").pop()+T.complete_source_type+" := by\n"));
  ck("audit_type_literal",a.includes("example"+T.complete_literal_audit_type+" := by\n"));
  ck("same_telescope",T.public_telescope===P.public_telescope);
  ck("original17_14_five",T.original_binders===17&&T.original_premises===14&&T.conclusion_implications===5&&T.new_premises===0);
  ck("retained_complete_source_type",T.retained_source_type===P.complete_source_type);
  ck("retained_complete_literal_type",T.retained_literal_type===P.complete_literal_audit_type);
  const prefix=T.public_telescope+" :\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →\n";
  ck("exact_source_conjunction",T.complete_source_type===prefix+"    (\n"+P.complete_source_type.slice(prefix.length)+"\n    ) ∧\n"+T.new_conditional);
  ck("exact_audit_conjunction",T.complete_literal_audit_type===prefix+"    (\n"+P.complete_literal_audit_type.slice(prefix.length)+"\n    ) ∧\n"+T.new_conditional);
  ck("exact_conditional_coordinates",same(T.new_conditional_exclusion,{U16:3,Q16:8,U17:2})&&same(T.retained_conditional_U17,[3,4]));
  ck("no_original_tuple_removed",T.original_support_tuple_exclusions===0);
  ck("one_direct_import",same([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[P.module]));
  ck("source_axioms_once",(s.match(/#print axioms/g)||[]).length===1);
  ck("audit_axioms_once",(a.match(/#print axioms/g)||[]).length===1);
  ck("audit_no_redundant_intro",!a.includes("intro t ht d L"));
  ck("ordinary_proof_only",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(s));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])ck("option_"+option,s.includes(option));
  const comp=J("SOURCE_COMPOSITION.json");ck("43_exact_copies",comp.copies.length===43);
  for(const d of comp.copies){const body=old.slice(d.origin.character_offset,d.origin.character_offset+d.bytes);
    // Character and byte lengths differ for Unicode, so locate the exact stored hash at the next declaration boundary.
    const at=d.origin.character_offset,next=old.slice(at).search(/\n(?:private )?(?:theorem|def)\s/);
    const end=next<0?old.length:at+next+1;
    const exact=old.slice(at,end);
    ck("copy_origin_hash_"+d.name,identity(exact,d));
    ck("copy_current_bytes_"+d.name,s.slice(d.current.character_offset,d.current.character_offset+exact.length)===exact);
    ck("copy_current_byte_offset_"+d.name,H.utf8(s.slice(0,d.current.character_offset)).length===d.current.utf8_byte_offset);
    ck("copy_origin_byte_offset_"+d.name,H.utf8(old.slice(0,at)).length===d.origin.utf8_byte_offset);
  }
  const adapt=comp.adapted_incoming_lemma;let changed=adapt.before.trimEnd()+"\n\n";
  for(const [from,to] of adapt.ordered_replacements){ck("adapt_unique_"+from,changed.split(from).length===2);changed=changed.replace(from,to);}
  ck("adapt_complete_forward",changed===adapt.after);
  ck("adapt_origin_exact",old.slice(adapt.origin.character_offset,adapt.origin.character_offset+adapt.before.length)===adapt.before);
  ck("adapt_current_present",s.includes(adapt.after));ck("adapt_identity",identity(adapt.before,adapt.before_identity)&&identity(adapt.after,adapt.after_identity));
  const starts=[...s.matchAll(/^(private )?(theorem|def)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)],decl=J("DECLARATION_BINDINGS.json");
  ck("55_declarations",decl.count===55&&starts.length===55);
  for(let i=0;i<starts.length;i++){const d=decl.declarations[i],m=starts[i],end=i+1<starts.length?starts[i+1].index:s.length,b=s.slice(m.index,end);ck("declaration_name_"+i,d.name===m[3]);ck("declaration_body_"+d.name,identity(b,d.body_identity));ck("declaration_header_"+d.name,b.slice(0,b.indexOf(":="))===d.header&&identity(d.header,d.header_identity));}
  const I=J("INPUT_BINDINGS.json"),OI=J("historical/four_pruning/INPUT_BINDINGS.json"),G=J("EXACT_SOURCE_CLOSURE.json"),OG=J("historical/four_pruning/EXACT_SOURCE_CLOSURE.json");
  for(const k of ["accepted_records","accepted_provider_maps","original45_authority_unchanged","original47_authority_unchanged"])ck("accepted_unchanged_"+k,same(I[k],OI[k]));
  ck("47_9_1_scope",I.accepted_inputs===47&&I.pending_inputs===9&&I.new_modules===1&&I.endpoints===1&&I.accepted_records.length===47);
  ck("57_93_5_closure",Object.keys(G.graph).length===57&&G.edges.filter(e=>e.kind==="project").length===93&&G.edges.filter(e=>e.kind==="standard").length===5);
  for(const [m,imports] of Object.entries(OG.graph))ck("prior_graph_unchanged_"+m,same(G.graph[m],imports));
  const seen=new Set(),walk=m=>{if(seen.has(m)||!G.graph[m])return;seen.add(m);for(const n of G.graph[m])walk(n);};walk(T.module);
  ck("minimal_reachable_closure",seen.size===57&&Object.keys(G.graph).every(m=>seen.has(m)));
  for(const [m,r] of Object.entries(G.accepted_source_bindings))bound("accepted_source_"+m,r);
  ck("historical_fifteenth_locator_real",rows.has(I.historical_fifteenth_source_review));
  for(const d of I.pending_dependencies){
    bound("pending_source_"+d.module,d.source);bound("pending_audit_"+d.module,d.audit);
    ck("pending_source_whole_"+d.module,identity(F[d.source.file],d.source));ck("pending_audit_whole_"+d.module,identity(F[d.audit.file],d.audit));
    ck("pending_objects_null_"+d.module,d.object===null&&d.native_receipt===null&&d.admission===null);
    ck("pending_import_graph_"+d.module,same([...F[d.source.file].matchAll(/^import (.+)$/gm)].map(x=>x[1]),G.graph[d.module]));
    const ct=J(d.contract);ck("pending_source_type_"+d.module,F[d.source.file].includes(ct.complete_source_type));ck("pending_audit_type_"+d.module,F[d.audit.file].includes(ct.complete_literal_audit_type));
    if(d.current_independent_source_review){const rr=d.current_independent_source_review,r=J(rr.file);bound("genuine_review_"+d.module,rr);ck("review_status_"+d.module,r.status==="PASS_UNCOMPILED");ck("review_candidate_"+d.module,r.candidate.commit===d.candidate);ck("review_source_audit_"+d.module,r.source.sha256===d.source.sha256&&r.audit.sha256===d.audit.sha256);ck("review_types_"+d.module,r.complete_source_type===ct.complete_source_type&&r.complete_literal_audit_type===ct.complete_literal_audit_type);}
  }
  ck("seven_genuine_prerequisite_reviews",I.pending_dependencies.filter(d=>d.current_independent_source_review).length===7);
  const apis=J("API_BINDINGS.json").bindings,originalApis=J("historical/four_pruning/API_BINDINGS.json").bindings;
  ck("21_api_bindings",apis.length===21);
  for(const x of apis){bound("api_provider_"+x.name,{file:x.provider_file,...x.provider});ck("api_header_identity_"+x.name,identity(x.header,x.header_identity));if(x.name===P.endpoint.split(".").pop()){ck("new_direct_parent_header",old.slice(x.character_offset,x.character_offset+x.header.length)===x.header);}else{const y=originalApis.find(y=>y.name===x.name);ck("exact_inherited_api_"+x.name,!!y&&x.header===y.header&&same(x.header_identity,y.header_identity)&&same(x.provider,y.provider)&&x.provider_file==="historical/four_pruning/"+y.provider_file);}}
  for(const term of ["incoming_three_two_upper","actual_sixteen_three_state","actual_three_two_impossible","actual_future_constraints","late_width_room","raw_seventeen_range","three_or_four_of_not_two"])ck("public_join_"+term,s.slice(s.indexOf("theorem "+T.endpoint.split(".").pop())).includes(term));
  ck("same_AP_incoming",adapt.after.includes("incoming_thirteen_prefix A P U V W L")&&adapt.after.includes("incoming_fifteen_ancestor_data A P U V W"));
  ck("same_P18_growing_emission",adapt.after.includes("grow_step P W 17 hi18 hP hGrowP")&&adapt.after.includes("nine_to_thirteen_remainder"));
  ck("actual_D17_bound",s.includes("have hD17 := hFuture.2 17")&&s.includes("rw [← hD]\n  exact hD17"));
  ck("explicit_False_elimination",s.includes("exact False.elim (actual_three_two_impossible"));
  for(const r of J("DATA_INPUT_BINDINGS.json").files)ck("complete_DATA_input_"+r.path,identity(F[r.path],r));
  const failed=checks.filter(x=>!x.passed);
  return {schema:1,status:failed.length?"FAIL_AUTHOR_DATA":"PASS_AUTHOR_DATA_ONLY",check_count:checks.length,failed_count:failed.length,checks,qualification:"Pure text/hash/provenance/graph checks, not Lean or mathematical-model execution. No independent approval or native acceptance."};
}
