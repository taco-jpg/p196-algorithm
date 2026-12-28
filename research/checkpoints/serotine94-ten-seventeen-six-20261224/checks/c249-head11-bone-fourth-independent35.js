(function reviewBOneFourth(I,U){
  const D=I.contract, A=D.author_checker_inputs, C=I.context_authority, s=D.complete_source, a=D.complete_audit, c=A.conservation;
  const checks=[]; const test=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
  const id=(raw,p)=>typeof raw==="string"&&p&&U.git(raw)===(p.blob??p.blob_sha)&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
  const norm=s=>s.trim().replace(/\s+/g," ");
  function declarations(raw){
    const all=[...raw.matchAll(/^(?:(private) )?(theorem|def|structure) ([A-Za-z0-9_]+)/gm)];
    return all.map((m,j)=>{const next=j+1<all.length?all[j+1].index:raw.length;let end=next;
      if(j+1===all.length){const x=raw.indexOf("\nend ",m.index);if(x>=0)end=x+1;}
      const body=raw.slice(m.index,end);let cut=body.indexOf(":=");if(cut<0)cut=body.indexOf(" where");
      return {name:m[3],kind:m[2],private:!!m[1],raw:body,header:cut<0?body.trimEnd():body.slice(0,cut).trimEnd()};
    });
  }
  function binders(h){
    const head=h.replace(/^(?:private )?(?:theorem|def|example)(?: [A-Za-z0-9_]+)?/,"");let depth=0,start=0,out=[];
    for(let j=0;j<head.length;j++){if(head[j]==="("){if(depth===0)start=j+1;depth++;}
      else if(head[j]===")"){depth--;if(depth===0){const g=head.slice(start,j),k=g.indexOf(":");if(k>=0)out.push(...g.slice(0,k).trim().split(/\s+/));}}
      else if(head[j]===":"&&depth===0)break;}
    return out;
  }
  const defs=declarations(s),pub=defs.filter(d=>d.kind==="theorem"&&!d.private),priv=defs.filter(d=>d.private),definition=defs.filter(d=>d.kind==="def");
  const byName=Object.fromEntries(defs.map(x=>[x.name,x])),m=A.context, map=new Map(m.map(x=>[x.module,x]));
  const parent=m.at(-2),root=m.at(-1),P=JSON.parse(A.parent_peer.raw);
  const qname="Direct196Nongrowth.FourFourteenSixteenBOneFourth.physical_four_fourteen_sixteen_bone_fourth";
  const ins=["s","r","q","p","u","v","w","LS","LR","LQ","LP","LU","LV","LW","data"];
  test("authenticated_subject_and_complete_context_authority",id(I.contract_raw,I.contract_pin)&&id(I.context_authority_raw,I.context_authority_pin),{subject:I.contract_pin,prior_context:I.context_authority_pin});
  test("source_and_full_audit_exact_identities",id(s,D.source)&&id(a,D.audit)&&s===A.source.raw&&a===A.audit.raw,{source:D.source,audit:D.audit});
  test("all_embedded_support_identities",id(U.canonical(c),D.conservation)&&id(D.complete_author_checker,D.author_checker)&&id(U.canonical(D.author_result),D.author_result_pin)&&id(U.canonical(D.complete_reproduction),D.reproduction));
  test("complete_seven_part_source_forward_and_reverse",Object.values(c.source_parts).join("")===s&&Object.values(c.source_parts).slice().reverse().reduce((tail,v)=>v+tail,"")===s,{ordered_parts:Object.keys(c.source_parts)});
  test("new_declaration_blocks_and_hashes_exact",c.new_definitions.length===3&&c.new_private_scalars.length===3&&[...c.new_definitions,...c.new_private_scalars].every(x=>byName[x.name]?.raw===x.complete_declaration&&id(x.complete_declaration,x.block_pin)));
  test("sole_full15_public_caller",pub.length===1&&priv.length===3&&definition.length===3&&U.eq(binders(pub[0].header),ins),{inputs:ins});
  const iface=D.public_interfaces[0], ah=a.slice(a.indexOf("example"),a.indexOf(" := by",a.indexOf("example")));
  const st=pub[0].header.replace(/^theorem [A-Za-z0-9_]+/,"").replaceAll("Direct196Nongrowth.FourFourteenSixteenBOneFourth.","");
  const at=ah.replace(/^example/,"").replaceAll("Direct196Nongrowth.FourFourteenSixteenBOneFourth.","");
  test("complete_source_audit_types_match",norm(st)===norm(at)&&pub[0].header===iface.complete_header&&ah===iface.audit_complete_header);
  test("ordered_application_and_qualified_queries",norm(a).includes("exact "+qname+" "+ins.join(" "))&&a.includes("#check @"+qname)&&a.includes("#print axioms "+qname)&&(a.match(/^example\b/gm)||[]).length===1&&(a.match(/^#print axioms /gm)||[]).length===1);
  test("strict_source_options_and_no_proof_bypass",U.eq(s.match(/^set_option .*$/gm),["set_option autoImplicit false","set_option Elab.async false"])&&U.eq(a.match(/^set_option .*$/gm),["set_option autoImplicit false"])&&!/\b(sorry|admit|axiom|native_decide|run_tac|unsafe)\b|maxHeartbeats|maxRecDepth|maxMemory|linter\./.test(s));
  test("whole_parent_plus_conclusion_side_B1_only",norm(byName.FourFourteenSixteenBOneFourthData.raw).includes(":= FourFourteenSixteenSixOlderData s r q p u v w LS LR LQ LP LU LV LW ∧ (carry u (LU - 2) = 1 → BOneEarlierFourthData q p u LQ LP LU LV LW)")&&!pub[0].header.includes("bitOne")&&pub[0].raw.includes("refine ⟨data, ?_⟩\n  intro bitOne"));
  test("guarded_fourteen_fields_and_unfixed_high_four",byName.BOneEarlierFourthData.raw.split(":=")[1].split("∧").length===14&&D.field_ledger.length===14&&byName.BOneEarlierFourthData.raw.includes("carry q (LQ - 4) ≤ 1")&&!/carry q \(LQ - 4\) = [01]/.test(byName.BOneEarlierFourthData.raw));
  test("all_fourteen_source_records_authenticated",m.length===14&&m.every(r=>id(r.complete_text,r.pin))&&root.complete_text===s&&U.eq(root.pin,D.source));
  const prior=m.slice(0,-1), cm=new Map(C.complete_source_context.map(x=>[x.module,x]));
  test("thirteen_whole_prior_records_match_external_authority",prior.length===13&&prior.every(r=>U.eq(r,cm.get(r.module))),{retained:prior.map(r=>({module:r.module,pin:r.pin,record_sha256:U.sha256(U.canonical(r))}))});
  test("declared_record_inverse_and_original_order",U.eq(prior.map(r=>r.module),c.old_context_order)&&c.whole_parent_record_hashes.every((h,j)=>h.module===prior[j].module&&U.eq(h.pin,prior[j].pin)&&h.sha256===U.sha256(U.canonical(prior[j])))&&U.eq(root,c.new_record));
  const edges=[],external=[];for(const r of m){const imports=[...r.complete_text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);for(const to of imports)(to.startsWith("P196.")?edges:external).push({from:r.module,to});}
  test("literal_closed_fourteen_twentyone_graph",edges.length===21&&U.eq(edges,D.literal_import_graph.edges)&&U.eq(external,D.literal_import_graph.external_edges)&&U.eq(m.map(r=>r.module),D.literal_import_graph.nodes)&&edges.every(e=>map.has(e.to)));
  test("single_added_edge_and_dependency_order",U.eq(edges.at(-1),{from:root.module,to:parent.module})&&edges.every(e=>m.findIndex(r=>r.module===e.to)<m.findIndex(r=>r.module===e.from))&&U.eq(edges.slice(0,-1),P.graphs[1].edges));
  test("parent_source_audit_and_definition_literal",id(c.parent_complete_source_and_audit.source.raw,c.parent_complete_source_and_audit.source.pin)&&id(c.parent_complete_source_and_audit.audit.raw,c.parent_complete_source_and_audit.audit.pin)&&c.parent_complete_source_and_audit.source.raw===parent.complete_text&&parent.complete_text.includes(c.whole_parent_definition)&&c.whole_parent_definition===D.whole_parent.definition);
  test("genuine_root56_parent_authority_join",id(A.parent_peer.raw,A.parent_peer.pin)&&P.genuine_independent===true&&P.all_checks_pass===true&&P.independent_check_count===56&&P.subjects.head.source.blob===parent.pin.blob&&P.complete_selected_sources.head.source===parent.complete_text&&P.complete_selected_sources.head.audit===c.parent_complete_source_and_audit.audit.raw,{peer:A.parent_peer.pin,scope:"Existing parent source/API authority reused; no re-review credit."});
  test("all_fifteen_imported_definitions_exact",A.imported_definitions.length===15&&A.imported_definitions.every(x=>map.get(x.module)?.complete_text.includes(x.complete_declaration)));
  test("all_four_public_called_interfaces_exact",A.called_apis.length===4&&A.called_apis.every(x=>{const r=map.get(x.module),d=declarations(r.complete_text).find(v=>v.name===x.name);return d?.header===x.complete_header&&U.eq(binders(d.header),x.outer_explicit_inputs)&&r.pin.blob===x.source.blob;}));
  test("carry_bounded_owner_and_coefficient_projection",A.called_apis.find(x=>x.name==="carry_bounded").qualified_name==="DecimalDigits.carry_bounded"&&s.includes("carry_bounded p LP haP.2.2.1")&&s.includes("carry_bounded q LQ haQ.2.2.1"));
  test("same_p_u_nongrowth_indices",s.includes("physical_fourth_nongrowth p u LP LU pu haP pNongrowing iP")&&s.includes("pHighThree.trans bitOne")&&s.includes("simpa only [zeroA, Nat.sub_zero] using pLowThree")&&s.includes("simpa only [Nat.sub_sub, pHighThreeOne] using pFacts.high_eq"));
  test("same_q_p_growth_indices",s.includes("physical_fourth_growth q p LQ LP qp haQ qGrowth iQ")&&s.includes("simpa only [Nat.sub_sub] using qFacts.high_eq")&&s.includes("simpa only [qThird.2] using qFacts.low_eq")&&s.includes("(8 + 9 * carry q (LQ - 2) + carry q (LQ - 3)) % 10"));
  test("whole_B1_cover_and_existing_growth_reused",s.includes("have oneKeep := oneData bitOne")&&s.includes("have coverKeep := wholeCover")&&s.includes("rcases qModes with nongrowing | growing")&&s.includes("have zeroQ := nongrowing.1")&&s.includes("exact ⟨third, lowThree⟩"));
  test("index_three_fits_precede_local_and_map_calls",s.indexOf("have qInitial : 6 ≤ LQ")<s.indexOf("have pFacts := local_facts p LP 3 haP iP")&&s.indexOf("have iQ : 3 < LQ")<s.indexOf("have qFacts := local_facts q LQ 3 haQ iQ"));
  const rows=[];for(let X=0;X<=18;X++)for(let H=0;H<=1;H++){const Y=(X+1)%10+(X+H)%10;if(Math.floor((X+H)/10)===1&&[0,1,9,10].includes(Y))rows.push({X,H,Y,K:Math.floor((X+1)/10)});}
  test("independent_preceding_scalar_exact_rows",U.eq(rows,[{X:9,H:1,Y:0,K:1},{X:10,H:0,Y:1,K:1},{X:14,H:0,Y:9,K:1},{X:14,H:1,Y:10,K:1}]),{rows,scope:"Finite scalar premises only, not word or occurrence enumeration."});
  const interval=[];for(let X=0;X<=18;X++)for(let D0=0;D0<=1;D0++)for(let F=0;F<=1;F++){const E=Math.floor((X+F)/10),K=Math.floor((X+D0)/10),P0=(X+D0)%10+(8+9*D0+E)%10;if(P0>=9&&P0<=14)interval.push({X,D:D0,E,F,K,P:P0});}
  test("independent_middle_scalar_relation_all_cases",interval.length===48&&interval.every(r=>r.K===r.E&&r.X+8===r.P+9*r.E),{cases:interval.length});
  const retained=interval.filter(r=>[9,10,14].includes(r.P)),qs=[...new Set(retained.map(r=>r.X))].sort((a,b)=>a-b);
  test("all_six_correlated_q_values_and_free_bits_retained",U.eq(qs,[1,2,6,10,11,15])&&retained.length===24&&qs.every(X=>retained.filter(r=>r.X===X).length===4),{rows:retained});
  const collisions=[];for(let D0=0;D0<=1;D0++)for(let E=0;E<=1;E++)for(const z of [1,2,6])if(8+9*D0===z+9*E)collisions.push({D:D0,E,z});
  test("width_six_same_word_collision_excluded",collisions.length===0&&s.includes("have reflected := haQ.2.2.2.1 2")&&s.includes("have same : q 2 = q 3")&&s.includes("bitD bitE (same.symm.trans qThird.1) qValues"));
  test("width_chain_uses_retained_equalities_only",A.imported_definitions.find(x=>x.name==="HeadElevenIncomingData").complete_declaration.includes("LU = LP")&&D.whole_parent.definition.includes("LP = LQ + 1")&&A.imported_definitions.find(x=>x.name==="FourFourteenSixteenReflectedZeroData").complete_declaration.includes("LW = LV ∧ LV = LU + 1")&&s.includes("have qWide : 7 ≤ LQ"));
  const fields="pLowFour, qExact.1, qExact.2, pExact.2, pRange.1, pRange.2, qValues, bitE, qBitF, qWide, by omega, by omega, by omega, by omega";
  test("final_constructor_exact_fourteen_order",norm(s).includes("exact ⟨"+fields+"⟩"));
  test("original_three_source_object_records_separate",A.original_context.selected_basis_three.records.length===3&&A.original_context.selected_basis_three.whole_basis_preserved===true&&A.original_context.new_restore_selection===false&&A.original_context.global_admission_changes===0);
  test("external_original_and_extended911_boundaries_preserved",A.original_context.external_accepted_IncomingPredecessorPrefix.module==="P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix"&&A.extended911_historical_native_boundary.extended_supplier_source.blob==="911fb61dcee393da6777ffcfcc736534b2173d7b"&&A.extended911_historical_native_boundary.source_level_header_matching_does_not_establish_native_acceptance===true);
  const H=eval(D.complete_reproduction.declaration_helper.complete_text), ar=eval(D.complete_author_checker)(A,U,H);ar.source_assessments=D.author_source_assessments;ar.assessment_count=ar.source_assessments.length;
  test("author78_reproduction_exact_separately_attributed",ar.pass&&ar.checks_total===78&&U.eq(ar,D.author_result)&&id(U.canonical(ar),D.author_result_pin),{author_checks:78,author_assessments:ar.assessment_count,independent_credit:0});
  test("no_new_canonical_maps_execution_or_admission",!/canonical_exists|physical_step_of_orbit/.test(s)&&Object.values(A.actions).every(v=>v===0)&&D.native.status==="NOT_RUN"&&D.native.new_acceptance_claim===false);
  return {schema:"p196-head11-bone-fourth-independent-source-result-v1",reviewer:"proof_inventory",subject:I.contract_pin,source:D.source,audit:D.audit,check_count:checks.length,checks_passed:checks.filter(x=>x.pass).length,all_checks_pass:checks.every(x=>x.pass),checks,scalar_scope:"Bounded independent checks of the three local Nat lemmas; no prefix, word, orbit or native census.",source_corrections:[],audit_corrections:[],native:"NOT_RUN",actions:{native_runs:0,original_endpoint_reads:0,opaque_reads:0,ref_changes:0,accepted_recompiles:0,accepted_replays:0}};
})