function verifyOriginal88SixthOne(input) {
  const results=[],check=(name,ok)=>results.push({name,passed:!!ok});
  const eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b));
  const U=new Function(input.byte_utility.raw+";return P196RawDataBytes;")();
  const P=new Function(input.parser.raw+";return {declaration,parseExpression,flattenRight,maskComments};")();
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  function identity(name,raw,pin){const a=id(raw);check(name+".git",a.computed_git_blob===(pin.git_blob||pin.computed_git_blob));check(name+".bytes",pin.bytes===undefined||a.bytes===pin.bytes);check(name+".sha",pin.sha256===undefined||a.sha256===pin.sha256);}
  function spine(x){if(x.kind==="∃")return[{kind:"witness",raw:x.binder},...spine(x.body)];if(x.kind==="∧")return[{kind:"fact",raw:x.left.raw},...spine(x.right)];return[{kind:"fact",raw:x.raw}];}
  const fs=input.files,source=fs.source.content,audit=fs.audit.content;
  const types=JSON.parse(fs.types.content),api=JSON.parse(fs.api.content),closure=JSON.parse(fs.closure.content),contract=JSON.parse(fs.contract.content);
  const n="original88_retained_donor_sixth_parameter_one_of_first_bit_zero",pn="original88_retained_donor_sixth_departure_of_first_bit_zero";
  const d=P.declaration(source,n),p=P.declaration(input.parent.source.content,pn);
  const ex=P.declaration(audit.replace(/^example(?=\s)/m,"theorem imported_example"),"imported_example");
  check("schema",input.schema==="p196-original88-sixth-one-author-input-v1");
  check("artifact_count7",Object.keys(fs).length===7);
  for(const[role,file]of Object.entries(fs))identity("artifact."+role,file.content,file);
  identity("parser",input.parser.raw,input.parser);identity("utility",input.byte_utility.raw,input.byte_utility);
  check("source_balanced_comments",typeof P.maskComments(source)==="string");
  check("audit_balanced_comments",typeof P.maskComments(audit)==="string");
  check("full18",d.arguments.length===18);
  eq("caller_literal",d.arguments,p.arguments);
  for(let i=0;i<18;i++)eq("caller."+i,d.arguments[i],p.arguments[i]);
  check("caller_free_u",d.arguments.some(x=>x.name==="u17c"&&x.type==="Nat"));
  check("caller_no_T110",!d.arguments.some(x=>/110/.test(x.type)));
  check("caller_no_forward_guard",!d.arguments.some(x=>["hr","hr2","hrHigh3"].includes(x.name)));
  check("types_header",types.full_header===d.header);
  check("types_result",types.full_result===d.result);
  eq("types_args",types.arguments,d.arguments);
  check("types_parent_header",types.parent_full_header===p.header);
  check("audit_header",ex.header.replace(/^theorem imported_example/,"theorem "+n)===d.header);
  check("types_audit_header",types.imported_example_header===ex.header.replace(/^theorem imported_example/,"example"));
  check("audit_import",audit.startsWith("import "+types.module+"\n"));
  check("audit_application",ex.proof.includes("exact "+n+"\n    t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c\n    hK hRows he hPrefix hwOne"));
  for(const ns of ["DecimalDigits","FoldedDecimal","Lychrel196","SevenColumnProjection","P196Research82.Source35OriginalRowIdentification","ZeroGapTwoElevenIncomingClock","ZeroGapGrowingNineCorridorFirstDeparture"])
    check("audit_namespace."+ns,audit.includes(ns));
  const a=P.flattenRight(P.parseExpression(p.result).root,"∧"),b=P.flattenRight(P.parseExpression(d.result).root,"∧");
  check("outer15",a.length===15&&b.length===15);
  for(let i=0;i<14;i++)check("outer_literal."+i,a[i].raw===b[i].raw);
  check("guard_unchanged",a[14].kind==="→"&&b[14].kind==="→"&&a[14].left.raw==="u17c = 0"&&b[14].left.raw===a[14].left.raw);
  const sa=spine(a[14].right),sb=spine(b[14].right);
  check("spine99_to114",sa.length===99&&sb.length===114);
  for(let i=0;i<99;i++)eq("retained_spine."+i,sa[i],sb[i]);
  eq("types_old_spine",types.parent_guarded_spine,sa);eq("types_new_spine",types.guarded_spine,sb);
  check("retained_facts95",sa.filter(x=>x.kind==="fact").length===95);
  check("current_facts110",sb.filter(x=>x.kind==="fact").length===110);
  check("same_witness_groups",JSON.stringify(sa.filter(x=>x.kind==="witness"))===JSON.stringify(sb.filter(x=>x.kind==="witness")));
  const W="(((K-1)-1)-1)";
  const extra=[
    "carry (columnSum q "+W+") ("+W+"-6) = 0",
    "carry (columnSum p "+W+") ("+W+"-6) = 1",
    "carry (columnSum q "+W+") 6 = 0",
    "carry (columnSum p "+W+") 6 = 1",
    "8 ≤ columnSum q "+W+" 6",
    "columnSum q "+W+" 6 ≤ 9",
    "carry (columnSum q "+W+") 7 = 0",
    "columnSum p "+W+" 6 = 2 * columnSum q "+W+" 6 + carry (columnSum q "+W+") ("+W+"-7)",
    "16 ≤ columnSum p "+W+" 6",
    "columnSum p "+W+" 6 ≤ 18",
    "carry (columnSum p "+W+") 7 = 1",
    "columnSum d "+W+" 6 + 19 = 2 * columnSum p "+W+" 6 + carry (columnSum p "+W+") ("+W+"-7)",
    "13 ≤ columnSum d "+W+" 6",
    "carry (columnSum d "+W+") ("+W+"-6) = 1",
    "f13 = 1"
  ];
  eq("exact15_fields",types.new_physical_fields,extra);
  for(let i=0;i<15;i++)check("new_field."+i,sb[99+i].kind==="fact"&&sb[99+i].raw===extra[i]);
  const tail="i = 5 ∧ columnSum v V 5 = 18";
  check("only_result_append",d.result===p.result.replace(tail,tail+" ∧\n        "+extra.join(" ∧\n        ")));
  check("api_one_endpoint",api.endpoints.length===1);
  check("api_full_header",api.endpoints[0].full_header===d.header);
  check("api_full_result",api.endpoints[0].result===d.result);
  eq("api_full_args",api.endpoints[0].arguments,d.arguments);
  identity("api_source",source,api.source);identity("api_audit",audit,api.audit);
  check("api_parent_type",api.public_parent.full_header===p.header&&api.public_parent.explicit_arguments===18);
  check("api_parent_peer",api.public_parent.independent_peer==="c16c78ee40f49fff3c3af05daa799733dbdb1c38");
  check("api_no_new_helper",api.private_helpers.length===0);
  const imports=[...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  eq("single_parent_import",imports,["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthDeparture"]);
  eq("api_imports",api.imports,imports);
  check("single_public_theorem",[...P.maskComments(source).matchAll(/^theorem\s+/gm)].length===1);
  check("no_private_theorem",!/^private theorem /m.test(P.maskComments(source)));
  check("no_placeholder_or_unsupported_tactic",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra|norm_num)\b/.test(P.maskComments(source).replace(/^#print axioms.*$/gm,"")));
  check("no_resource_override",!/\b(?:maxRecDepth|maxHeartbeats|compiler\.extract_closed)\b/.test(P.maskComments(source)));
  check("axiom_print",source.includes("#print axioms "+n));
  check("parent_application_once",d.proof.split(pn).length-1===1);
  check("parent_application_full18",d.proof.includes(pn+"\n      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c\n      hK hRows he hPrefix hwOne"));
  check("same_guarded_selection",d.proof.includes("⟩ := hSixth huZero"));
  const newFinal=d.proof.match(/  exact ⟨d,[\s\S]*?exitFOne⟩\s*$/),oldFinal=p.proof.match(/  exact ⟨d,[\s\S]*?hOldestEighteen⟩\s*$/);
  check("complete_constructor_spans",!!newFinal&&!!oldFinal);
  let oldTerms=[],newTerms=[];
  if(newFinal&&oldFinal){
    const parse=s=>s.slice(s.indexOf("⟨")+1,s.lastIndexOf("⟩")).split(",").map(x=>x.trim());
    oldTerms=parse(oldFinal[0]);newTerms=parse(newFinal[0]);
    check("constructor107_to122",oldTerms.length===107&&newTerms.length===122);
    for(let i=0;i<107;i++)check("constructor_retained."+i,oldTerms[i]===newTerms[i]);
    eq("constructor_new15",newTerms.slice(107),["exitAlphaZero","exitBetaOne","exitQLow6","exitPLow6","exitQLower","exitQUpper","exitQLow7","exitPFormula","exitPLower","exitPUpper","exitPLow7","exitDFormula","exitDLower","exitDHigh6","exitFOne"]);
    check("constructor_old_selected_once",d.proof.includes("obtain ⟨"+oldTerms.join(", ")+"⟩ := hSixth huZero"));
  }
  const proofSnippets={
    roomW:"have exitWRoom : 6 < "+W+" := by omega",
    roomV:"have exitVRoom : 6 < dep_V := by omega",
    roomV5:"have exitVRoom5 : 5 < dep_V := by omega",
    profile_copy:"have exitProfileCopy := dep_hProfile",
    index_five:"rw [hFirstFive] at exitAlphaBound exitBetaBound exitGammaBound\n    exitQLow6 exitPValue exitDValue",
    alpha_normalization:"change carry (columnSum dep_q "+W+") ("+W+"-6) ≤ 1 at exitAlphaBound",
    beta_normalization:"change carry (columnSum dep_p "+W+") ("+W+"-6) ≤ 1 at exitBetaBound",
    gamma_normalization:"change carry (columnSum dep_v dep_V) (dep_V-6) ≤ 1 at exitGammaBound",
    qlow_normalization:"change carry (columnSum dep_q "+W+") 6 = 0 at exitQLow6",
    p5_bound:"have exitP5Upper := dep_hpa.2.2.1 5 (by omega)",
    p5_lower:"have exitP5Lower : 17 ≤ columnSum dep_p "+W+" 5 := by omega",
    p_low6:"change (columnSum dep_p "+W+" 5 + carry (columnSum dep_p "+W+") 5) / 10 = 1",
    alpha_zero:"have exitAlphaZero : carry (columnSum dep_q "+W+") ("+W+"-6) = 0 := by omega",
    beta_one:"have exitBetaOne : carry (columnSum dep_p "+W+") ("+W+"-6) = 1 := by omega",
    clock_same:"have exitClockCopy := dep_hclock",
    v_index:"have exitVIndex5 : dep_V-1-5 = dep_V-6 := by omega",
    delay_actual:"rw [exitVIndex5, hOldestEighteen] at exitDelay",
    delay_mod:"(18 + carry (columnSum dep_v dep_V) (dep_V-6)) % 10 at exitDelay",
    growing_same_join:"rw [dep_hvq 6 exitWRoom] at exitEmission",
    q6_lower:"have exitQLower : 8 ≤ columnSum dep_q "+W+" 6 := by omega",
    w_index:"have exitWIndex6 : "+W+"-1-6 = "+W+"-7 := by omega",
    q_backward:"rw [exitWIndex6, exitAlphaZero] at exitQBack",
    q6_upper:"have exitQUpper : columnSum dep_q "+W+" 6 ≤ 9 := by omega",
    q_low7:"change (columnSum dep_q "+W+" 6 + carry (columnSum dep_q "+W+") 6) / 10 = 0",
    q_p_same_join:"rw [dep_hqp 6 exitWRoom, exitQLow7, exitAlphaZero, exitQLow6] at exitQP",
    p6_lower:"have exitPLower : 16 ≤ columnSum dep_p "+W+" 6 := by omega",
    p6_upper:"dep_hpa.2.2.1 6 exitWRoom",
    p_low7:"change (columnSum dep_p "+W+" 6 + carry (columnSum dep_p "+W+") 6) / 10 = 1",
    p_d_same_join:"rw [dep_hpd 6 exitWRoom, exitPLow7, exitBetaOne, exitPLow6] at exitPD",
    d6_lower:"have exitDLower : 13 ≤ columnSum d "+W+" 6 := by omega",
    d_carry_bound:"carry_bounded (columnSum d "+W+") "+W+" hdAdm.2.2.1",
    d_backward:"rw [exitWIndex6] at exitDBack",
    d_high6_one:"have exitDHigh6 : carry (columnSum d "+W+") ("+W+"-6) = 1 := by omega",
    f13_one:"have exitFOne : f13 = 1 := by omega"
  };
  for(const[name,raw]of Object.entries(proofSnippets))check("proof."+name,d.proof.includes(raw));
  check("two_nongrowing_cell_calls",d.proof.split(":= next_column_no_overflow").length-1===2);
  check("three_backward_or_low_recurrence_calls",d.proof.split(":= (folded_carry_transition").length-1===2);
  const foundation=input.source_closure_bodies["P196.Foundations.LychrelDigitSums"];
  const expectedFI=["folded_carry_transition","carry_bounded","folded_delay_update","folded_emission_overflow","next_column_no_overflow"];
  eq("foundation_names",api.foundation_interfaces.map(x=>x.name),expectedFI);
  for(const row of api.foundation_interfaces){const got=P.declaration(foundation,row.name);check("foundation."+row.name+".header",got.header===row.full_header);check("foundation."+row.name+".arity",got.arguments.length===row.explicit_arguments);}
  for(const key of ["source","audit","types","api"])identity("parent."+key,input.parent[key].content,input.parent[key]);
  check("parent_e725",input.parent.source.git_blob==="e725e8b9a0f19376ba57db2c086706f04b4d803c");
  check("parent_peer428",input.parent.independent_index==="c16c78ee40f49fff3c3af05daa799733dbdb1c38"&&input.parent.independent_checks===428);
  check("parent_unchanged",input.parent.modified===false);
  const pool=input.source_closure_bodies;
  check("closure26",Object.keys(pool).length===26&&closure.nodes.length===26);
  check("closure_root",closure.root===types.module&&pool[types.module]===source);
  const edges=[];
  for(const node of closure.nodes){
    const raw=pool[node.module];check("closure.body."+node.module,typeof raw==="string");if(typeof raw!=="string")continue;
    identity("closure.identity."+node.module,raw,node);
    const im=[...raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);eq("closure.imports."+node.module,im,node.imports);
    for(const to of im.filter(x=>/^P196(?:\.|Research)/.test(x))){check("closure.exists."+node.module+"->"+to,typeof pool[to]==="string");edges.push({from:node.module,to});}
  }
  check("closure38",edges.length===38&&closure.project_edge_count===38);
  eq("closure.edges",edges,closure.edges);
  const order=closure.topological_order;check("closure.order_members",order.length===26&&new Set(order).size===26&&Object.keys(pool).every(x=>order.includes(x)));
  for(const e of edges)check("closure.order."+e.from+"->"+e.to,order.indexOf(e.to)<order.indexOf(e.from));
  check("closure_f2aad",closure.nodes.find(x=>x.module==="P196Research82.Source35OriginalRowIdentification").git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4");
  check("closure_no_babc",!closure.nodes.some(x=>x.git_blob==="babc3348d95c38e983c948a7913ece850b6a7bda"));
  const inv=input.complete_inverse;identity("inverse_whole",JSON.stringify(inv,null,2)+"\n",input.complete_inverse_identity);
  const pairs=[...inv.files,...inv.header_correspondences,inv.constructor_correspondence];check("inverse10_pairs",pairs.length===10);
  let stages=0;
  for(const pair of pairs){
    identity("inverse."+pair.label+".before",pair.before,pair.before_identity);identity("inverse."+pair.label+".after",pair.after,pair.after_identity);
    let s=pair.before,ok=true;for(const t of pair.stages){ok=ok&&t.offset===0&&s===t.before;s=t.after;stages++;}check("inverse."+pair.label+".forward",ok&&s===pair.after);
    for(const t of [...pair.stages].reverse()){ok=ok&&s===t.after;s=t.before;}check("inverse."+pair.label+".reverse",ok&&s===pair.before);
  }
  check("inverse11_stages",stages===11&&inv.counts.stages===11&&inv.counts.positions===11);
  for(const pair of inv.files)check("inverse.selected."+pair.role,pair.before===""&&pair.after===fs[pair.role].content);
  check("inverse.full18",inv.header_correspondences[0].before===p.header&&inv.header_correspondences[0].after===d.header);
  check("inverse.audit",inv.header_correspondences[1].after===types.imported_example_header);
  eq("inverse.old_constructor",inv.constructor_correspondence.old_terms,oldTerms);
  eq("inverse.new_constructor",inv.constructor_correspondence.new_terms,newTerms);
  check("inverse.no_source_edits",inv.existing_source_edits===false&&inv.source_corrections.length===0);
  check("contract.scope",contract.parent_preservation.old_guarded_constructor_terms===107&&contract.parent_preservation.new_guarded_constructor_terms===122&&contract.parent_preservation.new_physical_facts===15);
  check("contract.no_caller_premise",contract.caller_premises_added===0&&contract.guard.includes("u17c = 0"));
  check("contract.distinct_earlier_rows",contract.same_rows.original_five.includes("distinct from the earlier"));
  check("coordination9871",contract.coordination.root_announcement==="Serotine9871");
  for(const[k,v]of Object.entries(contract.boundaries))check("boundary."+k,v===false);
  for(const[k,v]of Object.entries(input.operations))check("operation."+k,v===false);
  check("runtime_null",contract.native_run===null&&contract.runtime_base===null&&contract.provider_carrier===null);
  check("manual_sections7",input.mathematical_read.length===7);
  check("symbolic_exact_mass",input.symbolic_ports.q_to_p_coefficients.join(",")==="2,1"&&input.symbolic_ports.p_to_d_coefficients.join(",")==="2,1,-19");
  check("symbolic_lower_bounds",2*input.symbolic_ports.q_lower===input.symbolic_ports.p_lower&&2*input.symbolic_ports.p_lower-19===input.symbolic_ports.d_lower);
  check("symbolic_parameter_one",input.symbolic_ports.physical_reflected_d_cut===1&&input.symbolic_ports.f13===1);
  const failed=results.filter(x=>!x.passed);
  return{status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",checks:results.length,failed,scope:{new_sources:1,public_endpoints:1,explicit_arguments:18,retained_witnesses:12,retained_facts:95,new_physical_facts:15,old_constructor_terms:107,new_constructor_terms:122,source_nodes:26,source_edges:38},inverse:{full_pairs:10,complete_creations:7,stages,positions:stages},native_executed:false,scalar_census:false,results};
}
