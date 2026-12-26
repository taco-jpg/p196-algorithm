function verifyOriginal88NextCellFourteen(input) {
  const results=[],check=(name,ok)=>results.push({name,passed:!!ok});
  const eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b));
  const U=new Function(input.byte_utility.raw+";return P196RawDataBytes;")();
  const P=new Function(input.parser.raw+";return {declaration,parseExpression,flattenRight,maskComments};")();
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  function identity(name,raw,pin){const a=id(raw);check(name+".git",a.computed_git_blob===(pin.git_blob||pin.computed_git_blob));check(name+".bytes",pin.bytes===undefined||a.bytes===pin.bytes);check(name+".sha",pin.sha256===undefined||a.sha256===pin.sha256);}
  function spine(x){if(x.kind==="∃")return[{kind:"witness",raw:x.binder},...spine(x.body)];if(x.kind==="∧")return[{kind:"fact",raw:x.left.raw},...spine(x.right)];return[{kind:"fact",raw:x.raw}];}
  const fs=input.files,source=fs.source.content,audit=fs.audit.content;
  const types=JSON.parse(fs.types.content),api=JSON.parse(fs.api.content),closure=JSON.parse(fs.closure.content),contract=JSON.parse(fs.contract.content);
  const n="original88_retained_donor_next_cell_fourteen_profile_of_first_bit_zero",pn="original88_retained_donor_next_cell_of_first_bit_zero";
  const extra=[
  "carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 15 - columnSum d (((K-1)-1)-1) 6",
  "columnSum a17c (((K-1)-1)-1) 6 + 4 = columnSum d (((K-1)-1)-1) 6",
  "columnSum r16c ((K-1)-1) 6 + 11 = columnSum d (((K-1)-1)-1) 6",
  "(columnSum a17c (((K-1)-1)-1) 6 = 10 ∨ columnSum a17c (((K-1)-1)-1) 6 = 11)",
  "(columnSum r16c ((K-1)-1) 6 = 3 ∨ columnSum r16c ((K-1)-1) 6 = 4)",
  "(columnSum d (((K-1)-1)-1) 6 = 14 →\n          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1 ∧\n          columnSum v V 7 = 9 ∧\n          columnSum q (((K-1)-1)-1) 7 = 9 ∧\n          carry (columnSum v V) (V-8) = 0 ∧\n          carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 0 ∧\n          carry (columnSum q (((K-1)-1)-1)) 8 = 0 ∧\n          columnSum p (((K-1)-1)-1) 7 = 18 ∧\n          carry (columnSum p (((K-1)-1)-1)) 8 = 1 ∧\n          columnSum d (((K-1)-1)-1) 7 = 17 + carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) ∧\n          17 ≤ columnSum d (((K-1)-1)-1) 7 ∧\n          columnSum d (((K-1)-1)-1) 7 ≤ 18 ∧\n          carry (columnSum d (((K-1)-1)-1)) 8 = 1 ∧\n          columnSum a17c (((K-1)-1)-1) 6 = 10 ∧\n          columnSum a17c (((K-1)-1)-1) 7 + 19 = 2 * columnSum d (((K-1)-1)-1) 7 + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8) ∧\n          columnSum a17c (((K-1)-1)-1) 7 = 15 + 2 * carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8) ∧\n          15 ≤ columnSum a17c (((K-1)-1)-1) 7 ∧\n          columnSum a17c (((K-1)-1)-1) 7 ≤ 18 ∧\n          carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1 ∧\n          columnSum r16c ((K-1)-1) 6 = 3 ∧\n          columnSum r16c ((K-1)-1) 7 + 8 = columnSum a17c (((K-1)-1)-1) 7 ∧\n          columnSum r16c ((K-1)-1) 7 = 7 + 2 * carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8) ∧\n          7 ≤ columnSum r16c ((K-1)-1) 7 ∧\n          columnSum r16c ((K-1)-1) 7 ≤ 10 ∧\n          carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) ≤ 1 ∧\n          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8) ≤ 1 ∧\n          carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-8) ≤ 1 ∧\n          (carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 0 → carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) = 0 ∧ carry (columnSum r16c ((K-1)-1)) 8 = 0) ∧\n          (carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 1 → carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 0 → carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) = carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-8) ∧ carry (columnSum r16c ((K-1)-1)) 8 = 0) ∧\n          (carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 1 → carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 1 → carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) = 1 ∧ carry (columnSum r16c ((K-1)-1)) 8 = 1))"
];
  const extraNames=["nextDHigh7Exact","nextA6Relation","nextR6Relation","nextA6Alternatives","nextR6Alternatives","nextFourteen"];
  const branchFields=[
  "carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1",
  "columnSum v V 7 = 9",
  "columnSum q (((K-1)-1)-1) 7 = 9",
  "carry (columnSum v V) (V-8) = 0",
  "carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 0",
  "carry (columnSum q (((K-1)-1)-1)) 8 = 0",
  "columnSum p (((K-1)-1)-1) 7 = 18",
  "carry (columnSum p (((K-1)-1)-1)) 8 = 1",
  "columnSum d (((K-1)-1)-1) 7 = 17 + carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8)",
  "17 ≤ columnSum d (((K-1)-1)-1) 7",
  "columnSum d (((K-1)-1)-1) 7 ≤ 18",
  "carry (columnSum d (((K-1)-1)-1)) 8 = 1",
  "columnSum a17c (((K-1)-1)-1) 6 = 10",
  "columnSum a17c (((K-1)-1)-1) 7 + 19 = 2 * columnSum d (((K-1)-1)-1) 7 + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8)",
  "columnSum a17c (((K-1)-1)-1) 7 = 15 + 2 * carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8)",
  "15 ≤ columnSum a17c (((K-1)-1)-1) 7",
  "columnSum a17c (((K-1)-1)-1) 7 ≤ 18",
  "carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1",
  "columnSum r16c ((K-1)-1) 6 = 3",
  "columnSum r16c ((K-1)-1) 7 + 8 = columnSum a17c (((K-1)-1)-1) 7",
  "columnSum r16c ((K-1)-1) 7 = 7 + 2 * carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8)",
  "7 ≤ columnSum r16c ((K-1)-1) 7",
  "columnSum r16c ((K-1)-1) 7 ≤ 10",
  "carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) ≤ 1",
  "carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8) ≤ 1",
  "carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-8) ≤ 1",
  "(carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 0 → carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) = 0 ∧ carry (columnSum r16c ((K-1)-1)) 8 = 0)",
  "(carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 1 → carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 0 → carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) = carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-8) ∧ carry (columnSum r16c ((K-1)-1)) 8 = 0)",
  "(carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 1 → carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-8) = 1 → carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) = 1 ∧ carry (columnSum r16c ((K-1)-1)) 8 = 1)"
];
  const branchNames=["nextDHigh7One","nextVNine","nextQNine","nextVHigh8Zero","nextQHigh8Zero","nextQLow8Zero","nextPEighteen","nextPLow8One","nextDFormula","nextDLower","nextDUpper","nextDLow8One","nextA6Ten","nextAFormula","nextAExact","nextALower","nextAUpper","nextAHigh7One","nextR6Three","nextRA","nextRExact","nextRLower","nextRUpper","nextPHigh8Bound","nextDHigh8Bound","nextRHigh8Bound","nextRAlphaZero","nextRAlphaOneDeltaZero","nextRAlphaOneDeltaOne"];

  const d=P.declaration(source,n),p=P.declaration(input.parent.source.content,pn);
  const ex=P.declaration(audit.replace(/^example(?=\s)/m,"theorem imported_example"),"imported_example");
  check("schema",input.schema==="p196-original88-next-cell-fourteen-author-input-v1");
  check("seven_complete_artifacts",Object.keys(fs).length===7);
  for(const[role,f]of Object.entries(fs))identity("artifact."+role,f.content,f);
  identity("parser",input.parser.raw,input.parser);identity("byte_utility",input.byte_utility.raw,input.byte_utility);
  check("source_balanced_comments",typeof P.maskComments(source)==="string");
  check("audit_balanced_comments",typeof P.maskComments(audit)==="string");
  eq("full18_caller_literal",d.arguments,p.arguments);
  check("full18",d.arguments.length===18);
  for(let i=0;i<18;i++)eq("caller."+i,d.arguments[i],p.arguments[i]);
  check("free_u17c",d.arguments.some(x=>x.name==="u17c"&&x.type==="Nat"));
  check("unchanged_width28",d.arguments.find(x=>x.name==="hK").type==="28 ≤ K");
  check("no_new_next_cell_caller",!d.arguments.some(x=>["hD6","hR6","hA6","hAlpha","hDelta","hGamma","hr","hT110"].includes(x.name)||/110/.test(x.type)));
  check("types_header_literal",types.full_header===d.header);
  check("types_result_literal",types.full_result===d.result);eq("types_arguments",types.arguments,d.arguments);
  check("types_parent_header_literal",types.parent_full_header===p.header);
  check("full_imported_header_literal",ex.header.replace(/^theorem imported_example/,"theorem "+n)===d.header);
  check("types_imported_header",types.imported_example_header===ex.header.replace(/^theorem imported_example/,"example"));
  check("audit_import",audit.startsWith("import "+types.module+"\n"));
  check("audit_exact_full18_application",ex.proof.includes("exact "+types.module+"."+n+"\n    t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne"));
  for(const ns of ["DecimalDigits","FoldedDecimal","Lychrel196","SevenColumnProjection","P196Research82.Source35OriginalRowIdentification","ZeroGapTwoElevenIncomingClock","ZeroGapGrowingNineCorridorFirstDeparture"])check("audit_namespace."+ns,audit.includes(ns));
  const a=P.flattenRight(P.parseExpression(p.result).root,"∧"),b=P.flattenRight(P.parseExpression(d.result).root,"∧");
  check("outer15",a.length===15&&b.length===15);
  for(let i=0;i<14;i++)check("retained_outer."+i,a[i].raw===b[i].raw);
  check("u0_guard_literal",a[14].kind==="→"&&b[14].kind==="→"&&a[14].left.raw==="u17c = 0"&&b[14].left.raw===a[14].left.raw);
  const sa=spine(a[14].right),sb=spine(b[14].right);
  check("spine143_to149",sa.length===143&&sb.length===149);
  for(let i=0;i<143;i++)eq("retained_spine."+i,sa[i],sb[i]);
  eq("types_parent_spine",types.parent_guarded_spine,sa);eq("types_current_spine",types.guarded_spine,sb);
  check("retained139_facts",sa.filter(x=>x.kind==="fact").length===139);
  check("current145_top_level_facts",sb.filter(x=>x.kind==="fact").length===145);
  eq("same_witness_groups",sa.filter(x=>x.kind==="witness"),sb.filter(x=>x.kind==="witness"));
  eq("types_new_six",types.new_physical_fields,extra);eq("types_conditional29",types.conditional_fourteen_fields,branchFields);
  for(let i=0;i<6;i++)check("new_top_level."+i,sb[143+i].kind==="fact"&&sb[143+i].raw===P.parseExpression(extra[i]).root.raw);
  const branch=P.parseExpression(sb[148].raw).root;
  check("conditional_exact_guard",branch.kind==="→"&&branch.left.raw==="columnSum d (((K-1)-1)-1) 6 = 14");
  const bf=P.flattenRight(branch.right,"∧");check("conditional29",bf.length===29);
  for(let i=0;i<29;i++)check("conditional_field."+i,bf[i].raw===P.parseExpression(branchFields[i]).root.raw);
  check("only_result_append",d.result===p.result.slice(0,-3)+" ∧\n        "+extra.join(" ∧\n        ")+")))");
  check("one_api_endpoint",api.endpoints.length===1);
  const ep=api.endpoints[0];check("api_full_header",ep.full_header===d.header);check("api_full_result",ep.result===d.result);
  eq("api_full_arguments",ep.arguments,d.arguments);check("api18",ep.explicit_arguments===18);
  identity("api_source",source,api.source);identity("api_audit",audit,api.audit);
  check("parent_interface",api.public_parent.full_header===p.header&&api.public_parent.explicit_arguments===18);
  check("parent_author840",api.public_parent.author_index==="d57b2732abd7972a49be81a4d9fa4be450256aa5"&&api.public_parent.author_checks===840);
  check("parent_peer_not_invented",api.public_parent.independent_peer===null&&api.public_parent.independent_status==="REVIEW_IN_PROGRESS_STRIP");
  check("no_private_helpers",api.private_helpers.length===0);
  const imports=[...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  eq("single_parent_import",imports,["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedNextCell"]);eq("api_imports",api.imports,imports);
  const masked=P.maskComments(source);
  check("single_public_theorem",[...masked.matchAll(/^theorem\s+/gm)].length===1);
  check("no_new_private_theorem",!/^private theorem /m.test(masked));
  check("ordinary_supported_proof",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra|norm_num)\b/.test(masked.replace(/^#print axioms.*$/gm,"")));
  check("no_resource_override",!/\b(?:maxRecDepth|maxHeartbeats|compiler\.extract_closed)\b/.test(masked));
  check("source_axiom_print",source.includes("#print axioms "+n));
  check("single_parent_application",d.proof.split(pn).length-1===1);
  check("literal_full18_parent_application",d.proof.includes(pn+"\n      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c\n      hK hRows he hPrefix hwOne"));
  const ctor=pr=>pr.slice(pr.lastIndexOf("  exact ⟨d,"));
  const parseC=s=>s.slice(s.indexOf("⟨")+1,s.lastIndexOf("⟩")).split(",").map(x=>x.trim());
  const oldC=ctor(p.proof),newC=ctor(d.proof),oldTerms=parseC(oldC),newTerms=parseC(newC);
  check("constructor151_to157",oldTerms.length===151&&newTerms.length===157);
  for(let i=0;i<151;i++)check("retained_constructor."+i,oldTerms[i]===newTerms[i]);
  eq("six_new_constructor_terms",newTerms.slice(151),extraNames);
  check("old_result_destructured_once",d.proof.includes("obtain ⟨"+oldTerms.join(", ")+"⟩ := hNextCell huZero"));
  check("conditional29_constructor",d.proof.includes("    exact ⟨"+branchNames.join(", ")+"⟩"));

  const W="(((K-1)-1)-1)",L="((K-1)-1)";
  const c=(r,w,i)=>"columnSum "+r+" "+w+" "+i,lo=(r,w,i)=>"carry (columnSum "+r+" "+w+") "+i,hi=(r,w,i)=>"carry (columnSum "+r+" "+w+") ("+w+"-"+i+")";
  const localForm=s=>s.replace(/\b(p|q|v|V)\b/g,x=>({p:"dep_p",q:"dep_q",v:"dep_v",V:"dep_V"})[x]);
  const canonical=s=>P.parseExpression(s).root.raw.replace(/\s+/g," ").trim();
  function typed(name,expected){
    const marker="have "+name+" :",start=d.proof.indexOf(marker),end=start<0?-1:d.proof.indexOf(" :=",start);
    check("typed_physical_fact."+name,start>=0&&end>start&&canonical(d.proof.slice(start+marker.length,end))===canonical(localForm(expected)));
  }
  for(let i=0;i<6;i++)typed(extraNames[i],extra[i]);
  for(let i=0;i<29;i++)typed(branchNames[i],branchFields[i]);
  const snippets={
    roomL:"have nextLRoom : 7 < "+L+" := by omega",
    roomW:"have nextWRoom : 7 < "+W+" := by omega",
    roomV:"have nextVRoom : 7 < dep_V := by omega",
    indexL:"have nextLIndex7 : "+L+"-1-7 = "+L+"-8 := by omega",
    indexW7:"have nextWIndex7 : "+W+"-1-7 = "+W+"-8 := by omega",
    indexW6:"have nextWIndex6 : "+W+"-1-6 = "+W+"-7 := by omega",
    indexV7:"have nextVIndex7 : dep_V-1-7 = dep_V-8 := by omega",
    indexV6:"have nextVIndex6 : dep_V-1-6 = dep_V-7 := by omega",
    rows_copied:"have nextRowsCopy := hRowsOld",
    clock_copied:"have nextClockCopy := dep_hclock",
    clock_physical:"rcases nextClockCopy with ⟨_, _, _, nextVG, nextQNG, _⟩",
    branch_guard:"intro nextD14",
    qHigh7:"have nextQHigh7Zero : "+hi("dep_q",W,7)+" = 0 := by omega",
    pHigh7:"have nextPHigh7One : "+hi("dep_p",W,7)+" = 1 := by omega",
    q_backward:"rw [nextWIndex7, nextQHigh7Zero] at nextQBack",
    q_upper9:"have nextQUpper : "+c("dep_q",W,7)+" ≤ 9 := by omega",
    v_actual_delay:"rw [nextVIndex6, cellVNine, cellVHigh7Zero] at nextVDelay",
    v_delay9:"change extended (columnSum dep_v dep_V) dep_V (dep_V-7) = 9 at nextVDelay",
    v_same_join:"rw [dep_hvq 7 nextWRoom, cellVLow7, nextVDelay] at nextVEmission",
    v_backward:"rw [nextVIndex7, cellVHigh7Zero, nextVNine] at nextVBack",
    q_low8:"change ("+c("dep_q",W,7)+" + "+lo("dep_q",W,7)+") / 10 = 0",
    q_p_join:"rw [dep_hqp 7 nextWRoom, nextQLow8Zero, nextQHigh7Zero, exitQLow7, nextQHigh8Zero] at nextQP",
    p_low8:"change ("+c("dep_p",W,7)+" + "+lo("dep_p",W,7)+") / 10 = 1",
    p_d_join:"rw [dep_hpd 7 nextWRoom, nextPLow8One, nextPHigh7One, exitPLow7] at nextPD",
    d_low8:"change ("+c("d",W,7)+" + "+lo("d",W,7)+") / 10 = 1",
    d_backward:"rw [nextWIndex7] at nextDBack",
    d_a_join:"rw [hda 7 nextWRoom, nextDLow8One, nextDHigh7One, cellDLow7] at nextDA",
    a_backward:"rw [nextWIndex7] at nextABack",
    a_delay:"rw [nextWIndex6, nextA6Ten, nextAHigh7One] at nextADelay",
    a_delay1:"change extended (columnSum a17c "+W+") "+W+" ("+W+"-7) = 1 at nextADelay",
    a_r_join:"rw [nextA17Columns 7 nextLRoom, cellALow7, nextADelay] at nextAEmission",
    r_backward:"rw [nextLIndex7] at nextRBack",
    r_low8_zero:"change ("+c("r16c",L,7)+" + "+lo("r16c",L,7)+") / 10 = 0",
    r_low8_one:"change ("+c("r16c",L,7)+" + "+lo("r16c",L,7)+") / 10 = 1",
    cases_copied:"have nextDCases := cellDAlternatives",
    cases_split:"rcases nextDCases with h14 | h15",
    use_branch14:"have hOne := (nextFourteen h14).1",
    use_parent15:"have hZero := cellD15High7Zero h15"
  };
  for(const[name,raw]of Object.entries(snippets))check("proof."+name,d.proof.includes(raw));
  check("parent_case_not_consumed",!d.proof.includes("rcases cellDAlternatives"));
  const parentRows=p.proof.slice(p.proof.indexOf("  have cellRowsCopy"),p.proof.indexOf("  have cellP14Adm"));
  const copiedRows=parentRows.replace(/\bcell/g,"next").replace(/\b_cell/g,"_next");
  check("exact38_donor_destructure",d.proof.includes(copiedRows));
  for(const[name,count]of [["canonical_admissible",2],["folded_carry_transition",5],["next_column_no_overflow",3],["folded_delay_update",2],["folded_emission_overflow",2],["carry_bounded",6]])
    check("public_calls."+name,d.proof.split(name).length-1===count);
  const locals=[...d.proof.matchAll(/^\s*have\s+([A-Za-z_][A-Za-z0-9_]*)/gm)].map(x=>x[1]);
  check("unique_have_names",new Set(locals).size===locals.length);
  const expectedFI=["canonical_admissible","folded_carry_transition","carry_bounded","folded_delay_update","folded_emission_overflow","next_column_no_overflow"];
  eq("foundation_names",api.foundation_interfaces.map(x=>x.name),expectedFI);
  const foundation=input.source_closure_bodies["P196.Foundations.LychrelDigitSums"];
  for(const row of api.foundation_interfaces){
    const got=P.declaration(foundation,row.name);
    check("foundation."+row.name+".header",got.header===row.full_header);
    check("foundation."+row.name+".arity",got.arguments.length===row.explicit_arguments);
  }
  for(const key of ["source","audit","types","api"])identity("parent."+key,input.parent[key].content,input.parent[key]);
  check("selected_parent_d1f140",input.parent.source.git_blob==="d1f140f1034e85047d3d9d053500c12c9b85b035");
  check("parent_author840_qualified",input.parent.author_checks===840&&input.parent.independent_index===null&&input.parent.independent_status==="REVIEW_IN_PROGRESS_STRIP");
  check("parent_unchanged",input.parent.modified===false);

  const pool=input.source_closure_bodies;check("closure28",Object.keys(pool).length===28&&closure.nodes.length===28);
  check("closure_root",closure.root===types.module&&pool[types.module]===source);
  const edges=[];
  for(const node of closure.nodes){
    const raw=pool[node.module];check("closure.body."+node.module,typeof raw==="string");if(typeof raw!=="string")continue;
    identity("closure.identity."+node.module,raw,node);
    const im=[...raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);eq("closure.imports."+node.module,im,node.imports);
    for(const to of im.filter(x=>/^P196(?:\.|Research)/.test(x))){check("closure.exists."+node.module+"->"+to,typeof pool[to]==="string");edges.push({from:node.module,to});}
  }
  check("closure40",edges.length===40&&closure.project_edge_count===40);eq("closure.edges",edges,closure.edges);
  const order=closure.topological_order;check("closure.order_members",order.length===28&&new Set(order).size===28&&Object.keys(pool).every(x=>order.includes(x)));
  for(const e of edges)check("closure.order."+e.from+"->"+e.to,order.indexOf(e.to)<order.indexOf(e.from));
  check("closure_f2aad",closure.nodes.find(x=>x.module==="P196Research82.Source35OriginalRowIdentification").git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4");
  check("closure_no_babc",!closure.nodes.some(x=>x.git_blob==="babc3348d95c38e983c948a7913ece850b6a7bda"));
  check("closure_parent_literal",pool[api.imports[0]]===input.parent.source.content);
  const inv=input.complete_inverse;identity("inverse_whole",JSON.stringify(inv,null,2)+"\n",input.complete_inverse_identity);
  const pairs=[...inv.files,...inv.header_correspondences,inv.constructor_correspondence];check("inverse10_pairs",pairs.length===10);
  let stages=0;
  for(const pair of pairs){
    identity("inverse."+pair.label+".before",pair.before,pair.before_identity);identity("inverse."+pair.label+".after",pair.after,pair.after_identity);
    let s=pair.before,ok=true;
    for(const t of pair.stages){ok=ok&&Number.isInteger(t.offset)&&t.offset>=0&&s.slice(t.offset,t.offset+t.before.length)===t.before;s=s.slice(0,t.offset)+t.after+s.slice(t.offset+t.before.length);stages++;}
    check("inverse."+pair.label+".forward",ok&&s===pair.after);
    for(const t of [...pair.stages].reverse()){ok=ok&&s.slice(t.offset,t.offset+t.after.length)===t.after;s=s.slice(0,t.offset)+t.before+s.slice(t.offset+t.after.length);}
    check("inverse."+pair.label+".reverse",ok&&s===pair.before);
  }
  check("inverse11_stages",stages===11&&inv.counts.stages===11&&inv.counts.positions===11);
  for(const pair of inv.files)check("inverse.selected."+pair.role,pair.before===""&&pair.after===fs[pair.role].content);
  check("inverse.full18",inv.header_correspondences[0].before===p.header&&inv.header_correspondences[0].after===d.header);
  check("inverse.audit",inv.header_correspondences[1].after===types.imported_example_header);
  check("inverse.full_constructor_before",inv.constructor_correspondence.before===oldC);
  check("inverse.full_constructor_after",inv.constructor_correspondence.after===newC);
  eq("inverse.old_constructor_names",inv.constructor_correspondence.old_terms,oldTerms);
  eq("inverse.new_constructor_names",inv.constructor_correspondence.new_terms,newTerms);
  check("inverse.no_source_repair",inv.existing_source_edits===false&&inv.source_corrections.length===0);

  check("contract151_to157",contract.parent_preservation.old_guarded_constructor_terms===151&&contract.parent_preservation.new_guarded_constructor_terms===157);
  check("contract5_plus_conditional29",contract.parent_preservation.new_top_level_facts===6&&contract.parent_preservation.unconditional_relations===5&&contract.parent_preservation.conditional_fourteen_fields===29);
  check("contract_no_caller_change",contract.caller_premises_added===0&&contract.guard.includes("u17c = 0"));
  check("distinct_earlier_rows",contract.same_rows.original_five.includes("distinct from the earlier"));
  for(const[k,v]of Object.entries(contract.boundaries))check("boundary."+k,v===false);
  for(const[k,v]of Object.entries(input.operations))check("operation."+k,v===false);
  check("runtime_null",contract.native_run===null&&contract.runtime_base===null&&contract.provider_carrier===null);
  check("manual_nine_sections",input.mathematical_read.length===9);
  const sym=input.symbolic_ports;
  eq("symbolic_D7",sym.d7_from_alpha,[17,1]);eq("symbolic_A7",sym.a7_from_alpha_delta,[15,2,1]);eq("symbolic_R7",sym.r7_from_alpha_delta,[7,2,1]);
  eq("symbolic_QP",sym.ordinary_qp7,[2,1]);eq("symbolic_PD",sym.ordinary_pd7,[2,1,-19]);eq("symbolic_DA",sym.ordinary_da7,[2,1,-19]);
  check("symbolic_V_delay9",sym.growing_v_delay===9);check("symbolic_A_delay1",sym.growing_a_delay===1);
  check("affine_QP18",2*sym.growing_v_delay===18);check("affine_PD17",2*18+1-20===sym.d7_from_alpha[0]);
  eq("affine_DA_vector",[2*sym.d7_from_alpha[0]-19,2*sym.d7_from_alpha[1],1],sym.a7_from_alpha_delta);
  eq("affine_AR_vector",[sym.a7_from_alpha_delta[0]-sym.r7_plus,...sym.a7_from_alpha_delta.slice(1)],sym.r7_from_alpha_delta);
  check("affine_A_R_offset",sym.r7_plus===9-sym.growing_a_delay);
  check("affine_A6_relation",2*14+1-19+sym.a6_plus===14);check("affine_R6_relation",10-7+sym.r6_plus===14);
  check("no_scalar_enumeration",sym.scalar_enumeration===false);
  check("prior_diagnostic_not_proof",contract.diagnostic_reference.role.includes("not rerun")&&contract.diagnostic_reference.role.includes("not a Lean proof"));
  const failed=results.filter(x=>!x.passed);
  return{status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",checks:results.length,failed,scope:{new_sources:1,public_endpoints:1,explicit_arguments:18,retained_witnesses:12,retained_facts:139,new_unconditional_facts:5,conditional_profile_fields:29,old_constructor_terms:151,new_constructor_terms:157,source_nodes:28,source_edges:40},inverse:{full_pairs:10,complete_creations:7,stages,positions:stages},native_executed:false,scalar_census:false,results};
}
