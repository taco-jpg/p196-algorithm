function verifyOriginal88NextCell(input) {
  const results=[],check=(name,ok)=>results.push({name,passed:!!ok});
  const eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b));
  const U=new Function(input.byte_utility.raw+";return P196RawDataBytes;")();
  const P=new Function(input.parser.raw+";return {declaration,parseExpression,flattenRight,maskComments};")();
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  function identity(name,raw,pin){const a=id(raw);check(name+".git",a.computed_git_blob===(pin.git_blob||pin.computed_git_blob));check(name+".bytes",pin.bytes===undefined||a.bytes===pin.bytes);check(name+".sha",pin.sha256===undefined||a.sha256===pin.sha256);}
  function spine(x){if(x.kind==="∃")return[{kind:"witness",raw:x.binder},...spine(x.body)];if(x.kind==="∧")return[{kind:"fact",raw:x.left.raw},...spine(x.right)];return[{kind:"fact",raw:x.raw}];}
  const fs=input.files,source=fs.source.content,audit=fs.audit.content;
  const types=JSON.parse(fs.types.content),api=JSON.parse(fs.api.content),closure=JSON.parse(fs.closure.content),contract=JSON.parse(fs.contract.content);

  const n="original88_retained_donor_next_cell_of_first_bit_zero",pn="original88_retained_donor_sixth_parameter_one_of_first_bit_zero";
  const extra=[
  "2 ≤ columnSum r16c ((K-1)-1) 6",
  "columnSum r16c ((K-1)-1) 6 ≤ 4",
  "carry (columnSum r16c ((K-1)-1)) 7 = 0",
  "columnSum q15c ((K-1)-1) 6 = 2 * columnSum r16c ((K-1)-1) 6 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7)",
  "columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) ≤ 9",
  "carry (columnSum q15c ((K-1)-1)) 7 = 0",
  "columnSum p14c ((K-1)-1) 6 = 2 * columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7)",
  "9 ≤ columnSum p14c ((K-1)-1) 6",
  "carry (columnSum d (((K-1)-1)-1)) 7 = 1",
  "columnSum a17c (((K-1)-1)-1) 6 + 19 = 2 * columnSum d (((K-1)-1)-1) 6 + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7)",
  "columnSum r16c ((K-1)-1) 6 = (columnSum a17c (((K-1)-1)-1) 6 + 1) % 10 + 1 + carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6)",
  "9 ≤ columnSum a17c (((K-1)-1)-1) 6",
  "columnSum a17c (((K-1)-1)-1) 6 ≤ 11",
  "carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1",
  "columnSum r16c ((K-1)-1) 6 + 7 = columnSum a17c (((K-1)-1)-1) 6",
  "carry (columnSum a17c (((K-1)-1)-1)) 7 = 1",
  "(columnSum d (((K-1)-1)-1) 6 = 14 ∨ columnSum d (((K-1)-1)-1) 6 = 15)",
  "columnSum q (((K-1)-1)-1) 6 = 8",
  "columnSum p (((K-1)-1)-1) 6 = columnSum d (((K-1)-1)-1) 6 + 2",
  "(columnSum p (((K-1)-1)-1) 6 = 16 ∨ columnSum p (((K-1)-1)-1) 6 = 17)",
  "carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = columnSum d (((K-1)-1)-1) 6 - 14",
  "carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 15 - columnSum d (((K-1)-1)-1) 6",
  "(columnSum d (((K-1)-1)-1) 6 = 15 → carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0)",
  "(columnSum a17c (((K-1)-1)-1) 6 = 9 → carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1)",
  "columnSum v V 6 = 9",
  "carry (columnSum v V) 6 = 1",
  "carry (columnSum v V) 7 = 1",
  "carry (columnSum v V) (V-6) = 0",
  "carry (columnSum v V) (V-7) = 0"
],extraNames=["cellRLower","cellRUpper","cellRLow7","cellSFormula","cellSRange","cellSLow7","cellTFormula","cellTLower","cellDLow7","cellAFormula","cellRFormula","cellALower","cellAUpper","cellAHigh6One","cellRA","cellALow7","cellDAlternatives","cellQEight","cellPNext","cellPAlternatives","cellQHigh7","cellPHigh7","cellD15High7Zero","cellA9High7One","cellVNine","cellVLow6","cellVLow7","cellVHigh6Zero","cellVHigh7Zero"];

  const d=P.declaration(source,n),p=P.declaration(input.parent.source.content,pn);
  const ex=P.declaration(audit.replace(/^example(?=\s)/m,"theorem imported_example"),"imported_example");
  check("schema",input.schema==="p196-original88-next-cell-author-input-v1");
  check("artifact_count7",Object.keys(fs).length===7);
  for(const[role,f]of Object.entries(fs))identity("artifact."+role,f.content,f);
  identity("parser",input.parser.raw,input.parser);identity("utility",input.byte_utility.raw,input.byte_utility);
  check("source_balanced_comments",typeof P.maskComments(source)==="string");check("audit_balanced_comments",typeof P.maskComments(audit)==="string");
  check("full18",d.arguments.length===18);eq("caller_literal",d.arguments,p.arguments);
  for(let i=0;i<18;i++)eq("caller."+i,d.arguments[i],p.arguments[i]);
  check("free_u17c",d.arguments.some(x=>x.name==="u17c"&&x.type==="Nat"));
  check("no_added_time_or_forward",!d.arguments.some(x=>/110/.test(x.type)||["hr","hr2","hrHigh3","hD6","hR6"].includes(x.name)));
  check("types_header",types.full_header===d.header);check("types_result",types.full_result===d.result);eq("types_arguments",types.arguments,d.arguments);
  check("types_parent_header",types.parent_full_header===p.header);
  check("audit_literal_header",ex.header.replace(/^theorem imported_example/,"theorem "+n)===d.header);
  check("types_imported_header",types.imported_example_header===ex.header.replace(/^theorem imported_example/,"example"));
  check("audit_import",audit.startsWith("import "+types.module+"\n"));
  check("audit_full18_application",ex.proof.includes("exact "+n+"\n    t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c\n    hK hRows he hPrefix hwOne"));
  for(const ns of ["DecimalDigits","FoldedDecimal","Lychrel196","SevenColumnProjection","P196Research82.Source35OriginalRowIdentification","ZeroGapTwoElevenIncomingClock","ZeroGapGrowingNineCorridorFirstDeparture"])check("audit_namespace."+ns,audit.includes(ns));
  const af=P.flattenRight(P.parseExpression(p.result).root,"∧"),bf=P.flattenRight(P.parseExpression(d.result).root,"∧");
  check("outer15",af.length===15&&bf.length===15);
  for(let i=0;i<14;i++)check("literal_outer."+i,af[i].raw===bf[i].raw);
  check("guard_unchanged",af[14].kind==="→"&&bf[14].kind==="→"&&af[14].left.raw==="u17c = 0"&&bf[14].left.raw===af[14].left.raw);
  const sa=spine(af[14].right),sb=spine(bf[14].right);
  check("spine114_to143",sa.length===114&&sb.length===143);
  for(let i=0;i<114;i++)eq("retained_spine."+i,sa[i],sb[i]);
  eq("types_parent_spine",types.parent_guarded_spine,sa);eq("types_current_spine",types.guarded_spine,sb);
  check("retained110_facts",sa.filter(x=>x.kind==="fact").length===110);check("current139_facts",sb.filter(x=>x.kind==="fact").length===139);
  eq("same_witness_groups",sa.filter(x=>x.kind==="witness"),sb.filter(x=>x.kind==="witness"));
  eq("exact29_fields",types.new_physical_fields,extra);
  for(let i=0;i<29;i++)check("new_field."+i,sb[114+i].kind==="fact"&&sb[114+i].raw===P.parseExpression(extra[i]).root.raw);
  check("only_result_append",d.result===p.result.slice(0,-3)+" ∧\n        "+extra.join(" ∧\n        ")+")))");
  check("api_one_endpoint",api.endpoints.length===1);check("api_full_header",api.endpoints[0].full_header===d.header);
  check("api_full_result",api.endpoints[0].result===d.result);eq("api_arguments",api.endpoints[0].arguments,d.arguments);
  identity("api_source",source,api.source);identity("api_audit",audit,api.audit);
  check("parent_interface",api.public_parent.full_header===p.header&&api.public_parent.explicit_arguments===18);
  check("parent_author740",api.public_parent.author_index==="d2795e22bbff337d520ab22c68f940fd03a88c98"&&api.public_parent.author_checks===740);
  check("no_invented_parent_peer",api.public_parent.independent_peer===null);
  check("no_private_helpers",api.private_helpers.length===0);
  const imports=[...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  eq("single_parent_import",imports,["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthOne"]);eq("api_imports",api.imports,imports);
  const masked=P.maskComments(source);
  check("single_public_theorem",[...masked.matchAll(/^theorem\s+/gm)].length===1);check("no_private_theorem",!/^private theorem /m.test(masked));
  check("no_placeholder_or_unsupported_tactic",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra|norm_num)\b/.test(masked.replace(/^#print axioms.*$/gm,"")));
  check("no_resource_override",!/\b(?:maxRecDepth|maxHeartbeats|compiler\.extract_closed)\b/.test(masked));
  check("axiom_print",source.includes("#print axioms "+n));
  check("one_parent_application",d.proof.split(pn).length-1===1);
  check("full_parent_application",d.proof.includes(pn+"\n      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c\n      hK hRows he hPrefix hwOne"));
  const ctor=pr=>pr.slice(pr.lastIndexOf("  exact ⟨d,"));
  const oldC=ctor(p.proof),newC=ctor(d.proof);
  const parseC=s=>s.slice(s.indexOf("⟨")+1,s.lastIndexOf("⟩")).split(",").map(x=>x.trim());
  const oldTerms=parseC(oldC),newTerms=parseC(newC);
  check("constructor122_to151",oldTerms.length===122&&newTerms.length===151);
  for(let i=0;i<122;i++)check("constructor_retained."+i,oldTerms[i]===newTerms[i]);
  eq("constructor_new29",newTerms.slice(122),extraNames);
  check("old_selected_once",d.proof.includes("obtain ⟨"+oldTerms.join(", ")+"⟩ := hSixthOne huZero"));

  const W="(((K-1)-1)-1)",L="((K-1)-1)";
  const c=(r,w,i)=>"columnSum "+r+" "+w+" "+i,lo=(r,w,i)=>"carry (columnSum "+r+" "+w+") "+i,hi=(r,w,i)=>"carry (columnSum "+r+" "+w+") ("+w+"-"+i+")";
  const localForm=s=>s.replace(/\b(p|q|v|V)\b/g,x=>({p:"dep_p",q:"dep_q",v:"dep_v",V:"dep_V"})[x]);
  const canonical=s=>P.parseExpression(s).root.raw.replace(/\s+/g," ").trim();
  for(let i=0;i<29;i++){
    const name=extraNames[i],expected=localForm(extra[i]);
    if(name==="cellVLow6"){check("typed_fact."+name,d.proof.includes("change "+expected+" at cellVLow6"));continue;}
    const marker="  have "+name+" : ",start=d.proof.indexOf(marker),end=start<0?-1:d.proof.indexOf(" := by",start);
    check("typed_fact."+name,start>=0&&end>start&&canonical(d.proof.slice(start+marker.length,end))===canonical(expected));
  }
  const snippets={
    roomL:"have cellLRoom : 6 < "+L+" := by omega",roomW:"have cellWRoom : 6 < "+W+" := by omega",roomV:"have cellVRoom : 6 < dep_V := by omega",
    indexL:"have cellLIndex6 : "+L+"-1-6 = "+L+"-7 := by omega",indexW:"have cellWIndex6 : "+W+"-1-6 = "+W+"-7 := by omega",indexW5:"have cellWIndex5 : "+W+"-1-5 = "+W+"-6 := by omega",
    indexV:"have cellVIndex6 : dep_V-1-6 = dep_V-7 := by omega",indexV5:"have cellVIndex5 : dep_V-1-5 = dep_V-6 := by omega",
    rows_copy:"have cellRowsCopy := hRowsOld",rows_original:"⟩ := cellRowsCopy",
    T_high6:"have cellTHigh6 : "+hi("p14c",L,6)+" = 1 := by omega",
    R_back:"rw [cellLIndex6, hAlphaZero] at cellRBack",S_back:"rw [cellLIndex6, hBetaZero] at cellSBack",T_back:"rw [cellLIndex6, cellTHigh6] at cellTBack",
    R_range:"have cellRRange : "+c("r16c",L,6)+" + "+hi("r16c",L,7)+" ≤ 9 := by omega",
    R_S_join:"rw [cellR16Columns 6 cellLRoom, cellRLow7, hAlphaZero, hr16Low6] at cellRS",
    S_T_join:"rw [cellQ15Columns 6 cellLRoom, cellSLow7, hBetaZero, hq15Low6] at cellST",
    D_A_join:"rw [hda 6 cellWRoom, cellDLow7, exitDHigh6, hdLow6] at cellDA",
    A5:"have cellA5Eleven : "+c("a17c",W,5)+" = 11 := by omega",
    A_delay:"rw [cellWIndex5, cellA5Eleven] at cellADelay",
    A_growing:"rw [cellA17Columns 6 cellLRoom, ha17Low6] at cellAEmission",
    A_back:"rw [cellWIndex6] at cellABack",
    A_upper18:"have cellAUpper18 := cellA17Adm.2.2.1 6 cellWRoom",
    conditional_D:"intro hD15\n    omega",conditional_A:"intro hA9\n    omega",
    profile_copy:"have cellProfileCopy := dep_hProfile",
    profile_cut:"rcases cellProfileCopy with ⟨_, _, _, _, _, cellVLow6, _, _, _, _, _⟩",
    profile_index:"rw [hFirstFive] at cellVLow6",
    clock_copy:"have cellClockCopy := dep_hclock",
    V_delay:"rw [cellVIndex5, hOldestEighteen] at cellVDelay",
    V_growing:"rw [dep_hvq 6 cellWRoom, cellVLow6] at cellVEmission",
    V_bound:"have cellVUpper := dep_hvAdm.2.2.1 6 cellVRoom",
    V_back:"rw [cellVIndex6, cellVHigh6Zero, cellVNine] at cellVBack",
    V_low7:"change ("+c("dep_v","dep_V",6)+" + "+lo("dep_v","dep_V",6)+") / 10 = 1"
  };
  for(const[name,raw]of Object.entries(snippets))check("proof."+name,d.proof.includes(raw));
  for(const[name,count]of [["canonical_admissible",4],["folded_carry_transition",5],["next_column_no_overflow",3],["folded_delay_update",2],["folded_emission_overflow",2],["carry_bounded",10]])
    check("calls."+name,d.proof.split(name).length-1===count);
  const locals=[...d.proof.matchAll(/^\s*have\s+([A-Za-z_][A-Za-z0-9_]*)/gm)].map(x=>x[1]);
  check("no_duplicate_have_names",new Set(locals).size===locals.length);
  const expectedFI=["canonical_admissible","folded_carry_transition","carry_bounded","folded_delay_update","folded_emission_overflow","next_column_no_overflow"];
  eq("foundation_names",api.foundation_interfaces.map(x=>x.name),expectedFI);
  const foundation=input.source_closure_bodies["P196.Foundations.LychrelDigitSums"];
  for(const row of api.foundation_interfaces){const got=P.declaration(foundation,row.name);check("foundation."+row.name+".header",got.header===row.full_header);check("foundation."+row.name+".arity",got.arguments.length===row.explicit_arguments);}
  for(const key of ["source","audit","types","api"])identity("parent."+key,input.parent[key].content,input.parent[key]);
  check("parent82091",input.parent.source.git_blob==="82091ca43fcf6ff6f4a08db3e18467c4bac57de7");check("parent740",input.parent.author_checks===740&&input.parent.independent_index===null);check("parent_unchanged",input.parent.modified===false);
  const pool=input.source_closure_bodies;check("closure27",Object.keys(pool).length===27&&closure.nodes.length===27);
  check("closure_root",closure.root===types.module&&pool[types.module]===source);
  const edges=[];
  for(const node of closure.nodes){
    const raw=pool[node.module];check("closure.body."+node.module,typeof raw==="string");if(typeof raw!=="string")continue;
    identity("closure.identity."+node.module,raw,node);
    const im=[...raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);eq("closure.imports."+node.module,im,node.imports);
    for(const to of im.filter(x=>/^P196(?:\.|Research)/.test(x))){check("closure.exists."+node.module+"->"+to,typeof pool[to]==="string");edges.push({from:node.module,to});}
  }
  check("closure39",edges.length===39&&closure.project_edge_count===39);eq("closure.edges",edges,closure.edges);
  const order=closure.topological_order;check("closure.order_members",order.length===27&&new Set(order).size===27&&Object.keys(pool).every(x=>order.includes(x)));
  for(const e of edges)check("closure.order."+e.from+"->"+e.to,order.indexOf(e.to)<order.indexOf(e.from));
  check("closure_f2aad",closure.nodes.find(x=>x.module==="P196Research82.Source35OriginalRowIdentification").git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4");
  check("closure_no_babc",!closure.nodes.some(x=>x.git_blob==="babc3348d95c38e983c948a7913ece850b6a7bda"));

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
  check("inverse12_stages",stages===12&&inv.counts.stages===12&&inv.counts.positions===12);
  for(const pair of inv.files)check("inverse.selected."+pair.role,pair.before===""&&pair.after===fs[pair.role].content);
  check("inverse.full18",inv.header_correspondences[0].before===p.header&&inv.header_correspondences[0].after===d.header);
  check("inverse.audit",inv.header_correspondences[1].after===types.imported_example_header);
  eq("inverse.old_constructor",inv.constructor_correspondence.old_terms,oldTerms);eq("inverse.new_constructor",inv.constructor_correspondence.new_terms,newTerms);
  check("inverse.no_source_proof_repair",inv.existing_source_edits===false&&inv.source_corrections.length===0);
  const sourcePair=inv.files.find(x=>x.role==="source"),early=sourcePair.stages[0].after,annotation=sourcePair.stages[1];
  identity("early_saved_source",early,inv.source_annotation_history.early_source);
  check("annotation_only_print",annotation.before===""&&annotation.after==="\n#print axioms "+n+"\n");
  const earlyDecl=P.declaration(early,n);check("annotation_preserves_header",earlyDecl.header===d.header);check("annotation_preserves_proof",earlyDecl.proof===d.proof);
  check("contract122_to151",contract.parent_preservation.old_guarded_constructor_terms===122&&contract.parent_preservation.new_guarded_constructor_terms===151&&contract.parent_preservation.new_physical_facts===29);
  check("contract_no_caller_change",contract.caller_premises_added===0&&contract.guard.includes("u17c = 0"));
  check("distinct_earlier_rows",contract.same_rows.original_five.includes("distinct from the earlier"));
  for(const[k,v]of Object.entries(contract.boundaries))check("boundary."+k,v===false);
  for(const[k,v]of Object.entries(input.operations))check("operation."+k,v===false);
  check("runtime_null",contract.native_run===null&&contract.runtime_base===null&&contract.provider_carrier===null);
  check("manual_eight_sections",input.mathematical_read.length===8);
  const sym=input.symbolic_ports;
  eq("symbolic_RS",sym.ordinary_RS,[2,1]);eq("symbolic_ST",sym.ordinary_ST,[2,1]);eq("symbolic_DA",sym.ordinary_DA,[2,1,-19]);
  eq("symbolic_QP",sym.ordinary_QP,[2,1]);eq("symbolic_PD",sym.ordinary_PD,[2,1,-19]);eq("symbolic_delayA",sym.growing_A_delay,[1,1]);eq("symbolic_delayV",sym.growing_V_delay,[8,1]);
  check("affine_P_relation",2*sym.earlier_Q-14===sym.derived_P_minus_D);
  check("affine_PD_constant",2*sym.derived_P_minus_D+15===19);
  check("affine_A_R",10-1-sym.growing_A_delay[0]-1===sym.derived_A_minus_R);
  check("oldest_modulus_location",sym.oldest_V+1===10);
  check("no_scalar_enumeration",sym.scalar_enumeration===false);
  const failed=results.filter(x=>!x.passed);
  return{status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",checks:results.length,failed,scope:{new_sources:1,public_endpoints:1,explicit_arguments:18,retained_witnesses:12,retained_facts:110,new_physical_facts:29,old_constructor_terms:122,new_constructor_terms:151,source_nodes:27,source_edges:39},inverse:{full_pairs:10,complete_creations:7,stages,positions:stages},native_executed:false,scalar_census:false,results};
}
