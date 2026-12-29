function inspect(I) {
 const checks=[];
 const ck=(name,pass,detail)=>checks.push({name,pass,detail});
 function part(body,needle){const st=body.indexOf(needle);if(st<0)throw Error("missing "+needle);let depth=0,c=-1;for(let i=st+needle.length;i<body.length;i++){const ch=body[i];if("([{".includes(ch))depth++;else if(")]}".includes(ch))depth--;else if(ch===":"&&depth===0){c=i;break;}}if(c<0)throw Error("colon");const e=body.indexOf(" := by",c);if(e<0)throw Error("proof");return{header:body.slice(st+needle.length,c),result:body.slice(c+1,e),statement:body.slice(st+needle.length,e)};}
 const norm=s=>s.replace(/\s+/g,"");
 function arity(h){let dep=0,st=-1,n=0;for(let i=0;i<h.length;i++){if(h[i]==="("){if(dep===0)st=i+1;dep++;}else if(h[i]===")"){dep--;if(dep===0){const b=h.slice(st,i),c=b.indexOf(":");if(c>=0)n+=b.slice(0,c).trim().split(/\s+/).length;}}}return n;}
 function expansion(s,kind){if(kind==="Raw")return s.replaceAll("TenElevenFifthResult u L 10 3","("+I.expansions.fullFifth+")").replaceAll("TenThreeSixthPorts u L","("+I.expansions.sixth+")");if(kind==="Ancestor")return s.replaceAll("AncestorHistory s q u J K L","("+I.expansions.history+")").replaceAll("TenElevenAncestorFifth s q u J K","("+I.expansions.ancestor+")");return s;}
 const expected={Raw:[13,18,17,6,10,9],Ancestor:[12,8,14],Terminal:[17,11,13]};
 for(const G of I.endpoint_groups){
  const kind=G.stem.replace("G10Three",""),src=I.bodies[kind+"Source"],aud=I.bodies[kind+"Audit"];
  const examples=[...aud.matchAll(/^example\b/gm)].map(m=>m.index);
  ck(kind+"_complete_example_count",examples.length===G.endpoints.length,examples.length);
  G.endpoints.forEach(([name,args],i)=>{
   const S=part(src,"theorem "+name),A=part(aud.slice(examples[i]),"example");
   ck(name+"_full_expanded_statement",norm(expansion(S.statement,kind))===norm(A.statement),"Every binder and complete conclusion compared.");
   ck(name+"_full_arity",arity(S.header)===expected[kind][i]&&arity(A.header)===expected[kind][i],{source:arity(S.header),audit:arity(A.header),expected:expected[kind][i]});
   ck(name+"_exact_audit_call",aud.includes("exact "+name+" "+args+"\n"),args);
  });
  ck(kind+"_all_axiom_queries",G.endpoints.every(([name])=>src.includes("#print axioms "+name+"\n")&&aud.includes("#print axioms "+name+"\n")),G.endpoints.map(x=>x[0]));
 }
 const actual=part(I.bodies.ActualSource,"theorem actual196000_terminal100_ten_three_excluded");
 const parent=part(I.suppliers.fifteenActual,"theorem actual196000_terminal100_ten_fifteen_excluded");
 const audit=part(I.bodies.ActualAudit,"example"),parentAudit=part(I.suppliers.fifteenActualAudit,"example");
 const end="(columnSum g W 3 = 10 → columnSum g W 4 ≠ 3)";
 ck("actual_original23_header_literal",actual.header===parent.header&&arity(actual.header)===23,"Original23, including original hpal.");
 ck("actual_audit_original23_header_literal",audit.header===actual.header&&arity(audit.header)===23,"No additional D4 or later-coordinate input.");
 ck("whole_latest_actual_parent_literal",actual.result==="("+parent.result+") ∧\n    "+end,parent.result.length);
 ck("whole_latest_expanded_audit_literal",audit.result==="("+parentAudit.result+") ∧\n    "+end,parentAudit.result.length);
 ck("actual_complete_audit_call",I.bodies.ActualAudit.includes("exact actual196000_terminal100_ten_three_excluded\n    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal"),"Complete original argument list.");
 ck("actual_same_final_witness",I.bodies.ActualSource.includes("obtain ⟨a, K, e, J, ancestorB, H, hSame, hGrow⟩ := hStrong.2")&&I.bodies.ActualSource.includes("hHistory hSelected.2.1 hJ7 hFifth.2.1 hU5 hSUpper"),"One original witness supplies both ancestor bounds.");
 ck("actual_G5_G6_original_map",I.bodies.ActualSource.includes("hPrevious.1.1.1.2.1 5 h5W")&&I.bodies.ActualSource.includes("hPrevious.1.1.1.2.1 6 h6W")&&I.bodies.ActualSource.includes("hMapG5.symm.trans hG5Raw"),"Original whole iterPairs map at5/6.");
 ck("actual_D4_from_prior_global_parent",I.bodies.ActualSource.includes("hLow4 : columnSum d Z 4 ≤ 9 := hBase.2.2.2.2.1")&&I.bodies.ActualSource.includes("hPrevious.2.1.2.2.1 4 h4Z"),"Inherited global low bound, original SAME D map.");
 ck("upper_reuses_existing_public_ancestor_bound",I.bodies.ActualSource.includes("have hUpper := physical_nine_ancestor_sixth_upper")&&I.suppliers.fourSeed.includes("theorem physical_nine_ancestor_sixth_upper"),"No repeated public ancestor-upper proof.");
 ck("ancestor_selector_reuses_exact_private_name",I.bodies.AncestorSource.includes("savedTenFourNineCases[nine_ancestor_cases]")&&I.bodies.AncestorSource.includes(String.fromCharCode(96)+"P196.Direct196Nongrowth.Earlier000TenFourthFourSeed")&&I.suppliers.fourSeed.includes("private theorem nine_ancestor_cases"),"Exact existing supplier, no duplicate five-way inverse.");
 ck("terminal_scalar_reuses_existing_generic_endpoint",I.bodies.TerminalSource.includes("exact ten_twelve_sixth_terminal_ports a x A e z b w ha hx hA hz hw hBackA")&&I.suppliers.twelveTerminal.includes("theorem ten_twelve_sixth_terminal_ports"),"Only the new emission conversion is proved.");
 ck("macro_import_explicit",I.bodies.AncestorSource.startsWith("import Lean\n")&&I.bodies.TerminalSource.startsWith("import Lean\n"),"Lean.mkPrivateNameCore explicitly available.");
 ck("actual_inner_Q_bit_retained",I.bodies.AncestorSource.includes("eighteen_delayed_lower (q 6) (carry q (K - 6)) (u 6)")&&!I.bodies.AncestorSource.includes("carry q (K - 6) = 0"),"No unjustified zero-inner-carry assertion.");
 ck("active_seventh_guards",I.bodies.RawSource.includes("(hL : 7 ≤ L)")&&I.bodies.AncestorSource.includes("(hJ : 7 ≤ J)")&&I.bodies.TerminalSource.includes("(hN : 7 ≤ N)"),"All new coordinate6/reflected7 equations guarded.");
 ck("selected_raw_corrections_present",I.bodies.RawSource.includes("exact hGZ.symm ▸ hz")&&!I.bodies.RawSource.includes("hu hcU0 hcV0 hP"),"Exact two pre-freeze construction corrections.");
 ck("no_admissions_or_axiom_declarations",Object.values(I.bodies).every(s=>!/\b(sorry|admit|axiom|unsafe)\b/.test(s)),"Source and full audit texts scanned.");
 return{schema:"p196.ten-three-original23-author-first.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY":"FAILED_SOURCE_OBSERVATION",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,native_calls:0,parser_calls:0,enumeration_calls:0};
}
