function inspectTwo(inputs,parts){
 const obs=[],add=(name,pass,evidence)=>obs.push({name,pass:!!pass,evidence});
 for(const m of inputs.modules){
  const names=[...m.source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
  add("exact_endpoints_"+m.kind,JSON.stringify(names)===JSON.stringify(m.bindings.map(x=>x[0])),names);
  let cursor=0;
  for(const [name,args]of m.bindings){
   const s=parts(m.source,"theorem "+name),pos=m.audit.indexOf("example",cursor),a=parts(m.audit.slice(pos),"example");
   const result=m.kind==="actual"?"("+inputs.parent_audit.result+") ∧\n    (columnSum g W 3 = 7 → columnSum p L 5 = 5 ∨ columnSum p L 5 = 6)":s.result;
   add("full_contract_"+name,s.header.trim()===a.header.trim()&&result.trim()===a.result.trim(),{inputs:args.split(" ").length});
   add("exact_full_application_"+name,m.audit.includes(name+" "+args)||m.audit.includes(name+"\n    "+args),{args});
   cursor=pos+7+a.statement.length;
  }
 }
 const actual=parts(inputs.actual_source,"theorem actual196000_terminal100_seven_sixth_two_values");
 add("unchanged_original23_header",actual.header===inputs.parent_source.header,{characters:actual.header.length});
 add("entire_original_source_parent",actual.result.includes("("+inputs.parent_source.result+")"),{characters:inputs.parent_source.result.length});
 add("entire_expanded_audit_parent",inputs.actual_audit.includes("("+inputs.parent_audit.result+")"),{characters:inputs.parent_audit.result.length});
 add("only_appended_five_or_six",actual.result.trim()===("("+inputs.parent_source.result+") ∧\n    (columnSum g W 3 = 7 → columnSum p L 5 = 5 ∨ columnSum p L 5 = 6)").trim(),{new_actual_premises:0});
 add("prior_four_and_seven_theorems_consumed_directly",inputs.actual_source.includes("have hNotFour : u 5 ≠ 4 := hOld.1.2 hG7")&&inputs.actual_source.includes("have hNotSeven : u 5 ≠ 7 := hOld.2 hG7"),{no_prior_exclusion_reproof:true});
 add("same_U_V_R_row_arguments",inputs.actual_source.includes("physical_flat_sixth_four_candidates u L hu hL6\n    hUFlat hVFlat hULow5 hVLow5 hUBack5 hVBack5 hRBack5"),{source:"canonical U from original p,L"});
 add("L5_boundary_before_active5",inputs.actual_source.includes("have hLNotFive : L ≠ 5")&&inputs.actual_source.includes("hU4.symm.trans (hSym.trans hu0)")&&inputs.actual_source.indexOf("have hL6 : 6 ≤ L")<inputs.actual_source.indexOf("have hCandidates :="),{reflection:"U4=3 would equal U0=1 at L=5"});
 add("no_new_terminal_coordinate_assumption",!actual.header.includes("hD5")&&!actual.header.includes("hD6")&&!actual.header.includes("hD4"),{existing_hpal_retained:actual.header.includes("hpal : Palindrome")});
 add("raw_floor_equations_use_original_low_and_reverse_ports",inputs.raw_source.includes("hUReverse hVReverse hRReverse hUV hVR")&&inputs.raw_source.includes("hULow5, Nat.add_zero")&&inputs.raw_source.includes("hVLow5, Nat.add_zero"),{inner_ports:"L-6"});
 add("no_admissions_or_new_axioms",inputs.modules.every(m=>!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(m.source.replace(/^#print axioms.*$/gm,""))),{modules:2});
 add("all_print_axioms_exact",inputs.modules.every(m=>m.bindings.every(([n])=>m.source.includes("#print axioms "+n)&&m.audit.includes("#print axioms "+m.module+"."+n))),{endpoints:3});
 return{schema:"p196.g7-sixth-two-values.author-first.v1",status:obs.every(x=>x.pass)?"PASS":"FAILED",passed:obs.filter(x=>x.pass).length,total:obs.length,observations:obs,execution:{data_only_observer_runs:1,lean_parser_invocations:0,native_invocations:0,finite_enumerations:0}};
}
