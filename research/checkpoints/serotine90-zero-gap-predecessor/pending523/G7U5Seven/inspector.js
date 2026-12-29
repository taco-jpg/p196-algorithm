function inspectSevenPacket(inputs,parts){
 const obs=[];const add=(name,pass,evidence)=>obs.push({name,pass:!!pass,evidence});
 const endpointSets=inputs.modules.map(m=>({module:m.module,declared:[...m.source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),expected:m.bindings.map(x=>x[0])}));
 add("exact_nine_public_endpoint_roster",endpointSets.every(x=>JSON.stringify(x.declared)===JSON.stringify(x.expected))&&endpointSets.reduce((n,x)=>n+x.declared.length,0)===9,endpointSets);
 for(const m of inputs.modules){
  let cursor=0;
  for(const [name,args]of m.bindings){
   const s=parts(m.source,"theorem "+name);
   const p=m.audit.indexOf("example",cursor);if(p<0)throw Error("Missing full example "+name);
   const a=parts(m.audit.slice(p),"example");
   let header=s.header;
   if(header.includes("SevenFourSeedState u g L"))header=header.replace("SevenFourSeedState u g L","("+inputs.seed_body+")");
   let result=s.result;
   if(m.kind==="actual"){
    result="("+inputs.parent_audit.result+") ∧\n    (columnSum g W 3 = 7 → columnSum p L 5 ≠ 7)";
   }
   add("full_imported_contract_"+name,header.trim()===a.header.trim()&&result.trim()===a.result.trim(),{inputs:args.split(" ").length,source_header_characters:s.header.length,audit_header_characters:a.header.length});
   add("exact_audit_application_"+name,m.audit.includes(name+" "+args)||m.audit.includes(name+"\n    "+args),{args});
   cursor=p+"example".length+a.statement.length;
  }
 }
 const sa=parts(inputs.actual_source,"theorem actual196000_terminal100_seven_seven_sixth_excluded");
 add("entire_original23_header_literal",sa.header===inputs.parent_source.header,{characters:sa.header.length});
 add("entire_U5_four_source_parent_retained",sa.result.includes("("+inputs.parent_source.result+")"),{characters:inputs.parent_source.result.length});
 add("entire_U5_four_expanded_parent_retained",inputs.actual_audit.includes("("+inputs.parent_audit.result+")"),{characters:inputs.parent_audit.result.length});
 add("only_new_actual_conclusion_U5_seven_exclusion",sa.result==="("+inputs.parent_source.result+") ∧\n    (columnSum g W 3 = 7 → columnSum p L 5 ≠ 7)",{new_actual_hypotheses:0});
 add("same_ancestor_witness_selected_once",inputs.actual_source.includes("obtain ⟨a, K, e, J, b, H, hSame, hCase⟩ := hSevenOriginal.2.2")&&inputs.actual_source.includes("hQ.1 hMapQ hQ.2.2.1 hQ4 hQLow5 hU5"),{original_witness:"hSevenOriginal.2.2"});
 add("original_all_low_D5_D6_transport",inputs.actual_source.includes("have hAllLow : ∀ i, i < Z → columnSum d Z i ≤ 9 := hOld.2.2.1")&&inputs.actual_source.includes("hMapD 5 h5Z")&&inputs.actual_source.includes("hMapD 6 h6Z"),{extra_D5_D6_inputs:false});
 add("same_Q_head_and_K7_boundary_explicit",inputs.physical_source.includes("(hQ0 : q 0 = 10)")&&inputs.physical_source.includes("have hKNotSeven : K ≠ 7")&&inputs.physical_source.includes("hq.2.2.2.1 6 h6K")&&inputs.physical_source.indexOf("have hK8 : 8 ≤ K")<inputs.physical_source.indexOf("folded_emission_overflow q K 7"),{boundary:"K=7 would reflect q6=9 into q0=10"});
 add("exact_original_G_start5_general_nine_call",inputs.physical_source.includes("growing_sixth_nine_output_reverse_one g e L (L + 1)")&&inputs.physical_source.includes("hHead hG5 hGLow6 hGBack6"),{source_width:"L",output_width:"L+1",start:5});
 add("seed_state_reused_without_redefinition",inputs.physical_source.includes("(hState : SevenFourSeedState u g L)")&&!inputs.physical_source.includes("def SevenFourSeedState"),{provider:"Earlier000SevenFourSixthPhysical"});
 add("old_terminal_scalar_reused",inputs.physical_source.includes("have hTerminalSeed := terminal_nine_seed_low")&&inputs.scalar_source.includes("terminal_nine_pair_high e b d x y"),{copied_generic_nine_recurrences:0});
 add("full_same_width_upper_map_preserved",inputs.actual_source.includes("hMapG : ∀ i, i < L → nextColumns r L i = rawG i")&&inputs.actual_source.includes("hUFlat hVFlat hRFlat hMapG"),{modes:["Uflat","Vflat","Rflat","Ggrow","Eflat","Bflat"]});
 add("actual_terminal_reverse5_used",inputs.actual_source.includes("hE4, hEBack5, hB4")&&inputs.actual_source.includes("hEBack5 hU5 hU6 hRaise hD5Raw hD6Raw"),{port:"carry E (L-4)=0"});
 add("all_original_endpoints_have_full_axiom_prints",inputs.modules.every(m=>m.bindings.every(([n])=>m.source.includes("#print axioms "+n)&&m.audit.includes("#print axioms "+m.module+"."+n))),{endpoints:9});
 add("no_admissions_new_axioms_or_tactic_shortcuts",inputs.modules.every(m=>!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(m.source.replace(/^#print axioms.*$/gm,""))&&!/\bby_contra\b/.test(m.source)),{source_files:3});
 return{schema:"p196.g7-seven-sixth.author-first.v1",status:obs.every(x=>x.pass)?"PASS":"HAS_FAILURE",passed:obs.filter(x=>x.pass).length,total:obs.length,observations:obs,execution:{data_only_observer_runs:1,lean_parser_invocations:0,native_compilations:0,official_replays:0,imported_audits:0,finite_enumerations:0}};
}
