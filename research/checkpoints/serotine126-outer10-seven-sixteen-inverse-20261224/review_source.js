function reviewOuter10Inverse(input) {
 const {source,audit,header,module,foundation,apis}=input;
 const checks=[],add=(name,pass,detail)=>{checks.push({name,pass:Boolean(pass),detail});if(!pass)throw Error(name);};
 add("only_accepted_foundation_import",source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
 add("one_public_endpoint",(source.match(/^theorem /gm)||[]).length===1);
 add("public_type_matches_intended_contract",source.includes(header+" := by"));
 add("imported_type_is_fully_expanded",audit.includes(header.replace("theorem head_ten_seven_sixteen_inverse","example")));
 add("one_actual_axiom_query",(audit.match(/^#print axioms /gm)||[]).length===1&&audit.includes("#print axioms "+module+".head_ten_seven_sixteen_inverse"));
 add("no_custom_axioms_or_proof_holes",!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(source));
 add("no_unbounded_heartbeats",!/maxHeartbeats\s+0\b/.test(source+audit));
 add("no_width_premise",!/\(hL[^:]*:/.test(header)&&header.includes("(h0 : nextColumns q L 0 = 10)")&&header.includes("(h1 : nextColumns q L 1 = 7 ∨ nextColumns q L 1 = 16)"));
 add("width_three_conclusion",header.includes("3 ≤ L ∧"));
 add("same_q_in_all_carries",!/\b(?:exists|Exists|∃)\b/.test(header)&&!source.includes("Classical.choose"));
 add("nongrowth107_actual_cut_one",header.includes("carry q L = 0 ∧ q 0 = 5 ∧ q 1 = 3 ∧\n          carry q (L - 2) = 1 ∧ carry q (L - 1) = 0 ∧\n          nextWidth q L = L"));
 add("growth107_actual_cut_one",header.includes("carry q L = 1 ∧ q 0 = 9 ∧ q 1 = 17 ∧\n          carry q (L - 1) = 1 ∧ nextWidth q L = L + 1"));
 add("nongrowth1016_actual_zero_cuts",header.includes("nextColumns q L 1 = 16 ∧ carry q L = 0 ∧ q 0 = 5 ∧ q 1 = 8 ∧\n       carry q (L - 2) = 0 ∧ carry q (L - 1) = 0 ∧\n       nextWidth q L = L"));
 add("width_one_uses_original_center",source.includes("ha.2.2.2.2 0 (by omega) (by omega)"));
 add("width_two_uses_original_symmetry",source.includes("have hs := ha.2.2.2.1 0 ha.1")&&source.includes("have hsame : q 0 = q 1 := by simpa only [heq] using hs"));
 add("growth_delay_uses_original_API",source.includes("folded_delay_update q L 0 ha.1 ha.2.2.2.1"));
 add("growth_second_modulus_explicit",source.includes("have hem : nextColumns q L 1 = q 1 % 10"));
 add("complete_branches",source.includes("Or.inl ⟨hseven, Or.inl ⟨hc, hq0, hx, hb, hh, hw⟩⟩")&&source.includes("Or.inl ⟨hseven, Or.inr ⟨hc, hq0, hx, hh, hw⟩⟩")&&source.includes("Or.inr ⟨hsixteen, hc, hq0, hx, hb, hh, hw⟩"));
 for(const api of apis) add("exact_accepted_API_"+api.name,foundation.includes(api.signature??api.definition));
 const outer=[];
 for(let x=0;x<=18;x++) for(const b of [0,1]) {
   const overflow=Math.floor((x+b)/10);
   const low1=Math.floor(x/10);
   const out=overflow===0?(x%10+(x+b)%10):x%10+1;
   if(out===10) {
     outer.push({input0:x,highCut1:b,terminalCarry:overflow,lowCarry1:low1,output0:out});
     add("outer_solution_"+x+"_"+b,(overflow===0&&x===5&&b===0)||(overflow===1&&x===9&&b===1));
   }
 }
 add("outer_exact_two_patterns",outer.length===2);
 const second=[];
 for(const row of outer) for(let y=0;y<=18;y++) for(const c of [0,1]) {
   if(Math.floor((y+c)/10)!==row.highCut1)continue;
   const out=row.terminalCarry===0?(y+row.lowCarry1)%10+(y+c)%10:(y+row.lowCarry1)%10+(row.input0+row.highCut1)%10;
   if(out===7||out===16) {
     const record={input0:row.input0,input1:y,highCut2:c,highCut1:row.highCut1,terminalCarry:row.terminalCarry,output1:out};
     second.push(record);
     const ok=(out===7&&row.terminalCarry===0&&row.input0===5&&y===3&&c===1&&row.highCut1===0)||(out===7&&row.terminalCarry===1&&row.input0===9&&y===17&&row.highCut1===1)||(out===16&&row.terminalCarry===0&&row.input0===5&&y===8&&c===0&&row.highCut1===0);
     add("second_solution_"+row.input0+"_"+y+"_"+c,ok);
   }
 }
 add("exact_four_cut_records",second.length===4);
 const cases=[...new Set(second.map(r=>[r.output1,r.terminalCarry,r.input0,r.input1].join(",")))].sort();
 add("exact_three_necessary_branches",JSON.stringify(cases)===JSON.stringify(["16,0,5,8","7,0,5,3","7,1,9,17"].sort()));
 add("all_outer_solutions_conflict_with_width1_parity",outer.every(r=>r.input0%2===1));
 add("all_second_solutions_conflict_with_width2_symmetry",second.every(r=>r.input0!==r.input1));
 add("growth_never_second16",second.filter(r=>r.terminalCarry===1).every(r=>r.output1===7));
 return {status:"AUTHOR_SOURCE_CONTRACT_AND_LOCAL_ARITHMETIC_PASS_NATIVE_PENDING",checks_passed:checks.length,checks,outer_records:outer,second_records:second,necessary_branches:cases,scope:"Small one-edge carry-boundary arithmetic only; no old684-history enumeration, wholeword realization search, or Lean execution.",native_invocations:0};
}
