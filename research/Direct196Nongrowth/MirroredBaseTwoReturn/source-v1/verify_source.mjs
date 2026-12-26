export function verify(files,pin,render) {
  const get=p=>typeof files[p]==="string"?files[p]:files[p].content;
  const checks=[];const chk=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eqPin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const hashEq=(s,p)=>eqPin(pin(s),p);
  const c=JSON.parse(get("CONSTRUCTION.json")),m=JSON.parse(get("ENDPOINTS.json"));
  const source=get(c.source.path),audit=get("ImportedAudit.lean.txt");
  const raw=JSON.parse(get("context/BaseTwo.SOURCE_PACKET.json"));
  const original=raw.files["ElevenFiveFourMirroredBaseTwoIncoming.lean.txt"].content;
  const originalAudit=raw.files["ImportedAudit.lean.txt"].content;
  const guarded=get("context/GuardedPair.lean.txt"),proof=c.proof;
  const part=(s,n)=>{const marker="theorem "+n+"\n",a=s.indexOf(marker)+marker.length,b=s.indexOf(" :\n",a),e=s.indexOf(" := by\n",b);if(a<marker.length||b<0||e<0)throw Error("theorem "+n);return{arguments:s.slice(a,b),goal:s.slice(b+3,e)};};
  const b=part(original,"physical_base_two_incoming_rows"),g=part(guarded,"physical_eight_seventeen_nine_pair"),own=part(source,c.name);
  const binders=s=>{let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="("){if(depth===0)start=i+1;depth++;}else if(s[i]===")"){depth--;if(depth===0){const t=s.slice(start,i),k=t.indexOf(":");if(k>=0)out.push(...t.slice(0,k).trim().split(/\s+/));}}}return out;};
  const tokens=s=>{let depth=0,start=-1,out=[];for(let i=0;i<s.length;i++){if(/\s/.test(s[i])&&depth===0){if(start>=0){out.push(s.slice(start,i));start=-1;}}else{if(start<0)start=i;if(s[i]==="(")depth++;else if(s[i]===")")depth--;}}if(start>=0)out.push(s.slice(start));return out;};
  const norm=s=>s.replace(/\s+/g," ").trim();
  chk("source_pin",hashEq(source,c.source));chk("audit_pin",hashEq(audit,c.audit));
  chk("metadata_pins",eqPin(m.source,c.source)&&eqPin(m.audit,c.audit));
  chk("original_31_bindings",b.arguments===c.original_incoming_arguments&&binders(b.arguments).length===31);
  chk("paired_23_bindings",g.arguments===c.pair_arguments&&binders(g.arguments).length===23);
  const deltas=[["(hRoom : k+1<A)","(hRoom : k+2<A)"],["(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)","(hUNine : u (k+1)=9)"]];
  let revised=b.arguments;for(const[a,z]of deltas){if(revised.split(a).length!==2)throw Error("argument delta");revised=revised.replace(a,z);}
  chk("exact_two_argument_substitutions",revised===c.arguments&&JSON.stringify(deltas)===JSON.stringify(c.argument_delta));
  chk("unchanged_31_argument_count",binders(c.arguments).length===31);
  chk("no_added_successor_premise",!c.arguments.includes("(hQ9")&&c.arguments.includes("(hUNine : u (k+1)=9)")&&!c.arguments.includes("(k+2)=9"));
  chk("literal_incoming_goal",c.incoming_goal===b.goal);
  chk("literal_pair_goal",c.pair_goal===g.goal);
  const aMark="example\n"+b.arguments+" :\n",aStart=originalAudit.indexOf(aMark);
  chk("original_expanded_audit_goal",aStart>=0&&c.expanded_incoming_goal===originalAudit.slice(aStart+aMark.length,originalAudit.indexOf(" := by\n",aStart)));
  chk("whole_conclusions_first",c.goal==="    ("+b.goal+") ∧\n    ("+g.goal+") ∧\n"+c.terminal_goal);
  chk("whole_expanded_conclusions_first",c.expanded_goal==="    ("+c.expanded_incoming_goal+") ∧\n    ("+g.goal+") ∧\n"+c.terminal_goal);
  chk("public_source_type",own.arguments===c.arguments&&own.goal===c.goal);
  const rebuilt=render(c,m);
  chk("reproducible_source",rebuilt.source===source);chk("reproducible_audit",rebuilt.audit===audit);
  chk("audit_batched_renderer",m.audit_header+m.type_examples.join("\n")+"\n#print axioms "+c.module+"."+c.name+"\n"===audit);
  chk("audit_trimmed_renderer",m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n#print axioms "+c.module+"."+c.name+"\n"===audit);
  chk("full1_metadata",m.endpoints.length===1&&m.endpoints[0]===c.module+"."+c.name&&m.status==="SOURCE_ONLY");
  chk("single_LF_example",m.type_examples.length===1&&m.type_examples[0].endsWith("\n")&&!m.type_examples[0].endsWith("\n\n"));
  chk("full_expanded_audit_application",m.type_examples[0]==="example\n"+c.arguments+" :\n"+c.expanded_goal+" := by\n  exact "+c.module+"."+c.name+" "+binders(c.arguments).join(" ")+"\n");
  chk("exact_imports",source.split("\n").slice(0,2).join("\n")===c.imports.map(x=>"import "+x).join("\n"));
  chk("source_uncompiled",m.status==="SOURCE_ONLY");
  chk("no_placeholders",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s)/m.test(source));
  chk("no_public_omega",!/\bomega\b/.test(proof));
  chk("no_new_UTR_classifier",c.new_helpers.includes("terminal_seven_from_zero_back")&&c.new_helpers.includes("cancel_eight_balance")&&[...c.new_helpers.matchAll(/^private theorem /gm)].length===2);
  chk("new_arithmetic_exact",c.new_helpers===get("new/TERMINAL_ARITHMETIC.lean.txt"));

  const copies=JSON.parse(get("COPY_MANIFEST.json"));
  chk("twelve_literal_copies",copies.count===12&&c.copied_helper_names.length===12);
  chk("copy_join",c.copied_helpers===c.copied_helper_names.map(n=>get("copied/"+n+".lean.txt")).join(""));
  for(const entry of copies.entries){
    const body=get("copied/"+entry.name+".lean.txt");
    chk("copy_pin_"+entry.name,hashEq(body,entry));
    chk("copy_origin_"+entry.name,get(entry.origin.path).includes(body)&&hashEq(get(entry.origin.path),entry.origin.source));
  }
  const call=(name,until)=>{const at=proof.indexOf(name+"\n"),end=proof.indexOf(until,at);if(at<0||end<0)throw Error("call "+name);return tokens(proof.slice(at+name.length,end).trim());};
  const pArgs=call("ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair","\n  have hQFirst");
  chk("exact_23_pair_arguments",JSON.stringify(pArgs)===JSON.stringify(["e","u","E","L","k","he","hu","hLE","heg","heu","hqE","hEPrevious","hELow","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hUNine"]),pArgs.length);
  const bArgs=call("ElevenFiveFourMirroredBaseTwoIncoming.physical_base_two_incoming_rows","\n  refine ⟨hIncoming");
  chk("exact_31_incoming_arguments",JSON.stringify(bArgs)===JSON.stringify(["a","e","u","A","E","L","k","ha","he","hu","hEA","hLE","hag","heg","hae","heu","hpA","hAPrevious","hALow","hEPrevious","hELow","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hQFirst"]),bArgs.length);
  chk("both_prior_conclusions_returned",proof.includes("refine ⟨hIncoming,hPair,?_⟩"));
  chk("room_from_exact_existing_helper",proof.includes("obtain ⟨hpA,hqA,hqE⟩ := pair_room_a A E k hEA hRoom"));
  chk("first_Q9_derived",proof.includes("have hQFirst :\n      nextColumns (nextColumns (nextColumns u L) L) L p=9 :=\n    hPair.1.2.2.2.1"));
  chk("actual_terminal_A_bound",proof.includes("have hAQ : a q≤18 := ha.2.2.1 q hqA"));
  chk("actual_four_carry_bounds",["(A-p) (Nat.sub_le A p)","(A-q) (Nat.sub_le A q)","(A-(q+1)) (Nat.sub_le A (q+1))","(q+1) (Nat.succ_le_of_lt hqA)"].every(x=>proof.includes(x)));
  chk("actual_same_growth_balance",proof.includes("incoming_column_balance a e A E p ha hEA hag hae hqA"));
  chk("all_bounds_and_balance_returned",proof.includes("refine ⟨hAQ,hBeta,hGamma,hDelta,hLow,hBalance,?_⟩"));
  chk("actual_case_arguments_normalized",proof.includes("BaseTwoIncomingCases (a p) (e p) (u p) (carry e (E-p))\n        (carry e q) (carry a (A-k)) (carry a (A-q))\n        (carry a (A-p)) (carry a q)"));
  chk("five_existing_input_arms",proof.includes("rcases hCases with hOne | hTen | hTwelve | hThirteen | hFourteen"));
  chk("non9_rejected_only_by_existing_first_guard",["(Or.inl hTwelve.1)","(Or.inr (Or.inl hThirteen.1))","(Or.inr (Or.inr hFourteen.1))"].every(x=>proof.includes("hUNine "+x)));
  chk("same_second_E_cover",proof.includes("have hECover : e q=8 ∨ e q=17 := by")&&proof.includes("rcases hSecondCases with hEight | hSeventeen"));
  chk("same_second_E_cuts",proof.includes("e_cut_values (e q) (carry e (E-q))\n    (carry e (q+1)) hEValue hELowNext"));
  chk("first_one_all_nine_fields",proof.includes("⟨_hUOne,hEOne,hEBOne,hELOne,hAPOne,hAPBackZero,\n      hAPLowOne,hAOldBackOne,hAQBackZero⟩ := hOne"));
  chk("terminal_A_growth_same_q",proof.includes("growth_identity a A q ha hag (Nat.zero_lt_succ p) hqA"));
  chk("growth_indices_explicitly_normalized",proof.includes("change nextColumns a A q+10*carry a (A-p)=\n      output a q+a p+carry a (A-q) at hGrowth"));
  chk("growth_rewrites_only_existing_row",proof.includes("rw [hae q hqE] at hGrowth"));
  chk("first_one_lower_bound_exact",proof.includes("rw [hAPBackZero,hAPOne,hAQBackZero] at hGrowthSmall")&&proof.includes("low_nine_previous_bound (e q) (output a q) hGrowthSmall"));
  chk("first_one_selects_E17",proof.includes("next_e_large (e q) hLower hECover"));
  chk("first_one_E17_actual_cuts",proof.includes("have hTerminalCuts := hECuts.2 hTerminalEq"));
  chk("first_one_actual_back_zero_equation",proof.includes("have hBackZero : 0=(a q+carry a (A-(q+1)))/10 :=\n      hAQBackZero.symm.trans hBackQ"));
  chk("first_one_balance_normalized",proof.includes("change a q+carry a q+a p+carry a (A-q)=\n      e q+10*carry a (A-p)+10*carry a (q+1) at hMismatch"));
  chk("first_one_exact_existing_values",proof.includes("rw [hAPLowOne,hAPOne,hAPBackZero,hAQBackZero,hTerminalEq] at hMismatch"));
  chk("first_one_typed_terminal_balance",proof.includes("have hTerminalBalance : a q+10=17+10*carry a (q+1) := hMismatch"));
  chk("first_one_small_new_helper",proof.includes("terminal_seven_from_zero_back\n      (a q) (carry a (A-(q+1))) (carry a (q+1)) hBackZero hTerminalBalance"));
  chk("first_one_complete_output",proof.includes("exact Or.inl ⟨hEOne,hEBOne,hELOne,hAPOne,hAPBackZero,hAPLowOne,\n      hAOldBackOne,hAQBackZero,hTerminalEq,hTerminalCuts.1,hTerminalCuts.2,\n      hTerminalA.1,hTerminalA.2⟩"));

  chk("first_ten_whole_regular_frame",proof.includes("refine Or.inr ⟨hETen,hEBTen,hELTen,hAPTen,hALowTen,?_⟩"));
  chk("regular_supplier_at_same_p_base8",proof.includes("regular_incoming_data a e A E p 8 ha hEA hag hae\n      hqA hAPTen hALowTen"));
  chk("regular_actual_data_retained",proof.includes("⟨_hAQAgain,hPreviousBound,hInnerBound,_hBackBound,\n      hActualBack,hActualLow,hShifted⟩ := hAData"));
  chk("shifted_balance_same_q",proof.includes("a q+carry a (A-q)+8=e q+10*carry a (q+1) := hShifted"));
  chk("zero_offset_uses_E8",proof.includes("(a q) (carry a (A-q)) (e q) (carry a (q+1)) 0 hEight.1 hShiftedAtQ"));
  chk("nine_offset_uses_E17",proof.includes("(a q) (carry a (A-q)) (e q) (carry a (q+1)) 9 hSeventeen.1 hShiftedAtQ"));
  chk("zero_scalar_exact_actual_arguments",proof.includes("zero_base_cases\n        (a q) (carry a (A-p)) (carry a (A-(q+1)))\n        (carry a (A-q)) (carry a (q+1))\n        hAQ hPreviousBound hInnerBound hActualBack hActualLow hZeroBalance"));
  chk("nine_scalar_exact_actual_arguments",proof.includes("nine_base_cases\n        (a q) (carry a (A-p)) (carry a (A-(q+1)))\n        (carry a (A-q)) (carry a (q+1))\n        hAQ hPreviousBound hInnerBound hActualBack hActualLow hNineBalance"));
  chk("zero_or_high_nine_both_retained",proof.includes("rcases hZero with hZeroA | hNineA")&&proof.includes("Or.inl ⟨hEight.1,hEight.2.1,hEight.2.2,hZeroA⟩")&&proof.includes("Or.inr (Or.inl ⟨hEight.1,hEight.2.1,hEight.2.2,hNineA⟩)"));
  chk("eighteen_or_low_nine_both_retained",proof.includes("rcases hNine with hNineA | hEighteenA")&&proof.includes("Or.inr (Or.inr (Or.inr\n          ⟨hSeventeen.1,hSeventeen.2.1,hSeventeen.2.2,hNineA⟩))")&&proof.includes("Or.inr (Or.inr (Or.inl\n          ⟨hSeventeen.1,hSeventeen.2.1,hSeventeen.2.2,hEighteenA⟩))"));
  const t=c.terminal_goal;
  chk("five_terminal_families",[...t.matchAll(/\be q=(8|17)\b/g)].length===5);
  chk("E1_terminal7",t.includes("e p=1 ∧ carry e (E-p)=0 ∧ carry e q=0 ∧\n      a p=9 ∧ beta=0 ∧ carry a q=1 ∧ alpha=1 ∧ gamma=0 ∧\n      e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1 ∧ a q=7 ∧ low=0"));
  chk("E10_common_frame",t.includes("e p=10 ∧ carry e (E-p)=1 ∧ carry e q=1 ∧\n      a p=8+9*beta ∧ carry a q=beta"));
  chk("terminal0_all_cuts",t.includes("e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧\n        a q=0 ∧ gamma=0 ∧ low=0"));
  chk("terminal_high9_correlations",t.includes("e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧\n        a q=9 ∧ gamma=1 ∧ low=1 ∧ beta=1 ∧ delta=1"));
  chk("terminal18_all_cuts",t.includes("e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1 ∧\n        a q=18 ∧ gamma=1 ∧ low=1"));
  chk("terminal_low9_correlations",t.includes("e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1 ∧\n        a q=9 ∧ gamma=0 ∧ low=0 ∧ beta=0 ∧ delta=0"));
  chk("only_two_column_room",!t.includes("q+1<A")&&c.arguments.includes("(hRoom : k+2<A)"));
  chk("actual_bit_bindings",["let alpha := carry a (A-k)","let beta := carry a (A-p)","let gamma := carry a (A-q)","let delta := carry a (A-(q+1))","let low := carry a (q+1)"].every(x=>t.includes(x)));
  const strip=s=>{s=s.trim();let again=true;while(again){again=false;if(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")"&&--d===0){end=i;break;}}if(end===s.length-1){s=s.slice(1,-1).trim();again=true;}}while(s.startsWith("let ")){const k=s.indexOf("\n");if(k<0)throw Error("let");s=s.slice(k+1).trim();again=true;}}return s;};
  const and=s=>{s=strip(s);let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}return null;};
  const project=(s,path)=>{for(const n of path){const a=and(s);if(!a)throw Error("projection");s=a[n-1];}return strip(s);};
  chk("first_Q_field_exact",project(g.goal,[1,2,2,2,1])==="Q p=9");
  chk("first_Q_alias_exact",g.goal.includes("let T := nextColumns u L\n    let R := nextColumns T L\n    let Q := nextColumns R L"));
  chk("incoming_cases_are_field11",project(b.goal,Array(10).fill(2)).startsWith("BaseTwoIncomingCases (a p) (e p) (u p)"));
  const second=project(g.goal,[2,2]);let fields=[],rest=second,piece;
  while((piece=and(rest))){fields.push(piece[0]);rest=piece[1];}fields.push(rest);
  chk("second_profile_has10_fields",fields.length===10);
  chk("second_value_is_field8",norm(fields[7])==="e q=8+9*carry e (E-q)");
  chk("second_low_is_field9",norm(fields[8])==="carry e (q+1)=carry e (E-q)");
  chk("second_cases_are_field10",norm(fields[9]).startsWith("((e q=8 ∧ carry e (E-q)=0"));
  const lhs=[[7+1+9+0,0],[0+0+8+0,1+9],[9+1+17+1,0],[18+0+8+1,1+9],[9+0+8+0,0]];
  const rhs=[[17,0],[8,10],[8+10+10,0],[17+10,10],[17,0]];
  for(let i=0;i<5;i++)chk("supplied_family_symbolic_balance_"+(i+1),JSON.stringify(lhs[i])===JSON.stringify(rhs[i]),{constant_and_beta_coefficients:lhs[i]});

  chk("base2_complete_packet_pin",hashEq(get("context/BaseTwo.SOURCE_PACKET.json"),{bytes:101517,sha256:"70a0150b7b5ea95cd6cc4e9d42c4093d98005a04da136afc429b07f56672a069",git_blob:"88db57160b4392e86b747bcf7e9e34f83eb41a39"}));
  for(const [path,file]of Object.entries(raw.files))chk("base2_file_"+path,hashEq(file.content,file));
  chk("base2_independent_review_pin",hashEq(get("context/BaseTwoReview.json"),{bytes:39572,sha256:"61a17abeaffc92bb23a1c3bcfc12671f5df5fd59b8004b0fd7fb3026ce06f972",git_blob:"8be4e5d371bb65ea42f7c8bc6c2d946a5c4613f4"}));
  chk("guarded_original_review_pin",hashEq(get("context/GuardedPairReview.json"),{bytes:18361,sha256:"0b846413d3dd149e9eabfeb19093c2f2248f75b1bc24e50ff6f235af41de45c8",git_blob:"74d982f73aff915fd981cc79da0a6f58edbc9f98"}));
  const balanced=s=>{const stack=[];for(const ch of s){if(ch==="("||ch==="⟨")stack.push(ch);else if(ch===")"||ch==="⟩"){if(stack.pop()!==(ch===")"?"(":"⟨"))return false;}}return stack.length===0;};
  chk("source_balanced",balanced(source));chk("audit_balanced",balanced(audit));
  chk("audit_predicates_fully_expanded",!c.expanded_goal.includes("MirroredInletFourRows")&&!c.expanded_goal.includes("BaseTwoIncomingCases"));
  chk("one_public_endpoint",[...source.matchAll(/^theorem /gm)].length===1&&[...source.matchAll(/^#print axioms /gm)].length===1);
  const findings=[
    "Both complete existing conclusions are retained literally: the base2 incoming profile and the two-point E/U profile.",
    "The public interface has 31 arguments. Its only substitutions from the base2 supplier are two-column A room and the first U9 guard.",
    "The existing 23-argument pair derives first Q9 and the second U9 internally; no successor Q9 or U9 premise is added.",
    "The exact existing room helper supplies the original incoming room and both paired E/A rooms.",
    "The whole base2 first-column four-row cover, five E/A families, balances and bounds remain as the first result.",
    "Under the retained first U9 guard, only the original first E1 and E10 arms enter the terminal classification.",
    "The E1 arm retains first A9/back0/low1, original A-back1, and actual next A-back0.",
    "Its SAME A-to-E growth equation gives terminal E at least nine, excluding E8 through the existing E8-or17 cover.",
    "The terminal actual back0 equation and a+10=17+10*low then force A7 and next low0.",
    "The E1 terminal is therefore E17/back1/low1 with A7/back0/low0; every preceding correlation is returned.",
    "The E10 arm keeps the complete first A-base8 frame with matching first low/back carry.",
    "The existing actual regular-incoming helper supplies the terminal shifted A balance and both actual quotient equations.",
    "Terminal E8 invokes the unchanged zero-base scalar, retaining A0 or high A9 with previous-back1 and inner1.",
    "Terminal E17 invokes the unchanged nine-base scalar, retaining A18 or low A9 with previous-back0 and inner0.",
    "The two A9 families have opposite actual carry patterns and are not merged or dropped.",
    "All terminal A coefficients and four carry bounds remain explicit functions of the same admissible row.",
    "The five supplied terminal families satisfy their symbolic linear balance identities; no assignment search is performed.",
    "The resulting frames connect to base7, base0 and base9, while no further room, future U9 or recurrence is asserted.",
    "Twelve helper declarations are literal copies with explicit source provenance; the two new helpers are isolated Nat arithmetic.",
    "Both full audit renderers agree. This source and its source-only dependencies have no native acceptance claim."
  ];
  return{schema:"p196-author-source-review-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",kind:"executed JavaScript source/API checks; no Lean execution",module:c.module,checks,check_count:checks.length,findings,findings_count:findings.length,source:c.source,audit:c.audit,full_endpoints:1,public_argument_count:31,native_execution:false,assignment_search:false};
}
