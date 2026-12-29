function inspectG11Eleven(I,H) {
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 const B=k=>I.bodies[k].body,raw=B("raw"),actual=B("actual"),audit=B("actual_audit");
 function header(s,n){const st=s.indexOf("theorem "+n);if(st<0)throw Error("missing "+n);const a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(b<0)throw Error("proof");return s.slice(a,b);}
 function splitType(s){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]===":"&&d===0)return{params:s.slice(0,i).trimEnd(),result:s.slice(i+1)};}throw Error("separator");}
 function arity(s){const p=splitType(s).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0){const inner=p.slice(st,i),q=inner.indexOf(":");if(q<0)throw Error("binder");n+=inner.slice(0,q).trim().split(/\s+/).length;}}}return n;}
 function proof(s,n){const h=header(s,n),st=s.indexOf("theorem "+n)+("theorem "+n).length+h.length+" := by\n".length;const rest=s.slice(st),e=rest.search(/\n(?:private theorem |theorem |#print axioms|end )/);return e<0?rest:rest.slice(0,e);}
 function examples(s){const out=[];for(const m of s.matchAll(/^example/gm)){const a=m.index+7,b=s.indexOf(" := by\n",a);if(b<0)throw Error("example");out.push(s.slice(a,b));}return out;}

 ck("all_exact_input_hashes",Object.values(I.bodies).every(x=>{const h=H(x.body);return h.git_blob===x.identity.git_blob&&h.sha256===x.identity.sha256&&h.bytes===x.identity.bytes;}),"Every whole UTF-8 input.");
 for(const h of I.raw_headers){
  ck("raw_full_header_"+h.name,header(raw,h.name)===h.header&&arity(h.header)===h.count,{observed:arity(h.header),expected:h.count});
  ck("raw_full_audit_"+h.name,B("raw_audit").includes("example"+h.header+" := by\n  exact "+h.name+" "+h.args),"Entire imported expected type and argument sequence.");
  ck("raw_public_solver_zero_"+h.name,!/\bomega\b/.test(proof(raw,h.name)),"Scoped private arithmetic only.");
 }
 const n="actual196000_terminal100_eleven_eleven_sixth",ah=header(actual,n),at=splitType(ah),ph=splitType(header(B("parent_actual"),"actual196000_terminal100_eleven_three_excluded"));
 ck("original23_inputs_literal",arity(ah)===23&&at.params===I.parameters23&&ph.params===I.parameters23,"Original order, names, ages, maps and hpal.");
 ck("whole_named_parent_literal",ph.result.trim()===I.old_result&&at.result==="\n    ("+I.old_result+") ∧\n    "+I.new_conclusion,{parent_characters:I.old_result.length});
 const pa=examples(B("parent_audit")),aa=examples(audit);
 ck("whole_expanded_parent_literal",pa.length===2&&splitType(pa[1]).result.trim()===I.old_expanded_result,{parent_characters:I.old_expanded_result.length});
 ck("actual_named_audit_literal",aa.length===2&&aa[0]===ah,"Full named original23 type.");
 ck("actual_expanded_audit_literal",aa[1]===I.actual_expanded_header&&I.actual_expanded_header===I.parameters23+" :\n    ("+I.old_expanded_result+") ∧\n    "+I.expanded_new_conclusion,"Full expanded original23 type.");
 ck("same_whole_named_witness",B("strongest").includes(I.old_strongest_witness)&&I.new_conclusion.includes("("+I.old_strongest_body+") ∧"),{witness_characters:I.old_strongest_body.length});
 ck("same_whole_expanded_witness",B("strongest_audit").includes(I.old_expanded_strongest_witness)&&I.expanded_new_conclusion.includes("("+I.old_expanded_strongest_body+") ∧"),{witness_characters:I.old_expanded_strongest_body.length});
 const ap=proof(actual,n);
 ck("one_original_tuple_selected",ap.includes("obtain ⟨a, K, e, J, b, H, hAll⟩ := hStrongest.2")&&ap.includes("refine ⟨hOld, a, K, e, J, b, H, hAll, ?_⟩"),"The appended witness is the existing tuple.");
 ck("same_original_canonical_S_Q",ap.includes("hWitness.1.1")&&ap.includes("(canonical_admissible _ _ _ hSCan) (canonical_admissible _ _ _ hQCan)"),"Original T-8/T-7 rows.");
 ck("no_new_actual_premise",at.params===I.parameters23&&ap.includes("intro hEleven hG4"),"G3/G4 conditions are output implications.");
 ck("actual_public_solver_zero",!/\bomega\b/.test(ap),"No broad actual-context solver.");

 ck("existing_terminal_contradiction_reused",raw.includes("savedElevenTwoTerminal[terminal_two_contradiction]\n      17")&&raw.includes("savedElevenTwoTerminal[terminal_two_contradiction]\n      18")&&!raw.includes("private theorem terminal_two_contradiction"),"Exact existing helper at closed17/18 specializations.");
 ck("terminal_private_supplier_exists",B("terminal_two_supplier").includes("private theorem terminal_two_contradiction")&&B("terminal_two_supplier").includes("(hE : e = g % 10 + 3)"),"Complete exact supplier included.");
 ck("existing_thirteen_inverse_reused",raw.includes("savedThirteenAncestor[thirteen_ancestor_ports]")&&!raw.includes("private theorem thirteen_ancestor_ports"),"No copied inverse.");
 ck("thirteen_private_supplier_contract",B("upper_thirteen_supplier").includes("private theorem thirteen_ancestor_ports")&&B("upper_thirteen_supplier").includes("q = 9 ∧ y = 1 ∧ low = 0"),"Existing exact private declaration.");
 ck("terminal_two_G_alternatives",raw.includes("(g 5 = 7 ∧ carry g (N - 5) = 0 ∧ carry g 6 = 0)")&&raw.includes("(g 5 = 16 ∧ carry g (N - 5) = 1 ∧ carry g 6 = 1)"),"Both G reflected branches retained.");
 ck("terminal_width_shift_exact",raw.includes("carry e (N - 5) = 1 ∧ carry b (N - 5) = 1")&&raw.includes("N + 1 - 5 = N - 4"),"E/B widthN+1; reflected sixth portN-5.");
 ck("terminal_whole_parent_retained",I.raw_headers[0].header.includes("ElevenGlobalFifthResult g d N ∧ ElevenElevenTerminalSixth g N")&&raw.includes("have hSaved := hOld"),"Entire supplied terminal predicate first.");
 ck("physical_whole_parent_retained",I.raw_headers[1].header.includes("TenElevenFifthResult u L 11 11 ∧")&&raw.includes("exact ⟨hSaved, hU4, hV4, hR4, hBackU5, hBackV5, hBackR5, hSixth⟩"),"Entire old fifth result.");
 ck("matched_upstream_seven",raw.includes("(g5 = 7 ∧ u 5 = 5 ∧ v 5 = 11 ∧ r 5 = 3 ∧\n    carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0)"),"Exact010 ports.");
 ck("matched_upstream_sixteen",raw.includes("(g5 = 16 ∧ u 5 = 6 ∧ v 5 = 13 ∧ r 5 = 7 ∧\n    carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 1)"),"Exact011 ports.");
 ck("ancestor_whole_history_retained",raw.includes("AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K ∧")&&raw.includes("exact ⟨hSavedHistory, hSavedPorts, hS4, hQ4, hS5,"),"Both old ancestor contracts retained.");
 ck("matched_original_S_Q_ports",raw.includes("(u 5 = 5 ∧ q 5 = 15 ∧ carry s (J - 6) = 0)")&&raw.includes("(u 5 = 6 ∧ q 5 = 16 ∧ carry s (J - 6) = 1)")&&raw.includes("s 4 = 14 ∧ q 4 = 9 ∧ s 5 = 7"),"Same S/Q/U tuple and both alternatives.");

 ck("same_active_U_to_G_map",ap.includes("hParents.1.2.1 5 h5W")&&ap.includes("change (iterPairs u L 3).2 5 = columnSum g W 5 at hm")&&ap.includes("[iterPairs, nextWidth, hcU0, hcV0, hcR0, if_true]"),"Original whole map and all three nongrowth modes.");
 ck("same_G5_transfer",ap.includes("hMapG5.trans hSeven.1")&&ap.includes("hMapG5.trans hSixteen.1")&&ap.includes("rw [← hMapG5]\n    exact hSixth"),"One supplied G row throughout.");
 ck("derived_widths_only",ap.includes("hK6 : 6 ≤ K := Nat.le_trans")&&ap.includes("hL6 : 6 ≤ L := Nat.le_trans")&&ap.includes("hW6 : 6 ≤ W := by simpa only [hWL] using hL6"),"Existing guarded K>=9,L>=10 and W=L.");
 ck("full_new_definition_expansions",Object.values(I.expanded_new_definitions).every(x=>I.expanded_new_conclusion.includes(x)),"Terminal, U/V/R, ancestor and retained fifth definitions.");
 ck("all_source_proof_holes_absent",["raw","actual","raw_audit","actual_audit"].every(k=>!/(?:^|\n)\s*(?:axiom |admit\b)|\bsorry\b/.test(B(k))),"No sorry/admit or new axiom declaration.");
 ck("exact_public_endpoint_counts",(raw.match(/^theorem /gm)||[]).length===3&&(actual.match(/^theorem /gm)||[]).length===1,"Four endpoints across two modules.");
 ck("native_counters_zero",I.child_native_calls===0&&I.lean_parser_calls===0&&I.accepted_rebuilds===0&&I.accepted_replays===0&&I.ref_mutations===0,"Source/API only.");
 return {schema:"p196.native-route.g11-eleven-sixth-first-comparison.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_COMPARISON_ONLY":"FAIL",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,inputs_identity:H(JSON.stringify(I,null,2)+"\n"),child_native_calls:0,lean_parser_calls:0,finite_enumeration:0};
}
