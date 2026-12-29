function inspectG11Two(I,H) {
 const checks=[], ck=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 const B=k=>I.bodies[k].body, raw=B("raw"), actual=B("actual");
 function header(s,n){const st=s.indexOf("theorem "+n);if(st<0)throw Error("missing "+n);const a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(b<0)throw Error("proof");return s.slice(a,b);}
 function splitType(s){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]===":"&&d===0)return{params:s.slice(0,i).trimEnd(),result:s.slice(i+1)};}throw Error("separator");}
 function arity(s){const p=splitType(s).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0){const inner=p.slice(st,i),q=inner.indexOf(":");if(q<0)throw Error("binder");n+=inner.slice(0,q).trim().split(/\s+/).length;}}}return n;}
 function proof(s,n){const h=header(s,n),st=s.indexOf("theorem "+n)+("theorem "+n).length+h.length+" := by\n".length;const rest=s.slice(st),e=rest.search(/\n(?:private theorem |theorem |#print axioms|end )/);return e<0?rest:rest.slice(0,e);}
 ck("all_exact_input_hashes",Object.values(I.bodies).every(x=>{const h=H(x.body);return h.git_blob===x.identity.git_blob&&h.sha256===x.identity.sha256&&h.bytes===x.identity.bytes;}),"Whole UTF-8 bodies reidentified.");
 for(const h of I.expected_raw_headers){
  ck("raw_header_"+h.name,header(raw,h.name)===h.header&&arity(h.header)===h.count,{arity:arity(h.header),expected:h.count});
  ck("raw_audit_"+h.name,B("raw_audit").includes("example"+h.header+" := by\n  exact "+h.name+" "+h.args),"Complete imported expected type and original argument order.");
 }
 const an="actual196000_terminal100_eleven_two_excluded", ah=header(actual,an), at=splitType(ah);
 ck("actual_full23_parameters",arity(ah)===23&&at.params===I.original23_parameters,"Exactly the prior23 parameters.");
 ck("entire_named_parent",at.result==="\n    ("+I.old_result+") ∧\n    "+I.new_conclusion,{old_characters:I.old_result.length});
 ck("entire_expanded_parent",I.expected_actual_expanded_header===I.original23_parameters+" :\n    ("+I.old_expanded_result+") ∧\n    "+I.new_conclusion,{old_characters:I.old_expanded_result.length});
 ck("actual_named_audit",B("actual_audit").includes("example"+ah+" := by\n"),"Complete23 named type.");
 ck("actual_expanded_audit",B("actual_audit").includes("example"+I.expected_actual_expanded_header+" := by\n"),"Complete23 expanded type.");
 ck("raw_solver_scope",I.expected_raw_headers.every(h=>!proof(raw,h.name).match(/\bomega\b|\bby_contra\b/)),"All raw public proofs solver0.");
 ck("actual_solver_scope",!proof(actual,an).match(/\bomega\b|\bby_contra\b/),"Actual public proof solver0.");
 ck("no_unjustified_terms",[raw,actual,B("raw_audit"),B("actual_audit")].every(s=>!s.match(/\b(sorry|admit)\b|^\s*axiom\s/m)),"No sorry/admit/axiom declaration.");
 ck("same_original_parent_call",actual.includes("T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3 hpal"),"Unmodified original argument sequence.");
 ck("same_strongest_witness",actual.includes("⟨a, K, e, J, b, H, hWitness, hIncoming⟩ := hOld.1.1.2")&&actual.includes("hWitness.2 hCase"),"No independently selected ancestor tuple.");
 ck("derived_widths",actual.includes("hK9 : 9 ≤ K := hWidths.2.2.1")&&actual.includes("hL10 : 10 ≤ L := hWidths.2.2.2")&&actual.includes("hW6 : 6 ≤ W := by simpa only [hWL] using hL6"),"Original widths transport to active index5.");
 ck("existing_A9_supplier",raw.includes("growing_output_bounds\n    9 (carry q 5)")&&I.bodies.generic_growing.identity.git_blob==="b074a509c085e951b92e16d328cd078e86df54cb","No generic bound copy.");
 ck("ancestor_complete_inputs_retained",raw.includes("exact ⟨hSavedHistory, hSavedPorts, Nat.le_of_succ_le_succ hBound.1⟩"),"Both supplied contracts remain entire.");
 ck("same_Q_U_map",raw.includes("hMapQ 5 h5L")&&raw.includes("folded_emission_overflow q K 5 h5K hQ.1"),"Exact growing Q, index5.");
 ck("whole_U_G_map",actual.includes("hParents.1.2.1 5 h5W")&&actual.includes("(iterPairs u L 3).2 5 = columnSum g W 5")&&actual.includes("hcU0, hcV0, hcR0"),"Exact three flat steps; same supplied G.");
 ck("terminal_same_rows",actual.includes("(hOld.2.2.2.2 hEleven) hTwo hRangeG5")&&raw.includes("let b := nextColumns e (N + 1)"),"Same forward G/E/B chain.");
 ck("selected_terminal_port",raw.includes("hScalars.2.2.2.2.2.1 (Or.inl hG4)")&&raw.includes("hBBack5 : carry b (N - 4) = 1 := hSelected.2.1"),"Existing G4=2 scalar branch gives B-back5=1.");
 ck("no_new_D5_D6_premise",!ah.includes("columnSum d Z 5")&&!ah.includes("columnSum d Z 6"),"Original global parent suffices; no next low coefficient input.");
 ck("actual_both_new_conclusions",I.new_conclusion.includes("columnSum p L 4 = 12 → 8 ≤ columnSum p L 5")&&I.new_conclusion.includes("columnSum g W 4 ≠ 2"),"Retained useful lower implication plus exclusion.");
 ck("audit_namespace_scope",["Earlier000TenElevenFifth","Earlier000TenElevenAncestorFifth","Earlier000TenElevenGrowingAncestorFifth","TerminalElevenGlobalFifth","Earlier000Terminal100ElevenTwoExcluded"].every(n=>B("actual_audit").includes("open P196.Direct196Nongrowth."+n)),"All defining namespaces retained.");
 const lower=[];for(let p=0;p<=1;p++)for(let z=0;z<=1;z++)for(let a=0;a<=18;a++){const q=9+9*p;if(Math.floor((q+z)/10)===p)lower.push({p,z,a,u:(a+p)%10+(q+z)%10});}
 ck("new_A9_scalar_evidence",lower.length===57&&Math.min(...lower.map(x=>x.u))===8,{cases:lower.length,min:Math.min(...lower.map(x=>x.u))});
 const fifth=[];for(let a=0;a<=18;a++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){const b=2*a+1+x-20,c=2*b+y;if(b>=0&&c>=0&&22===2*c+1+z)fifth.push({a,b,c,x,y,z});}
 ck("new_fifth_two_linear_selection",JSON.stringify(fifth)===JSON.stringify([{a:12,b:5,c:10,x:0,y:0,z:1}]),fifth);
 const sixth=[];for(let a=8;a<=18;a++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){if(Math.floor((a+x)/10)!==0)continue;const b=(a+1)%10+(a+x)%10;if(Math.floor((b+y)/10)!==0)continue;const c=b%10+(b+y)%10,g=(c+1)%10+(c+z)%10;sixth.push({a,b,c,g,x,y,z});}
 ck("new_sixth_two_state_pair",JSON.stringify(sixth)===JSON.stringify([{a:9,b:9,c:18,g:17,x:0,y:0,z:0},{a:9,b:9,c:18,g:18,x:0,y:0,z:1}]),sixth);
 const terminal=[];for(let g=17;g<=18;g++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){const e=g%10+3,b=e%10+(e+y)%10;terminal.push({g,e,b,y,z,back:Math.floor((b+z)/10)});}
 ck("new_terminal_contradiction_table",terminal.length===8&&terminal.every(x=>x.b<=3&&x.back===0),terminal);
 ck("no_native_or_provider_repetition",I.native_calls===0&&I.lean_parser_calls===0&&I.accepted_rebuilds===0&&I.accepted_replays===0&&I.ref_mutations===0,"Source/API/data comparison only.");
 return {schema:"p196.g11-two-sixth-first.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,pass:checks.every(x=>x.pass),new_arithmetic_evidence:{lower,fifth,sixth,terminal},native_calls:0,lean_parser_calls:0};
}
