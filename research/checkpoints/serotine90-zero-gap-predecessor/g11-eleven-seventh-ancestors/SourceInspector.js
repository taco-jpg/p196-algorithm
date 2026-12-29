function inspect(I,H){
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

const B=I.bodies,R=B.raw.body,A=B.actual.body,RA=B.raw_audit.body,AA=B.actual_audit.body;
const checks=[],add=(id,pass,detail)=>checks.push({id,pass:Boolean(pass),detail});
const rn=["growing_fourteen_seven_next_ports","physical_eleven_eleven_seventh_ancestors"],an="actual196000_terminal100_eleven_eleven_seventh_ancestors";
const rh=rn.map(n=>header(R,n)),ah=header(A,an),re=examples(RA),ae=examples(AA);
add("complete_body_identities",Object.values(B).every(x=>{const h=H(x.body);return h.git_blob===x.identity.git_blob&&h.bytes===x.identity.bytes&&h.sha256===x.identity.sha256;}),Object.keys(B));
add("public_endpoint_inventory",(R.match(/^theorem /gm)||[]).length===2&&(A.match(/^theorem /gm)||[]).length===1,rn.concat(an));
add("complete_public_arities",arity(rh[0])===8&&arity(rh[1])===16&&arity(ah)===23,[...rh.map(arity),arity(ah)]);
add("raw_full_audit_headers",re.length===2&&re[0]===rh[0]&&re[1]===rh[1],re.length);
add("actual_named_full_audit",ae.length===2&&ae[0]===ah,ae.length);
add("actual_expanded_full_audit",ae[1]===I.actual_expanded_header,ae[1]?.length);
add("original23_parameters_literal",split(ah).params===I.parameters23,I.parameters23.length);
add("parent_source_header_literal",header(B.parent_actual.body,"actual196000_terminal100_eleven_eleven_seven_two_excluded")===I.parameters23+" :\n"+I.old_result,I.old_result.length);
add("parent_expanded_audit_literal",examples(B.parent_actual_audit.body)[1]===I.parameters23+" :\n"+I.old_expanded_result,I.old_expanded_result.length);
add("entire_named_parent_retained",ah===I.parameters23+" :\n    ("+I.old_result+") ∧\n    "+I.new_conclusion,I.old_result.length);
add("entire_expanded_parent_retained",I.actual_expanded_header===I.parameters23+" :\n    ("+I.old_expanded_result+") ∧\n    "+I.new_expanded_conclusion,I.old_expanded_result.length);
add("same_whole_prior_witness_named",I.old_same_witness==="(∃ a K e J b H,"+I.old_same_body+")"&&I.new_conclusion==="(∃ a K e J b H,\n      ("+I.old_same_body+") ∧\n      "+I.guard+")",I.old_same_body.length);
add("same_whole_prior_witness_expanded",I.old_expanded_same_witness==="(∃ a K e J b H,"+I.old_expanded_same_body+")"&&I.new_expanded_conclusion==="(∃ a K e J b H,\n      ("+I.old_expanded_same_body+") ∧\n      "+I.expanded_guard+")",I.old_expanded_same_body.length);
add("prior_witness_is_original_sixth_result",header(B.sixth_actual.body,"actual196000_terminal100_eleven_eleven_sixth").includes(I.old_same_witness)&&examples(B.sixth_actual_audit.body)[1].includes(I.old_expanded_same_witness),"Complete old sixth witness, not a weaker historical tuple.");
add("same_tuple_selected_in_proof",A.includes("obtain ⟨a, K, e, J, b, H, hSame⟩ := hOld.1.2")&&A.includes("refine ⟨hSavedOld, a, K, e, J, b, H, hSame, ?_⟩"),"Original selected tuple retained.");
add("canonical_B_S_Q_preserved",A.includes("hQCan, hSCan, hBCan")&&A.includes(":= hAll.1.1.1")&&["hBCan","hSCan","hQCan"].every(n=>A.includes("canonical_admissible _ _ _ "+n)),"Same canonical rows from old full witness.");
add("derived_widths_only",A.includes("hH8 : 8 ≤ H := hIncoming.2.1.1")&&A.includes("hJ9 : 9 ≤ J := hIncoming.2.1.2.1")&&A.includes("hK9 : 9 ≤ K := hIncoming.2.1.2.2.1"),"H>=7/K>=7 and active J6 are derived.");
add("original_map_BS_456",["hMapBS 4 h4J","hMapBS 5 h5J","hMapBS 6 h6J"].every(x=>A.includes(x)),"Same whole growing B->S map.");
add("original_ancestor_14_7_ports",A.includes("hS4 : columnSum e J 4 = 14 := hAncestor.2.2.1")&&A.includes("hS5 : columnSum e J 5 = 7 := hAncestor.2.2.2.2.1"),"Existing S4=14 and S5=7.");
add("both_whole_parent_growth_contracts_retained",rh[0].includes("FiveSevenFourGrowingIncoming b H ∧ TenElevenGrowingPorts b H ∧")&&R.includes("exact ⟨hSavedPrior, hSavedPorts, hB5, hBLow6,"),"No earlier ports dropped.");
add("generic_balance_exact_specialization",R.includes("growing_source_balance\n    5 2 (carry b (H - 4)) (b 5) (carry b (H - 5)) (carry b (H - 6))"),"Existing A=5,B=2 public inverse.");
add("generic_next_bound_exact_specialization",R.includes("growing_output_bounds\n    2 (carry b (H - 5)) (nextColumns b H 6) (b 6) (carry b (H - 6))"),"Existing A=2 public bound.");
add("generic_bodies_not_copied",(R.match(/\.growing_source_balance/g)||[]).length===1&&(R.match(/\.growing_output_bounds/g)||[]).length===1&&!R.includes("theorem growing_source_balance")&&!R.includes("theorem growing_output_bounds"),"Only consumers are newly authored.");
add("generic_public_API_present",arity(header(B.generic.body,"growing_source_balance"))===15&&arity(header(B.generic.body,"growing_output_bounds"))===9,"Existing full15/full9 APIs inspected.");
const custody=I.existing_generic_custody.complete_selected_entry;
add("generic_original195_custody_exact",custody.module==="P196.Actual196BSecondNongrowingRootOneGrowingRestriction"&&custody.members.source.identity.git_blob===B.generic.identity.git_blob&&custody.members.object.identity.git_blob==="752f32150cbeb521015ee432f8ced1e594b067e0"&&custody.recompiled===false&&custody.replayed===false,I.existing_generic_custody.context_identity.git_blob);
add("same_B5_and_ordinary6",rh[0].includes("b 5 = 2 + 9 * carry b (H - 5) ∧\n    carry b 6 = carry b (H - 5)"),"Matched earlier source and ordinary carry.");
add("S6_bounds_transported_exactly",A.includes("simpa only [hMapS6] using hEarlier.2.2.2.2")&&R.includes("Nat.le_of_succ_le_succ hBounds.1, hBounds.2"),"The actual S6 bound is derived, not added.");
add("complete_supplied_sixth_results_retained",rh[1].includes("ElevenElevenAncestorSixth s q u J K L ∧ ElevenElevenSixthCases u L g5 ∧\n    (1 ≤ s 6 ∧ s 6 ≤ 12) ∧"),"Both entire supplied results plus the S6 interval.");
add("low6_ports_for_both_branches",R.includes("hU5Cases : u 5 = 5 ∨ u 5 = 6")&&R.includes("hV5Cases : v 5 = 11 ∨ v 5 = 13")&&R.includes("hULow6 : carry u 6 = 0")&&R.includes("hVLow6 : carry v 6 = 1"),"Ordinary6=(0,1) from original fifth values.");
add("same_SQ_maps_and_indices",R.includes("hMapS6 : nextColumns s J 6 = q 6 := hMapS 6 h6K")&&R.includes("hMapQ6 : nextColumns q K 6 = u 6 := hMapQ 6 h6L")&&R.includes("folded_delay_update q K 5 h5K"),"Original maps at6, delay at5, not a clock shift.");
add("reflected_seventh_indices_exact",["carry s (J - 7)","carry q (K - 7)","carry u (L - 7)","carry v (L - 7)","carry r (L - 7)"].every(x=>R.includes(x)),"All reflected indices remain on their own row width.");
add("branch7_upper_and_branch16_range",R.includes("have hUUpper : u 6 ≤ 7 := seven_next_upper")&&R.includes("have hURange := sixteen_next_range")&&R.includes(": 7 ≤ a ∧ a ≤ 9 := by"),"Only new small-context scalar consequences.");
const rowPattern=/u 6 = (\d+) ∧ q 6 = (\d+) ∧ s 6 = (\d+) ∧\s*carry q \(K - 6\) = (\d+) ∧\s*(?:carry q \(K - 7\) = (\d+) ∧\s*)?carry s \(J - 7\) = (\d+)/g;
const observed=[...I.predicate_body.matchAll(rowPattern)].map((m,i)=>[i<3?7:16,Number(m[1]),Number(m[2]),Number(m[3]),Number(m[4]),m[5]===undefined?null:Number(m[5]),Number(m[6])]);
add("all_seven_correlated_rows_literal",JSON.stringify(observed)===JSON.stringify(I.expected_rows),observed);
add("both_G5_arms_retained",I.predicate_body.includes("(g5 = 7 ∧")&&I.predicate_body.includes("(g5 = 16 ∧")&&observed.length===7,"Three plus four alternatives, no silent branch removal.");
add("expanded_new_predicate_complete",I.expanded_guard.includes(I.predicate_body)&&!I.expanded_guard.includes("ElevenElevenSeventhAncestorCases"),"Complete seven-row predicate in expanded audit.");
add("actual_no_added_D_or_history_premise",split(ah).params===I.parameters23&&!split(ah).params.includes("hS6")&&!split(ah).params.includes("hD4")&&!split(ah).params.includes("hD5")&&!split(ah).params.includes("hD6"),"Original hpal/D2/D3 inputs only.");
add("parent_source_peers_bound",I.parent_peer.identity.git_blob==="e689cd8aa130d829b0894e588ba4c035efd8b0a2"&&I.parent_peer.body.includes(B.parent_actual.identity.git_blob)&&I.sixth_peer.identity.git_blob==="ddf50dc978c7439b13593040442e30bc1754ea24","Source/API status remains distinct from native acceptance.");
const blocks=[R.slice(R.indexOf("theorem "+rn[0]),R.indexOf("private theorem low_five_six_zero")),R.slice(R.indexOf("theorem "+rn[1]),R.indexOf("#print axioms")),A.slice(A.indexOf("theorem "+an),A.indexOf("#print axioms"))];
add("public_solver_zero",blocks.every(s=>!/[\s](omega|linarith|nlinarith|aesop|native_decide)\b/.test(s)),"Small arithmetic is private; existing generic suppliers are called.");
add("no_placeholders_or_new_axioms",[R,A,RA,AA].every(s=>!/(^|\s)(sorry|admit|axiom|unsafe)\b/m.test(s)),"Explicit proof source only.");
add("complete_axiom_selectors",rn.every(n=>RA.includes("#print axioms P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors."+n))&&AA.includes("#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ElevenElevenSeventhAncestors."+an),"All three new endpoints.");
add("strict_options_and_inherited_namespaces",[R,A,RA,AA].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxHeartbeats 400000"))&&["Earlier000SecondColumn","Earlier000TenNineThirdScalar","Earlier000NineFourthScalar","Earlier000TenElevenFifth","Earlier000TenElevenAncestorFifth","Earlier000TenElevenGrowingAncestorFifth"].every(n=>AA.includes("open P196.Direct196Nongrowth."+n+"\n")),"No option weakening or omitted known expanded-type scope.");
add("child_execution_boundaries_zero",I.child_native_calls===0&&I.lean_parser_calls===0&&I.finite_enumerations===0&&I.accepted_rebuilds===0&&I.accepted_replays===0&&I.ref_mutations===0,"No native acceptance inferred.");
return{schema:"p196.g11-eleven-seventh-ancestors.firstcomparison.v1",status:checks.every(x=>x.pass)?"ALL_SOURCE_COMPARISONS_PASS":"SOURCE_COMPARISON_FAILURE_RETAINED",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,native_calls:0,lean_parser_calls:0,finite_enumerations:0};}
