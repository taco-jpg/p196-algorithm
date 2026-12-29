function inspect(I,H) {
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

  const checks=[]; const add=(id,pass,detail)=>checks.push({id,pass:Boolean(pass),detail});
  const B=I.bodies;
  const R=B.raw.body,A=B.actual.body,RA=B.raw_audit.body,AA=B.actual_audit.body;
  const n0="physical_seven_two_next_seed";
  const n1="physical_eleven_eleven_seven_two_impossible";
  const na="actual196000_terminal100_eleven_eleven_seven_two_excluded";
  const rh=[header(R,n0),header(R,n1)],ah=header(A,na),re=examples(RA),ae=examples(AA);
  add("all_complete_body_identities",Object.values(B).every(x=>{const q=H(x.body);return q.git_blob===x.identity.git_blob&&q.bytes===x.identity.bytes&&q.sha256===x.identity.sha256;}),Object.keys(B));
  add("raw_public_endpoint_count",(R.match(/^theorem /gm)||[]).length===2,2);
  add("actual_public_endpoint_count",(A.match(/^theorem /gm)||[]).length===1,1);
  add("raw_full_arities",arity(rh[0])===9&&arity(rh[1])===15,rh.map(arity));
  add("actual_original23_arity",arity(ah)===23,arity(ah));
  add("raw_full_audit_examples",re.length===2&&re[0]===rh[0]&&re[1]===rh[1],re.length);
  add("actual_named_full_audit",ae.length===2&&ae[0]===ah,ae.length);
  add("actual_expanded_full_audit",ae[1]===I.actual_expanded_header,{characters:ae[1]?.length});
  add("actual_original23_parameters",split(ah).params===I.parameters23,split(ah).params.length);
  add("parent_named_header_literal",header(B.parent_actual.body,"actual196000_terminal100_eleven_eleven_sixth")===I.parameters23+" :\n"+I.old_result,I.old_result.length);
  add("entire_parent_named_result_retained",ah===I.parameters23+" :\n    ("+I.old_result+") ∧\n    "+I.new_guard,I.old_result.length);
  add("entire_parent_expanded_result_retained",I.actual_expanded_header===I.parameters23+" :\n    ("+I.old_expanded_result+") ∧\n    "+I.new_guard,I.old_expanded_result.length);
  add("parent_expanded_audit_literal",examples(B.parent_actual_audit.body)[1]===I.parameters23+" :\n"+I.old_expanded_result,I.old_expanded_result.length);
  add("guard_has_only_original_G_rows",I.new_guard==="(columnSum g W 3 = 11 → columnSum g W 4 = 11 →\n      columnSum g W 5 = 7 → columnSum g W 6 ≠ 2)",I.new_guard);
  add("source_calls_whole_parent_once",(A.match(/have hOld := actual196000_terminal100_eleven_eleven_sixth/g)||[]).length===1&&A.includes("refine ⟨hOld, ?_⟩"),"Whole original parent is first conjunct.");
  add("same_selected_six_witnesses",A.includes("obtain ⟨a, K, e, J, b, H, hAll, hNew⟩ := hOld.2")&&A.includes("have hSelected := hNew hEleven hG4")&&A.includes("have hAncestor := hSelected.2.2"),"No alternate canonical tuple.");
  add("same_canonical_Q_projection",A.includes("hQCan, _hSCan, _hBCan")&&A.includes(":= hAll.1.1.1")&&A.includes("(canonical_admissible _ _ _ hQCan)"),"Existing canonical Q at T-7.");
  add("existing_widths_only",A.includes("hK9 : 9 ≤ K := hIncoming.2.1.2.2.1")&&A.includes("hL10 : 10 ≤ L := hIncoming.2.1.2.2.2")&&A.includes("Nat.le_trans (by decide : 7 ≤ 9) hK9")&&A.includes("Nat.le_trans (by decide : 7 ≤ 10) hL10"),"No width binder added.");
  add("active_same_G6_transport",A.includes("hMapG6 : rawG 6 = columnSum g W 6")&&A.includes("hParents.1.2.1 6 h6W")&&A.includes("hMapG6.trans hG6"),"Whole original three-step map at active6.");
  add("typed_mode_aliases",["have hcU0 : carry u L = 0 := hcU","have hcV0 : carry (nextColumns u L) L = 0 := hcV","have hcR0 : carry (nextColumns (nextColumns u L) L) L = 0 := hcR"].every(s=>A.includes(s)),"Explicit transport aliases retain original carries.");
  add("complete_old_sixth_profile_first",rh[0].includes("ElevenElevenSixthCases u L 7 ∧\n    u 6 = 5 ∧ v 6 = 10 ∧ r 6 = 1 ∧")&&R.includes("exact ⟨hSaved, hSeed⟩"),"Original sixth profile remains literal first.");
  add("seventh_seed_exact_zero_ports",rh[0].includes("carry u (L - 7) = 0 ∧ carry v (L - 7) = 0 ∧ carry r (L - 7) = 0"),"Reflected seventh ports of SAME U/V/R.");
  add("ordinary_sixth_ports_from_original5",R.includes("low_five_zero")&&R.includes("low_eleven_one")&&R.includes("low_three_zero")&&R.includes("have hUL6 : carry u 6 = 0")&&R.includes("have hVL6 : carry v 6 = 1")&&R.includes("have hRL6 : carry r 6 = 0"),"U5=5,V5=11,R5=3 with bounded prior carries.");
  add("folded_indices_six_to_seven",["folded_carry_transition u L 6 hi","folded_carry_transition v L 6 hi","folded_carry_transition r L 6 hi","folded_delay_update q K 5 h5K","folded_carry_transition q K 6 h6K","folded_emission_overflow q K 6 h6K"].every(s=>R.includes(s)),"Delay at5; actual emission and reflected transition at6.");
  add("bounded_scalar_exception_preserved",R.includes("by_cases hB9 : b = 9")&&R.includes("have hC0 : c = 0")&&R.includes("have hBCLinear : c + 20 = 2 * b + 1 + y"),"The exceptional b=9 branch is explicitly ruled out.");
  add("same_Q_fifteen_branch_selected",R.includes("have hQ5 : q 5 = 15")&&R.includes("(hU5.symm.trans hSix.1)")&&R.includes("hQLow6, hCases⟩ := hAncestor"),"Matched inherited Q5=15 and ordinaryQ6=1.");
  add("Q_seventh_inverse_premises",R.includes("hBack : A = (a + x) / 10")&&R.includes("hEmit : 5 = (a + 1) % 10 + (15 + A) % 10")&&R.includes("a = 9 ∧ A = 0 ∧ x = 0"),"Q6=9 and reverseQ7=0 are correlated.");
  add("existing_general_public_call_once",(R.match(/exact growing_nine_tail_from_index q u K L 6 /g)||[]).length===1&&R.includes("hHead hQ6 hQLow7 hQBack7 hUBack7"),"Original index6 and SAME Q/U.");
  add("general_API_exact_audit",header(B.general_nine.body,"growing_nine_tail_from_index")===examples(B.general_nine_audit.body)[0],arity(header(B.general_nine.body,"growing_nine_tail_from_index")));
  add("no_generic_tail_recurrence_copy",!R.includes("NineRunState")&&!R.includes("nine_run_step")&&!R.includes("induction"),"Only the existing public theorem is consumed.");
  const receipt=JSON.parse(I.general_nine_original_acceptance.body);
  add("general_original_three_gate_receipt",receipt.status==="PASS"&&receipt.source.identity.git_blob===B.general_nine.identity.git_blob&&receipt.audit.identity.git_blob===B.general_nine_audit.identity.git_blob&&receipt.object.identity.git_blob==="5d13c107e7494270b4cbb265155e92b6a5a7a45c"&&receipt.stages.length===3&&receipt.stages.every(s=>s.returncode===0),{receipt:I.general_nine_original_acceptance.identity.git_blob,stages:receipt.stages.map(s=>s.stage)});
  add("parent_source_peer_bound",I.parent_peer.identity.git_blob==="ddf50dc978c7439b13593040442e30bc1754ea24"&&I.parent_peer.body.includes(B.parent_raw.identity.git_blob)&&I.parent_peer.body.includes(B.parent_actual.identity.git_blob),"Peer status is distinct from native acceptance.");
  add("history_Q_head_and_map_exact",B.history.body.includes("q 0 = 10 ∧ q 1 = 14")&&B.history.body.includes("(∀ i, i < L → nextColumns q K i = u i)")&&R.includes("hQHead : q 0 = 10 := hQ.2.2.1"),"Q head10 and complete original map.");
  const publicBlocks=[R.slice(R.indexOf("theorem "+n0),R.indexOf("private theorem fifteen_growing_five")),R.slice(R.indexOf("theorem "+n1),R.indexOf("#print axioms")),A.slice(A.indexOf("theorem "+na),A.indexOf("#print axioms"))];
  add("public_solver_zero",publicBlocks.every(s=>!/[\s](omega|linarith|nlinarith|aesop|native_decide)\b/.test(s)),"Small scalar arithmetic is private.");
  add("no_placeholders_or_new_axioms",[R,A,RA,AA].every(s=>!/(^|\s)(sorry|admit|axiom|unsafe)\b/m.test(s)),"All supplied proof bodies are explicit source.");
  add("strict_source_options",[R,A,RA,AA].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxHeartbeats 400000")),"Original explicit proof options.");
  add("complete_axiom_audit_selectors",RA.includes("#print axioms P196.Direct196Nongrowth.Earlier000ElevenElevenSevenTwoObstruction."+n0)&&RA.includes("#print axioms P196.Direct196Nongrowth.Earlier000ElevenElevenSevenTwoObstruction."+n1)&&AA.includes("#print axioms P196.Direct196Nongrowth.Earlier000Terminal100ElevenElevenSevenTwoExcluded."+na),"All three new endpoints.");
  add("expanded_namespace_opens_retained",["Earlier000SecondColumn","Earlier000TenNineThirdScalar","Earlier000NineFourthScalar","Earlier000TenElevenFifth","Earlier000TenElevenAncestorFifth","Earlier000TenElevenGrowingAncestorFifth"].every(n=>AA.includes("open P196.Direct196Nongrowth."+n+"\n")),"Known expanded-type scopes remain explicit.");
  add("child_execution_boundaries_zero",I.child_native_calls===0&&I.lean_parser_calls===0&&I.accepted_rebuilds===0&&I.accepted_replays===0&&I.ref_mutations===0,"No native acceptance asserted for new sources.");
  return {schema:"p196.g11-g4eleven-g5seven-g6two.firstcomparison.v1",status:checks.every(x=>x.pass)?"ALL_SOURCE_COMPARISONS_PASS":"SOURCE_COMPARISON_FAILURE_RETAINED",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,native_calls:0,lean_parser_calls:0,finite_enumerations:0,accepted_rebuilds:0,accepted_replays:0};
}
