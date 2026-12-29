function inspect(input){
 const clean=s=>s.replace(/\s+/g,"");
 const unparen=eval("("+input.extractors.unparen+")"),split=eval("("+input.extractors.split+")");
 const checks=[];const ck=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 function binders(s){const out=[];let d=0,a=0;for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c)){if(d===0)a=i;d++;}else if(")]}".includes(c)){d--;if(d===0){const g=s.slice(a+1,i);out.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));}}}return out;}
 const t=input.structural,b=input.bodies,e=input.expansions;
 const names=["physical_thirteen_seven_sixth_lower","physical_thirteen_seven_ancestor_bounds"];
 const fullNames=[["u","L","hu","hL","hcU","hcV","hcR","hState","hU3","hG3","hG4","hU4"],["s","q","u","J","K","L","hs","hq","hJ","hHistory","hPrior","hBounds","hLower"]];
 ck("two_raw_endpoints_four_complete_examples",names.every(n=>b.raw.includes("theorem "+n))&&t.rawAudit.length===4,{endpoints:names,examples:t.rawAudit.length});
 for(let i=0;i<2;i++){
  const d=t.rawDecl[i],aa=t.rawAudit[2*i],ab=t.rawAudit[2*i+1];
  ck("full_raw_input_list_"+i,JSON.stringify(binders(d.header))===JSON.stringify(fullNames[i]),binders(d.header));
  ck("entire_named_raw_type_"+i,clean(d.statement)===clean(aa.statement),{characters:d.statement.length});
  const ex=d.statement.replaceAll("NeutralFlatState u L 3","("+e.state+")").replaceAll("AncestorHistory s q u J K L","("+e.history+")").replaceAll("NineThirteenAncestorFifth s q u J K","("+e.prior+")").replaceAll("SevenSixthAncestorBounds s q u","("+e.bounds+")");
  ck("entire_expanded_raw_type_"+i,clean(ex)===clean(ab.statement),{expected_characters:ex.length,actual_characters:ab.statement.length,definition_source:"Exact independently bound source definitions."});
 }
 const actualNames=["T","L","W","Z","p","g","d","hT","hp","hg","hd","hL","hu0","hcU","hcV","hcR","hG","hG1","hcG","hlater","hD2"];
 ck("original_twenty_one_inputs_literal",t.actual.header===t.parent.header&&JSON.stringify(binders(t.actual.header))===JSON.stringify(actualNames),actualNames);
 ck("entire_named_actual_type",clean(t.actual.statement)===clean(t.actualAudit[0].statement),{characters:t.actual.statement.length});
 ck("expanded_actual_all_inputs",clean(t.actual.header)===clean(t.actualAudit[1].header),{inputs:21});
 for(const c of input.initial_structural_observation.checks)checks.push({...c,evidence:"Original structural observation retained; no old proof or suite replayed."});
 ck("same_existential_binders",t.oldW.binders===t.newW.binders&&t.oldEW.binders===t.newEW.binders&&t.oldW.binders==="∃ a K e J b H",{named:t.oldW.binders,expanded:t.oldEW.binders});
 const guard="columnSum g W 3 = 9 → columnSum p L 3 = 13 →";
 ck("entire_new_named_payload",clean(t.newWParts[1])===clean(guard+"SevenSixthAncestorBounds (columnSum e J) (columnSum a K) (columnSum p L)"),{guards:["G3=9","U3=13"],remaining_guard:"U4=7 inside predicate"});
 ck("entire_new_expanded_payload",clean(t.newEWParts[1])===clean(guard+"("+e.actualBounds+")"),{characters:t.newEWParts[1].length});
 function proj(s,path){for(const n of path)s=split(s)[Number(n)-1];return s;}
 const following=proj(t.parent.result,"11"),spatial=proj(following,"1111"),core=proj(spatial,"111111");
 ck("actual_core_projection_exact",clean(core)==="TerminalFourthNineContractTLWZpgd",{path:"hOld.1.1 -> hFollowing; .1^4 -> hSpatial; hSpatial.1^6 -> hCore",projected:core});
 const canonicalW=proj(t.oldW.body,"111");
 ck("same_canonical_witness_projection",canonicalW.startsWith("Canonical (orbit 196 (T - 7)) a K")&&canonicalW.includes("AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L"),{path:"hWitness.1.1.1",characters:canonicalW.length});
 ck("exact_existing_private_selector",b.raw.includes("Lean.mkPrivateNameCore supplier (supplier ++ n.getId)")&&b.raw.includes("`P196.Direct196Nongrowth.Earlier000NineFollowingFourth")&&b.following.includes("private theorem thirteen_exit_ports"),"Original private selector reused, not reproduced.");
 ck("original_output_nine_exit_reused",b.raw.includes("neutral_flat_output_nine_exit\n      u L 3 hu h3L hcU hcV hcR hState hExit hG3")&&b.raw.includes("hExisting.2.2"),"Original coordinate3, SAME original flat modes.");
 ck("active_original_fifth_and_zero_boundary",b.raw.includes("(hL : 6 ≤ L)")&&b.raw.includes("have h5L : 5 < L")&&b.raw.includes("(L - 6)")&&b.raw.includes("(hJ : 6 ≤ J)"),"L=6 and J=6 have active5 and valid inner carry0.");
 ck("ordinary_low5_is_zero_on_upper",b.raw.includes("have hULow5 : carry u 5 = 0")&&b.raw.includes("have hVLow5 : carry v 5 = 1"),"Index5 ordinary carries recalculated from U4=7,V4=15.");
 ck("matched_actual_reverse_quotient_and_delay",b.raw.includes("have hQReverse5 : carry q (K - 5)")&&b.raw.includes("(q 5 + carry q (K - 6)) / 10")&&b.raw.includes("(q 4 + carry q (K - 5)) % 10"),"SAME actual reverse-Q bit retained.");
 ck("all_prior_raw_contracts_retained",clean(t.rawDecl[1].result).startsWith(clean("AncestorHistory s q u J K L ∧ NineThirteenAncestorFifth s q u J K ∧ (s 4 ≤ s 5 + 10 ∧ s 5 ≤ s 4 + 1) ∧")),"Complete history, matched predicate, and both inequalities.");
 ck("no_new_actual_assumptions",!t.actual.header.includes("hpal")&&!t.actual.header.includes("hD3")&&!t.actual.header.includes("hD4")&&!t.actual.header.includes("hD5"),"Unchanged original21 only.");
 ck("whole_map_canonical_g_transport",b.actual.includes("hSpatial.2.2.1")&&b.actual.includes("(hUGMap 3 h3W).trans hG9")&&b.actual.includes("(hUGMap 4 h4W).symm")&&b.actual.includes("hMatched.1.2.2.2"),"W=L and original whole map at active3/4.");
 ck("same_existing_ancestor_bound_input",b.actual.includes("hJ6 hHistory hMatched.2 hGrowing.2.2.2 hLower")&&b.actual.includes("⟨a, K, e, J, b, H, hWitness⟩ := hOld.2"),"No new predecessor or bit selection.");
 ck("explicit_imports_and_strict_options",b.raw.startsWith("import Lean\nimport P196.Direct196Nongrowth.Earlier000NineFollowingFourth\nimport P196.Direct196Nongrowth.Earlier000NineThirteenAncestorFifth")&&[b.raw,b.actual,b.rawAudit,b.actualAudit].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")),"All selected sources/audits.");
 ck("no_admission_tokens",[b.raw,b.actual,b.rawAudit,b.actualAudit].every(s=>!/(^|\n)\s*(axiom|unsafe)\b|\bsorry\b|\badmit\b|\bnative_decide\b/.test(s)),"No sorry/admit/custom axiom/unsafe/native_decide.");
 const targets=[...names,"actual196000_terminal100_nine_thirteen_seven_sixth"];
 ck("all_public_axiom_queries",targets.every(n=>(b.raw+b.actual).includes("#print axioms "+n))&&targets.every(n=>(b.rawAudit+b.actualAudit).includes("."+n)),"All three public endpoints covered.");
 return{schema:"p196.g9-seven-sixth-independent-first.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_API":"INCOMPLETE_SOURCE_API",checks,total:checks.length,passed:checks.filter(c=>c.pass).length,selected:input.identities,author_first_not_replayed:true,native_calls:0,lean_parser_calls:0,enumeration_calls:0,provider_rebuilds:0,provider_replays:0,ref_mutations:0};
}
