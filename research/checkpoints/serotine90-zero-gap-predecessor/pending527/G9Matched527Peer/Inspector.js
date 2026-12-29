function inspectG9Matched(I,identity){
 const B=I.bodies,E=I.expansions,S=I.structural,checks=[],norm=s=>s.replace(/\s+/g," ").trim(),add=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 function parts(body,needle){const st=body.indexOf(needle);if(st<0)throw Error(needle);let depth=0,c=-1;for(let i=st+needle.length;i<body.length;i++){if("([{".includes(body[i]))depth++;else if(")]}".includes(body[i]))depth--;else if(body[i]===":"&&depth===0){c=i;break;}}const end=body.indexOf(" := by",c);if(c<0||end<0)throw Error("boundary");return{header:body.slice(st+needle.length,c),result:body.slice(c+1,end),statement:body.slice(st+needle.length,end)};}
 function examples(s){return [...s.matchAll(/^example\b/gm)].map(m=>parts(s.slice(m.index),"example"));}
 function count(h){let n=0;for(let i=0;i<h.length;i++){if(h[i]!=="(")continue;let d=1,j=i+1;for(;j<h.length&&d;j++){if(h[j]==="(")d++;else if(h[j]===")")d--;}const x=h.slice(i+1,j-1),c=x.indexOf(":");if(c<0)throw Error("binder");n+=x.slice(0,c).trim().split(/\s+/).length;i=j-1;}return n;}
 function unparen(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function split(s){s=unparen(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;if(d===0&&s[i]==="∧")return[unparen(s.slice(0,i)),unparen(s.slice(i+1))];}throw Error("and");}
 function expand(s){return s.split("AncestorHistory s q u J K L").join("("+E.history+")").split("AncestorFourthResult s q u J K").join("("+E.prior+")").split("NineThirteenAncestorFifth s q u J K").join("("+E.fifth+")");}
 const names=["seven_eight_ancestor_cases","physical_nine_thirteen_ancestor_fifth","physical_nine_thirteen_ancestor_widths"],counts=[16,12,13],named=[0,1,4],expanded=[2,3,5],src=names.map(n=>parts(B.raw,"theorem "+n)),aud=examples(B.rawAudit);
 add("all_complete_input_identities",Object.entries(B).every(([k,b])=>JSON.stringify(identity(b))===JSON.stringify(I.identities[k])),Object.keys(B).length);
 add("four_selected_blobs_exact",identity(B.raw).computed_git_blob==="9ddcb981093f6631348acc342bbfcd6acd17c132"&&identity(B.rawAudit).computed_git_blob==="4e6d723296f0f1babbcc022a75de380d5e39d7ec"&&identity(B.actual).computed_git_blob==="caab661ee8f910a48b395c3b5a5d133812435377"&&identity(B.actualAudit).computed_git_blob==="a6ae89180873cbd28989e1559764e4d6361295b1","No candidate edits.");
 add("six_raw_examples",aud.length===6,"Named plus fully expanded versions.");
 for(let i=0;i<3;i++){
  add(names[i]+"_full_named_type",norm(src[i].statement)===norm(aud[named[i]].statement)&&count(src[i].header)===counts[i],{inputs:counts[i]});
  const h=i===0?src[i].header:expand(src[i].header),r=i===0?E.cases:expand(src[i].result);
  add(names[i]+"_full_expanded_type",norm(h)===norm(aud[expanded[i]].header)&&norm(unparen(r))===norm(unparen(aud[expanded[i]].result)),{inputs:count(aud[expanded[i]].header)});
 }
 const ac=parts(B.actual,"theorem actual196000_terminal100_nine_thirteen_ancestor"),aa=examples(B.actualAudit);
 add("actual_two_complete_examples",aa.length===2&&count(ac.header)===21&&aa.every(x=>count(x.header)===21),"Original21.");
 add("actual_header_literal_parent",ac.header===S.parent.header&&aa.every(x=>x.header===ac.header),"No D3/D4/hpal or added predecessor.");
 add("actual_named_contract_literal",norm(aa[0].statement)===norm(ac.statement),"Whole result.");
 add("source_whole_parent_literal",split(ac.result)[0]===S.parent.result.trim(),{parent_characters:S.parent.result.trim().length});
 add("expanded_whole_parent_literal",split(aa[1].result)[0]===S.parentAuditParts.at(-1).result.trim(),{parent_characters:S.parentAuditParts.at(-1).result.trim().length});
 add("same_named_witness_literal",S.witness===S.repeated&&S.witness.length===1042,"Exact retained canonical ages/maps/profile.");
 add("same_expanded_witness_literal",S.expandedWitness===S.expandedRepeated&&S.expandedWitness.length===3227,"Complete prior witness body.");
 const atail=split(ac.result)[1],etail=split(aa[1].result)[1];
 const namedBody=unparen(atail.slice("∃ a K e J b H,".length)),expandedBody=unparen(etail.slice("∃ a K e J b H,".length));
 const newNamed=split(namedBody)[1],newExpanded=split(expandedBody)[1];
 const expected=newNamed.replace(/NineThirteenAncestorFifth \(columnSum e J\) \(columnSum a K\)\s*\(columnSum p L\) J K/,"("+E.actualFifth+")");
 add("new_actual_full_payload_expansion",norm(expected)===norm(newExpanded),"All widths plus same four port correlations.");
 add("physical_prior_result_retained",norm(split(src[2].result)[0])===norm(src[1].result),"Width refinement retains complete physical conclusion.");
 add("all_audit_endpoints",names.every(n=>B.raw.includes("#print axioms "+n)&&B.rawAudit.includes("#print axioms P196.Direct196Nongrowth.Earlier000NineThirteenAncestorFifth."+n))&&B.actualAudit.includes("#print axioms P196.Direct196Nongrowth.Earlier000Terminal100NineThirteenAncestor.actual196000_terminal100_nine_thirteen_ancestor"),"Four public endpoints.");
 add("prior_actual_audit_namespace_opens",[...B.parentAudit.matchAll(/^open (.+)$/gm)].every(m=>B.actualAudit.includes("open "+m[1])),"Preserve prior imported namespace context.");
 add("private_helper_source_pin",identity(B.privateSupplier).computed_git_blob==="83a38dff6a69502be35cb90817e7cbe14c486be9"&&["bit_cases","selected_thirteen","active_indices","source_low_one"].every(n=>B.privateSupplier.includes("private theorem "+n)&&B.raw.includes("savedNineThirteenAncestor["+n+"]")),"Four existing private helpers used, not rewritten.");
 add("private_name_import_and_owner",B.raw.startsWith("import Lean\n")&&B.raw.includes("let supplier := `P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth")&&B.raw.includes("Lean.mkPrivateNameCore supplier (supplier ++ n.getId)"),"Existing exact module-qualified name construction.");
 add("generic_inverse_original_hypotheses",identity(B.generic).computed_git_blob==="b074a509c085e951b92e16d328cd078e86df54cb"&&B.raw.includes("growing_source_balance\n      3 (a - 3) 0 q x y hB hB8 (by decide)")&&B.raw.includes("(Nat.lt_succ_of_le hq)")&&B.raw.includes("hPrev hValue hReverse"),"A3, B4/5, p0; all source/bit bounds and original reverse quotient supplied.");
 add("four_correlated_cases_literal",E.cases==="(a = 7 ∧ q = 4 ∧ s = 11 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨\n  (a = 7 ∧ q = 13 ∧ s = 16 ∧ x = 1 ∧ z = 0 ∧ low = 1) ∨\n  (a = 8 ∧ q = 5 ∧ s = 12 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨\n  (a = 8 ∧ q = 14 ∧ s = 16 ∧ x = 1 ∧ z = 1 ∧ low = 1)","All four branches retain lowQ5/backQ4/backS5.");
 add("same_physical_delay_and_folded_maps",B.raw.includes("folded_delay_update q K 3 h3K hq.2.2.2.1")&&B.raw.includes("hMapQ 4 h4L")&&B.raw.includes("hMapS 4 h4K")&&B.raw.includes("(folded_carry_transition q K 4 h4K hq.2.2.2.1).2"),"Original Q growing and S flat index4.");
 add("L8_reflection_boundary",B.raw.includes("have hSym := hu.2.2.2.1 3 (by decide : 3 < 8)")&&B.raw.includes("change u 3 = u 4 at hSym")&&B.raw.includes("have hFour : u 4 = 13"),"Contradicts the retained7/8 input.");
 add("L9_K8_reflection_boundary",B.raw.includes("have hK8 : K = 8")&&B.raw.includes("have hSym := hq.2.2.2.1 3 (by decide : 3 < 8)")&&B.raw.includes("have hFour : q 4 = 3")&&B.raw.includes("(hQ4 : 4 ≤ q 4)"),"Exact Q reflection, not a center parity assumption.");
 add("same_old_tuple_selected_once",B.actual.includes("have hExit := hOld.1.1.1")&&B.actual.includes("have hBase := hExit.1.1.1.1")&&B.actual.includes("obtain ⟨a, K, e, J, b, H, hWitness⟩ := hBase.2")&&B.actual.includes("⟨a, K, e, J, b, H, hWitness, ?_⟩"),"Existing final witness scope preserved.");
 add("H8_derived_from_actual_JH",B.actual.includes("have hH8 : 8 ≤ H := Nat.le_of_succ_le_succ")&&B.actual.includes("(by simpa only [hJH] using hNew.2.1)"),"No new actual age/width premise.");
 add("original_G9_U13_guards_only",B.actual.includes("intro hG9 hU13")&&B.actual.includes("hHistory hProfile hU13 ((hOld.2 hG9).2 hU13)")&&!ac.header.includes("hD3")&&!ac.header.includes("hD4")&&!ac.header.includes("hpal"),"Original coordinate3, no later first-exit substitution.");
 add("no_proof_shortcuts",["raw","actual","rawAudit","actualAudit"].every(k=>!/\b(sorry|admit|native_decide|axiom|by_contra)\b/.test(B[k])),"No admission/custom axiom/unsupported tactic.");
 return{schema:"p196.g9-matched-ancestor-independent-first.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API":"OBSERVATIONS_WITH_FAILURES",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,native_calls:0,parser_calls:0,enumeration_calls:0,qualification:"Independent source/API review; no supplier proof replay or native acceptance."};
}
