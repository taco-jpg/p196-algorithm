function checkG9UpperPeer(i,U,H){
const C=[];const add=(n,p)=>C.push({name:n,pass:!!p}),eq=(a,b)=>U.norm(a)===U.norm(b);
const S=Object.fromEntries(Object.entries(i.selected).map(([k,v])=>[k,v.text]));
const sn="zero_one_reverse_one_zero_zero",gn="physical_ninth_upper_state_profile",pn="physical_nine_upper_ninth_ports",an="actual196000_terminal100_nine_upper_ninth";
const sd=U.decl(S.Scalar,sn),gd=U.decl(S.Physical,gn),pd=U.decl(S.Physical,pn),ad=U.decl(S.Actual,an);
const sa=U.examples(S.ScalarAudit),pa=U.examples(S.PhysicalAudit),aa=U.examples(S.ActualAudit);
const parent=U.decl(i.suppliers.parent_actual.text,"actual196000_terminal100_nine_seven_eighteen_ninth"),pex=U.examples(i.suppliers.parent_actual_audit.text)[1];
const pp=U.decl(i.suppliers.parent_physical.text,"physical_seven_eighteen_ninth_ports"),ppe=U.examples(i.suppliers.parent_physical_audit.text)[1];
const ow=U.witness(U.conj(parent.result)[1]),oew=U.witness(U.conj(pex.result)[1]),nw=U.witness(U.conj(ad.result)[1]),neww=U.witness(U.conj(aa[1].result)[1]);
function count(h){let d=0,a=0,n=0;for(let j=0;j<h.length;j++){if(h[j]==="("){if(d++===0)a=j+1;}else if(h[j]===")"){if(--d===0)n+=h.slice(a,j).split(":")[0].trim().split(/\s+/).length;}}return n;}
function definition(s,n){const a=s.indexOf("def "+n+" "),b=s.indexOf(": Prop :=",a);if(a<0||b<0)throw Error("missingdefinition "+n);const tail=s.slice(b+9),end=tail.search(/\n(?:theorem|def|private theorem|#print|end )/);return{binders:s.slice(a+("def "+n).length,b).trim(),body:tail.slice(0,end<0?undefined:end).trim()};}
const P=definition(S.Scalar,"NinthUpperProfile"),T=definition(S.Physical,"NinthUpperState"),N=definition(S.Physical,"NineUpperNinthPorts");
const pl="(fun "+P.binders+" =>\n"+P.body+")",tl="(fun "+T.binders+" =>\n"+T.body+")";
const expand=(s)=>s.replaceAll("NinthUpperState u L i","("+tl+" u L i)").replaceAll("NinthUpperState u L 9","("+tl+" u L 9)")
 .replace(/NinthUpperProfile ((?:\(u i\)|\(u 9\))[\s\S]*?\(carry r \(L - (?:\(i \+ 1\)|10)\)\))/g,(_m,args)=>"("+pl+" "+args+")");
const nl="(fun "+N.binders+" =>\n"+expand(N.body)+")";
add("six_complete_selected_hash_size_identities",Object.values(i.selected).every(v=>{const h=H.identity(v.text);return h.computed_git_blob===v.git_blob&&h.sha256===v.sha256&&h.bytes===v.bytes;}));
add("all_supplied_full_body_identities",Object.values(i.suppliers).filter(v=>typeof v==="object").every(v=>H.identity(v.text).computed_git_blob===(v.identity?.git_blob||v.git_blob)));
add("four_public_endpoints_eight_examples",(S.Scalar.match(/^theorem /gm)||[]).length===1&&(S.Physical.match(/^theorem /gm)||[]).length===2&&(S.Actual.match(/^theorem /gm)||[]).length===1&&sa.length===2&&pa.length===4&&aa.length===2);
add("full14_8_19_21_input_counts",JSON.stringify([sd,gd,pd,ad].map(x=>count(x.header)))===JSON.stringify([14,8,19,21]));
add("scalar_complete_named_type",eq(sd.type,sa[0].type));
add("scalar_complete_expanded_type",eq(sd.header,sa[1].header)&&eq(P.body,sa[1].result));
add("generic_complete_named_type",eq(gd.type,pa[0].type));
add("generic_complete_expanded_type",eq(expand(gd.header),pa[1].header)&&eq(expand(gd.result),pa[1].result));
add("physical_complete_named_type",eq(pd.type,pa[2].type));
add("physical_complete_expanded_header",eq(ppe.header+"\n    (hcU : carry u L = 0)\n    (hcV : carry (nextColumns u L) L = 0)",pa[3].header));
add("whole_previous_physical_named_result",U.strip(U.conj(pd.result)[0])===U.strip(pp.result));
add("whole_previous_physical_expanded_result",U.strip(U.conj(pa[3].result)[0])===U.strip(ppe.result));
add("physical_new_expanded_result",eq(U.conj(pd.result)[1].replace("NineUpperNinthPorts u L","("+nl+" u L)"),U.conj(pa[3].result)[1]));
add("actual_complete_named_type",eq(ad.type,aa[0].type));
add("original21_header_literal",ad.header===parent.header&&aa[1].header===pex.header);
add("whole32353_source_parent_literal",parent.result.length===32353&&U.strip(U.conj(ad.result)[0])===U.strip(parent.result));
add("whole126032_expanded_parent_literal",pex.result.length===126032&&U.strip(U.conj(aa[1].result)[0])===U.strip(pex.result));
add("same_existential_binders",nw.binders===ow.binders&&neww.binders===oew.binders);
add("whole3550_same_named_witness_literal",ow.body.length===3550&&U.strip(U.conj(nw.body)[0])===U.strip(ow.body));
add("whole12230_same_expanded_witness_literal",oew.body.length===12230&&U.strip(U.conj(neww.body)[0])===U.strip(oew.body));
add("new_actual_guard_and_profile_expansion",eq(U.conj(nw.body)[1].replace("NineUpperNinthPorts (columnSum p L) L","("+nl+" (columnSum p L) L)"),U.conj(neww.body)[1]));
add("generic_state_has_only_low01_reverse100",eq(T.body,"let v := nextColumns u L let r := nextColumns v L carry u i = 0 ∧ carry v i = 1 ∧ carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0"));
add("generic_uses_exact_same_active_reflection",S.Physical.includes("have hIndex : L - 1 - i = L - (i + 1)")&&S.Physical.includes("hA hB hC hUV hVR"));
add("two_flat_modes_only_no_R_mode_needed",!gd.header.includes("hcR")&&gd.header.includes("(hi : i < L)"));
add("scalar_no_unneeded_z_bound_and_cz_guard",!sd.header.includes("(hz")&&sd.header.includes("(hC : 0 = (c + z) / 10)")&&P.body.includes("c + z ≤ 9"));
add("three_profile_arms_preserved",P.body.includes("a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0")&&P.body.includes("10 ≤ a ∧ a ≤ 12")&&P.body.includes("a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0"));
add("exact_old_port_definition_used",i.suppliers.seventh_ports.text.includes("9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9")&&i.suppliers.seventh_ports.text.includes("carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0"));
add("old_eighth_U9_from_same_supplier",i.suppliers.eighth_ports.text.includes("u 8 = 9 ∧")&&S.Physical.includes("have hU8 : u 8 = 9 := hEighth.1"));
add("original_width_chain_before_index9",S.Physical.includes("have hLK : L = K + 1 := hHistory.2.2.1")&&S.Physical.includes("have hKJ : K = J := hHistory.2.2.2.1")&&S.Physical.indexOf("have h9L : 9 < L")<S.Physical.indexOf("have hUReverse8"));
add("ordinary_V7_derived_not_assumed",S.Physical.includes("have hVR7Nine : 9 = (9 + carry v 7) % 10 + 9")&&S.Physical.includes("have hVL7 : carry v 7 = 1 := by omega"));
add("no_ordinary_R9_claim",!T.body.includes("carry r i")&&!N.body.includes("carry r 9"));
const bw=U.proj(ow.body,Array(12).fill(1));
add("same_actual_canonical_base_projection",bw.includes("Canonical (orbit 196 (T - 7)) a K")&&bw.includes("AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L")&&bw.includes("nextColumns (columnSum b H) H i = columnSum e J i"));
add("same_actual_seventh_ports_projection",U.proj(ow.body,[1,1,2]).includes("NineSevenTwelveSuccessorPorts")&&S.Actual.includes("hWitness.1.1.2 hG9 hU13 hG4 hU6")&&S.Actual.includes("hPrevious.2.2"));
add("parent_reused_without_proof_copy",S.Physical.includes("have hOld := physical_seven_eighteen_ninth_ports")&&S.Actual.includes("have hOld := actual196000_terminal100_nine_seven_eighteen_ninth"));
add("no_new_actual_D3_D4_or_palindrome",!ad.header.includes("hD3")&&!ad.header.includes("hD4")&&!ad.header.includes("hpal")&&ad.header.includes("hD2"));
add("explicit_audit_namespaces",S.PhysicalAudit.includes("open P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar")&&S.PhysicalAudit.includes("open P196.Direct196Nongrowth.Earlier000NineUpperNinthPhysical")&&S.ActualAudit.includes("open P196.Direct196Nongrowth.Earlier000NineUpperNinthScalar"));
add("all_public_axiom_prints",S.ScalarAudit.includes("#print axioms "+sn)&&[gn,pn].every(n=>S.PhysicalAudit.includes("#print axioms "+n))&&S.ActualAudit.includes("#print axioms "+an));
add("no_admission_native_solver_or_gate_disable",["Scalar","Physical","Actual"].every(k=>!(/\b(sorry|admit|axiom|native_decide)\b/.test(S[k])))&&!S.Physical.includes("maxHeartbeats 0"));
return{schema:"p196-g9-upper-ninth-independent-first.v1",checks:C,counts:{passed:C.filter(x=>x.pass).length,total:C.length},native_calls:0,parser_calls:0,enumeration_calls:0,provider_reproofs:0};
}
