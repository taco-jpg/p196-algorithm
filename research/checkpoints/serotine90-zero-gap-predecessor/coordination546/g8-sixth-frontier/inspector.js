function checkG8Frontier(i,U,H,expand){
const C=[];const add=(n,p)=>C.push({name:n,pass:!!p});
const S=Object.fromEntries(Object.entries(i.selected).map(([k,v])=>[k,v.text]));
const eq=(a,b)=>U.norm(a)===U.norm(b);
const scNames=["two_flat_one_middle_high_values","eight_next_bad_terminal","small_zero_reverse_sixth_rows"];
const phNames=["physical_ten_eight_eight_terminal_sixth","physical_ten_eight_eight_small_sixth"];
const an="actual196000_terminal100_ten_eight_eight_sixth_frontier";
const sc=scNames.map(n=>U.decl(S.Scalar,n)),sa=U.examples(S.ScalarAudit);
const ph=phNames.map(n=>U.decl(S.Physical,n)),pa=U.examples(S.PhysicalAudit);
const ad=U.decl(S.Actual,an),aa=U.examples(S.ActualAudit);
const old=U.decl(i.parent.source.text,"actual196000_terminal100_ten_eight_eight_sixth_ancestors"),oldEx=U.examples(i.parent.audit.text)[1];
const ow=U.witness(U.conj(old.result)[1]),oew=U.witness(U.conj(oldEx.result)[1]),nw=U.witness(U.conj(ad.result)[1]),newExW=U.witness(U.conj(aa[1].result)[1]);
function binderCount(h){let depth=0,start=-1,total=0;for(let k=0;k<h.length;k++){if(h[k]==="("){if(depth===0)start=k+1;depth++;}else if(h[k]===")"){depth--;if(depth===0){const b=h.slice(start,k),c=b.indexOf(":");if(c<0)throw Error("binder colon");total+=b.slice(0,c).trim().split(/\s+/).length;}}}return total;}
function defBody(s,n){const a=s.indexOf("def "+n);if(a<0)throw Error("missingdef");const st=s.indexOf(":=",a)+2;const tail=s.slice(st);const re=/\n(?:theorem|def|private theorem|#print|end )/g;const m=re.exec(tail);return tail.slice(0,m?m.index:undefined).trim();}
add("six_selected_complete_identities",Object.values(i.selected).every(v=>H.identity(v.text).computed_git_blob===v.git_blob&&H.identity(v.text).sha256===v.sha256&&H.identity(v.text).bytes===v.bytes));
add("six_public_endpoints_ten_full_examples",(S.Scalar.match(/^theorem /gm)||[]).length===3&&(S.Physical.match(/^theorem /gm)||[]).length===2&&(S.Actual.match(/^theorem /gm)||[]).length===1&&sa.length===4&&pa.length===4&&aa.length===2);
add("full_input_counts_10_16_19_10_11_23",JSON.stringify([...sc,...ph,ad].map(x=>binderCount(x.header)))===JSON.stringify([10,16,19,10,11,23]));
for(let j=0;j<3;j++)add("complete_scalar_named_"+j,eq(sc[j].type,sa[j].type));
add("complete_scalar_expanded_five_rows",eq(sa[3].header,sc[2].header)&&eq(U.strip(U.conj(sa[3].result)[0]),i.definitions.SmallZeroReverseSixthRows.body)&&eq(U.conj(sa[3].result)[1],U.conj(sc[2].result)[1]));
for(let j=0;j<2;j++){add("complete_physical_named_"+j,eq(ph[j].type,pa[2*j].type));add("complete_physical_expanded_"+j,eq(expand(ph[j].header,i.definitions),pa[2*j+1].header)&&eq(expand(ph[j].result,i.definitions),pa[2*j+1].result));}
add("complete_actual_named",eq(ad.type,aa[0].type));
add("original23_header_literal",ad.header===old.header&&aa[1].header===oldEx.header);
add("whole12437_named_parent_literal",old.result.length===12437&&U.strip(U.conj(ad.result)[0])===U.strip(old.result));
add("whole56745_expanded_parent_literal",oldEx.result.length===56745&&U.strip(U.conj(aa[1].result)[0])===U.strip(oldEx.result));
add("same_exists_binders",nw.binders===ow.binders&&newExW.binders===oew.binders);
add("whole2941_same_named_witness_literal",ow.body.length===2941&&U.strip(U.conj(nw.body)[0])===U.strip(ow.body));
add("whole13023_same_expanded_witness_literal",oew.body.length===13023&&U.strip(U.conj(newExW.body)[0])===U.strip(oew.body));
add("whole_new_actual_branch_expanded",eq(expand(U.conj(nw.body)[1],i.definitions),U.conj(newExW.body)[1]));
add("new_definition_bodies_exact",eq(defBody(S.Scalar,"SmallZeroReverseSixthRows"),i.definitions.SmallZeroReverseSixthRows.body)&&eq(defBody(S.Physical,"TenEightEightTerminalSixth"),i.definitions.TenEightEightTerminalSixth.body)&&eq(defBody(S.Physical,"TenEightEightSmallSixth"),i.definitions.TenEightEightSmallSixth.body));
add("whole_previous_terminal_result_retained",i.definitions.TenEightEightTerminalSixth.body.includes("(TenEightTerminalResult g N ∧ g 6 ≠ 9) ∧")&&S.Physical.includes("have hOld := physical_ten_eight_eight_not_nine"));
add("whole_previous_upper_result_retained",i.definitions.TenEightEightSmallSixth.body.includes("TenEightEightUpstream u L ∧")&&S.Physical.includes("have hSaved := hPrior"));
add("high17_supplier_reused",S.Scalar.includes("exact two_flat_one_high_values e b d x y hx hy (Or.inl h17) hEB hBD")&&!S.Scalar.includes("theorem two_flat_one_high_values")&&i.suppliers.oldScalar.text.includes("theorem two_flat_one_high_values"));
add("exact_existing_private_helpers_reused",S.Physical.includes("oldEightPhysical[eight_terminal_values]")&&S.Physical.includes("oldEightPhysical[twelve_bit_division]")&&i.suppliers.oldPhysical.text.includes("private theorem eight_terminal_values")&&i.suppliers.oldPhysical.text.includes("private theorem twelve_bit_division")&&!S.Physical.includes("private theorem eight_terminal_values")&&!S.Physical.includes("private theorem twelve_bit_division"));
add("original_private_module_name",S.Physical.includes("let supplier := \x60P196.Direct196Nongrowth.Earlier000TenEightEightPhysical")&&S.Physical.includes("Lean.mkPrivateNameCore supplier (supplier ++ n.getId)"));
add("active_index6_from_original_width7",S.Physical.includes("have h6N : 6 < N := Nat.lt_of_lt_of_le (by decide : 6 < 7) hN")&&S.Physical.includes("have h6L : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL"));
add("terminal_original_widths_N_Nplus1_Nplus1",i.definitions.TenEightEightTerminalSixth.body.includes("let e := nextColumns g N\n  let b := nextColumns e (N + 1)\n  let d := nextColumns b (N + 1)"));
add("terminal_ordinary011_and_reflected_shift",S.Physical.includes("have hGL6 : carry g 6 = 0")&&S.Physical.includes("have hEL6 : carry e 6 = 1")&&S.Physical.includes("have hBL6 : carry b 6 = 1")&&S.Physical.includes("have hGB6 : carry g (N - 6) = (g 6 + carry g (N - 7)) / 10"));
add("same_upper_ordinary011_from_parent",i.definitions.TenEightEightUpstream.body.includes("carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1")&&S.Physical.includes("hSmall hUV6 hVR6 hRG6 hBad.1 hBad.2.1 hBad.2.2.1 hBad.2.2.2 hZero"));
add("same_parent_zero_case_port",U.conj(ow.body)[1].includes("(columnSum p L) 6 = 0 → carry (columnSum p L) (L - 7) = 1")&&S.Actual.includes("hAncestorSixth.2.2.2"));
add("actual_all_low_is_old_original_result",U.proj(old.result,[1,1,1,1,1,1,1,1,1,1,1,2,2,2,1]).includes("∀ i, i < Z → columnSum d Z i ≤ 9")&&S.Actual.includes("exact hAllLow 6 h6Z"));
add("same_actual_G6_and_D6_original_maps",S.Actual.includes("hPrevious.1.1.1.2.1 6 h6W")&&S.Actual.includes("hPrevious.2.1.2.2.1 6 h6Z")&&S.Actual.includes("hPrevious.1.1.1.1")&&S.Actual.includes("hPrevious.2.1.2.1"));
add("actual_selected_witness_once",S.Actual.includes("obtain ⟨a, K, e, J, b, H, hSame, hSixth⟩ := hOld.2")&&S.Actual.includes("⟨hSame, hSixth⟩"));
add("five_correlated_rows_and_next_low000",i.definitions.SmallZeroReverseSixthRows.body.split("∨").length===5&&i.definitions.TenEightEightSmallSixth.body.includes("carry u 7 = 0 ∧ carry v 7 = 0 ∧ carry r 7 = 0"));
add("selected_audit_cleanup_exact",i.history.original_physical_audit.text.replace("open P196.Direct196Nongrowth.TerminalTenOrdinaryFourthPorts\n","")===S.PhysicalAudit);
add("required_imported_audit_namespaces",S.PhysicalAudit.includes("open DecimalDigits FoldedDecimal NormalizationBridge")&&S.ActualAudit.includes("open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical")&&S.ActualAudit.includes("open P196.Direct196Nongrowth.Earlier000TenEightEightSixthFrontierScalar")&&S.ActualAudit.includes("open P196.Direct196Nongrowth.Earlier000TenEightEightSixthFrontierPhysical"));
add("all_public_axiom_prints",scNames.every(n=>S.ScalarAudit.includes("#print axioms "+n))&&phNames.every(n=>S.PhysicalAudit.includes("#print axioms "+n))&&S.ActualAudit.includes("#print axioms "+an));
add("no_admission_native_solver_or_gate_change",["Scalar","Physical","Actual"].every(k=>!(/\b(sorry|admit|native_decide|axiom)\b/.test(S[k])))&&!S.Actual.includes("set_option maxHeartbeats 0"));
return{schema:"p196-g8-sixth-frontier-first-author-comparison.v1",checks:C,counts:{passed:C.filter(x=>x.pass).length,total:C.length},native_calls:0,parser_calls:0,enumeration_calls:0,provider_reproofs:0};
}
