function reviewSixTen(i,U,H){
const C=[],add=(n,p)=>C.push({name:n,pass:!!p}),eq=(a,b)=>U.norm(a)===U.norm(b);
const names=i.selection.modules.map(m=>m.endpoint);
function readAudit(s,n){
const re=new RegExp(":=\\n  ((?:[A-Za-z0-9_]+\\.)*"+n+") ","g");
return U.examples(s.replace(re,":= by\n  exact $1 "));
}
function count(h){let dep=0,st=0,n=0;for(let k=0;k<h.length;k++){if(h[k]==="("){if(dep===0)st=k+1;dep++;}else if(h[k]===")"){dep--;if(dep===0)n+=h.slice(st,k).split(":")[0].trim().split(/\s+/).length;}}return n;}
const ds=i.modules.map((m,j)=>U.decl(m.source.text,names[j])),as=i.modules.map((m,j)=>readAudit(m.audit.text,names[j]));
const p=U.decl(i.parent.source.text,"actual196000_terminal100_ten_one_six_next"),pa=U.examples(i.parent.audit.text);
const actual=i.modules[3].source.text,ancestor=i.modules[1].source.text,physical=i.modules[2].source.text;
const fifth=U.proj(p.result,[1,1,1,1]),anc=U.proj(fifth,[2,1]),wit=U.witness(U.conj(anc)[1]);
const same=U.conj(wit.body)[0],one=U.conj(wit.body)[1];
add("eight_selected_exact_identities",i.modules.every((m,j)=>H.identity(m.source.text).computed_git_blob===i.selection.modules[j].source.git_blob&&H.identity(m.audit.text).computed_git_blob===i.selection.modules[j].audit.git_blob));
add("four_public_endpoints_five_complete_examples",i.modules.every(m=>(m.source.text.match(/^theorem /gm)||[]).length===1)&&as.reduce((n,a)=>n+a.length,0)===5);
add("full_input_counts_17_13_14_23",JSON.stringify(ds.map(d=>count(d.header)))===JSON.stringify([17,13,14,23]));
for(let j=0;j<4;j++)add("complete_named_audit_type_"+j,eq(ds[j].type,as[j][0].type));
add("original23_header_literal",ds[3].header===p.header);
add("complete_parent_named_conclusion_literal",U.strip(U.conj(ds[3].result)[0])===U.strip(p.result));
add("complete_parent_expanded_conclusion_literal",U.strip(U.conj(as[3][1].result)[0])===U.strip(pa[1].result));
add("new_actual_delta_literal_in_expanded_audit",U.conj(as[3][1].result)[1]===U.conj(ds[3].result)[1]);
add("same_old_canonical_witness_selected_once",actual.includes(":= hAncestor.2")&&U.proj(same,[1,1,1]).includes("Canonical (orbit 196 (T - 7)) a K")&&!U.conj(ds[3].result)[1].includes("∃"));
add("same_Q5_4_case_and_original_ports",one.includes("columnSum p L 5 = 10 ∧ columnSum a K 5 = 4")&&one.includes("carry (columnSum a K) (K - 5) = 0 ∧ carry (columnSum a K) 6 = 0"));
add("original_widths_K9_L10_present",U.conj(same)[1].includes("8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L")&&actual.includes("hRefined.2.1.2.2.1")&&actual.includes("hRefined.2.1.2.2.2"));
add("same_growing_Q_history_map_and_width",actual.includes("hLK, _hKJ, hMapQ")&&actual.includes("have hQGrow : carry q K = 1 := hQ.1")&&actual.includes("hMapQTyped : ∀ i, i < L → nextColumns q K i = u i"));
add("accepted_growing_API_namespace_exact",H.identity(i.suppliers.growing.text).computed_git_blob==="b074a509c085e951b92e16d328cd078e86df54cb"&&i.suppliers.growing.text.includes("namespace Actual196BSecondNongrowingRootOneGrowingRestriction")&&ancestor.includes("open Actual196BSecondNongrowingRootOneGrowingRestriction")&&!ancestor.includes("open P196.Actual196"));
add("both_interior_balance_calls_exact",ancestor.includes("growing_source_balance 4 1 0 (q 6)")&&ancestor.includes("growing_source_balance 1 8 (carry q (K - 6)) (q 7)"));
add("A1_output_bound_reused",ancestor.includes("growing_output_bounds 1 (carry q (K - 6)) (u 7) (q 7)")&&ancestor.includes("exact hBounds.2"));
add("ancestor_active_indices_and_inner_K8_guards",ds[1].header.includes("8 ≤ K")&&ancestor.includes("(hq.2.2.1 7 h7K)")&&ancestor.includes("(K - 8) (Nat.sub_le K 8)"));
add("ordinary010_derived_from_same_5_12_5_rows",ds[2].header.includes("(hU6 : u 6 = 5)")&&ds[2].header.includes("6 = 12")&&ds[2].header.includes("6 = 5")&&physical.includes("have hUL7 : carry u 7 = 0")&&physical.includes("have hVL7 : carry v 7 = 1")&&physical.includes("have hRL7 : carry r 7 = 0"));
add("three_original_nongrowing_modes_and_typed_aliases",physical.includes("have hcV0 : carry v L = 0 := hcV")&&physical.includes("have hcR0 : carry r L = 0 := hcR")&&physical.includes("next_column_no_overflow u L 7")&&physical.includes("next_column_no_overflow v L 7")&&physical.includes("next_column_no_overflow r L 7"));
add("reflected110_to_next_reflected110_index8",ds[2].header.includes("(L - 7) = 1")&&ds[2].header.includes("(L - 7) = 0")&&ds[2].result.includes("carry u (L - 8) = 1 ∧ carry v (L - 8) = 1")&&physical.includes("hA hB hC hAB hBC hCG"));
add("scalar_bound_comes_from_same_Q",actual.includes("hBounds.2.2.1")&&physical.includes("    hUpper\n"));
add("old_actual_sixth_port_selection_exact",U.conj(p.result)[1].includes("rawG 6 = 10 ∧ u 6 = 5 ∧ v 6 = 12 ∧ r 6 = 5")&&actual.includes("rcases hSix.2.2 with hSmall | hTen"));
add("fifth_g6_selects_only_u10_in_existing_cases",i.suppliers.acceptedScalar.text.includes("u = 10 ∧ v = 1 ∧ r = 3 ∧ g = 6")&&actual.includes("unfold OneMatchedFifthCases at hRowsSix"));
add("actual_G7_uses_original_map_and_W_equals_L",actual.includes("have hWL : W = L := hPrevious.1.1.1.1")&&actual.includes("hPrevious.1.1.1.2.1 7 h7W")&&actual.includes("rw [hMapG7] at hResult"));
add("actual_delta_no_new_terminal_low_or_witness_input",count(ds[3].header)===count(p.header)&&!U.conj(ds[3].result)[1].includes("columnSum d")&&!U.conj(ds[3].result)[1].includes("Canonical"));
add("all_axiom_prints_retained",i.modules.every((m,j)=>m.audit.text.includes("#print axioms "+i.selection.modules[j].module+"."+names[j])));
add("no_admission_or_disabled_gate",i.modules.every(m=>!(/\b(sorry|admit|native_decide|axiom)\b/.test(m.source.text)))&&i.modules.every(m=>!/set_option\s+.*(?:linter|warningAsError)/.test(m.source.text)));
return{schema:"p196-g1-six-ten-independent-first.v1",checks:C,counts:{passed:C.filter(x=>x.pass).length,total:C.length},direct_term_audit_reader:"Only the three exact direct application proof separators are normalized in the text observer; selected audit bytes remain unchanged.",native_calls:0,parser_calls:0,enumeration_calls:0,provider_reproofs:0};
}
