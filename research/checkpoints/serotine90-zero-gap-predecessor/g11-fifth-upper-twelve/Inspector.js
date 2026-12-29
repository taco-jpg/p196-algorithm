function inspectG11Upper(I){
 const raw=I.bodies.raw.body,act=I.bodies.actual.body,ra=I.bodies.raw_audit.body,aa=I.bodies.actual_audit.body;
 const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 function header(s,n){const p=s.indexOf("theorem "+n),a=p+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(p<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("({[".includes(h[i]))d++;if(")}]".includes(h[i]))d--;if(h[i]===":"&&d===0)return{parameters:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("split");}
 function count(h){const p=split(h).parameters;let d=0,start=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)start=i+1;d++;}if(p[i]===")"){d--;if(d===0){const b=p.slice(start,i);n+=b.slice(0,b.indexOf(":")).trim().split(/\s+/).length;}}}return n;}
 function examples(s){return [...s.matchAll(/^example/gm)].map(m=>{const a=m.index+7;return s.slice(a,s.indexOf(" :=\n",a));});}
 function proof(s,n){const h=header(s,n),a=s.indexOf("theorem "+n)+("theorem "+n).length+h.length;const rest=s.slice(a);const m=/\n(?:private )?(?:theorem|def) |\n#print axioms|\nend /.exec(rest);return m?rest.slice(0,m.index):rest;}
 const names=["thirteen_output_reverse_zero","physical_eleven_fifth_upper_twelve","actual196000_terminal100_eleven_fifth_upper_twelve"];
 const hs=[header(raw,names[0]),header(raw,names[1]),header(act,names[2])],rs=examples(ra),as=examples(aa);
 ck("three_complete_arities",JSON.stringify(hs.map(count))==="[12,8,21]",hs.map(count));
 ck("all_four_imported_contracts",rs.length===2&&as.length===2);
 ck("raw_full12_contract",hs[0]===rs[0]);
 ck("raw_full8_contract",hs[1]===rs[1]);
 ck("actual_named_full21_contract",hs[2]===as[0]);
 const parent=header(I.bodies.parent_actual.body,"actual196000_terminal100_ten_eleven_growing_ancestor"),p=split(parent),n=split(hs[2]);
 ck("unchanged_all21_parameters",p.parameters===n.parameters&&p.parameters===I.parameters21,p.parameters.length);
 ck("whole_named_parent_literal",p.result.trim()===I.original_parent_result&&n.result.startsWith("\n    ("+I.original_parent_result+") ∧"),I.original_parent_result.length);
 const oldAudit=examples(I.bodies.parent_audit.body);
 ck("prior_expanded_parent_exact",split(oldAudit[1]).result.trim()===I.expanded_parent_result,I.expanded_parent_result.length);
 ck("actual_expanded_full21_contract",as[1]===hs[2].replace(I.original_parent_result,I.expanded_parent_result));
 ck("no_new_D3_D4_palindrome_or_age_input",!n.parameters.includes("hD3")&&!n.parameters.includes("hD4")&&!n.parameters.includes("hpal")&&!n.parameters.includes("hK5"));
 ck("complete_raw_history_and_ports_retained",split(hs[0]).result.trim()==="AncestorHistory s q u J K L ∧\n    TenElevenAncestorFifth s q u J K ∧ carry u (L - 5) = 0");
 ck("complete_raw_fifth_and_zero_implication_retained",split(hs[1]).result.trim()==="TenElevenFifthResult u L 11 g4 ∧\n    (u 4 = 13 → carry u (L - 5) = 0) ∧ g4 ≤ 12");
 ck("original_thirteen_case_fields",I.bodies.ancestor_supplier.body.includes("(a = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)"));
 ck("same_existing_carry_positions",raw.includes("(u 4) (q 4) (s 4) (carry q (K - 4)) (carry q (K - 5))\n    (carry s (J - 5)) (carry q 5) hCases hU4"));
 ck("direct_public_nine_api_at_start4",raw.includes("growing_zero_low_nine_output_reverse_zero q u K L 4\n    hq hu hLK h4K hQ.1 hMapQ hQ4 hQLow5 hQBack5"));
 ck("history_width_map_order_exact",I.ancestor_history_definition.includes("L = K + 1 ∧ K = J ∧\n    (∀ i, i < L → nextColumns q K i = u i)")&&raw.includes("_hK3, _hJ3, hLK, _hKJ, hMapQ, _hMapS"));
 ck("derived_active_width_no_large_context_solver",act.includes("have hWidths := (hIncoming hCase).2.1")&&act.includes("have hK9 : 9 ≤ K := hWidths.2.2.1")&&act.includes("Nat.le_trans (by decide : 5 ≤ 9) hK9"));
 ck("same_strongest_witness",act.includes("obtain ⟨a, K, e, J, b, H, hWitness, hIncoming⟩ := hOld.2")&&act.includes("have hSelected := hWitness.2 hCase")&&act.includes("hWitness.1.1"));
 ck("same_Q_U_canonical_rows",act.includes("canonical_admissible (orbit 196 (T - 7)) a K ha")&&act.includes("canonical_admissible (orbit 196 (T - 6)) p L hp"));
 ck("original_three_balances_consumed",raw.includes("hAB : b + 20 = 2 * a + 1 + x")&&raw.includes("hBC : c = 2 * b + y")&&raw.includes("hCG : g + 20 = 2 * c + 1 + z"));
 ck("ordinary_R5_uses_exact_eleven_clause",raw.includes("obtain ⟨hCases, _hRLower, hLowR5⟩ := hEleven rfl")&&raw.includes("simpa only [hLowR5, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] using hCG"));
 ck("existing_provider_reused_without_induction",!raw.includes("induction")&&!raw.includes("ZeroLowNineState")&&!raw.includes("zero_low_nine_step_core"));
 ck("public_solver_zero",!proof(raw,names[0]).includes("omega")&&!proof(raw,names[1]).includes("omega")&&!proof(act,names[2]).includes("omega"));
 ck("no_placeholders_or_new_axioms",![raw,act,ra,aa].some(s=>/\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe|opaque)\s/m.test(s)));
 ck("all_new_axiom_commands",names.slice(0,2).every(v=>raw.includes("#print axioms "+v+"\n"))&&act.includes("#print axioms "+names[2]+"\n"));
 ck("source_options_fixed",[raw,act,ra,aa].every(s=>s.includes("set_option maxHeartbeats 300000")&&s.includes("set_option maxRecDepth 10000")));
 return{schema:"p196.g11-upper-twelve-first-source-comparison.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,lean_parser_calls:0,native_calls:0,enumeration_calls:0,provider_rebuilds:0,provider_replays:0};
}
