function(v,hash,e){
 const c=[];const ck=(name,pass,detail)=>c.push({name,pass:!!pass,...(detail?{detail}:{})});
 const s=v.bodies.raw,a=v.bodies.actual,ra=v.bodies.raw_audit,aa=v.bodies.actual_audit;
 const contract=(text,n)=>{let i=text.indexOf("theorem "+n);i=text.indexOf("\n",i)+1;return text.slice(i,text.indexOf(" := by\n",i));};
 const examples=text=>[...text.matchAll(/^example\n/gm)].map(m=>{let i=m.index+8;return text.slice(i,text.indexOf(" :=\n",i));});
 const head=(t,actual)=>{let m=actual?"    (hD2 : columnSum d Z 2 ≤ 9) :\n":"    (hS4 : 12 ≤ nextColumns b H 4 ∧ nextColumns b H 4 ≤ 18) :\n";let i=t.indexOf(m);if(i<0)throw Error("header");return t.slice(0,i+m.length);};
 const slots=t=>{let d=0,j=0,n=0;for(let i=0;i<t.length;i++){if(t[i]==="("){if(!d)j=i+1;d++;}else if(t[i]===")"){d--;if(!d){let z=t.slice(j,i),k=z.indexOf(":");if(k>=0)n+=z.slice(0,k).trim().split(/\s+/).length;}}}return n;};
 const rt=contract(s,"growing_ten_eleven_ancestor_fifth"),at=contract(a,"actual196000_terminal100_ten_eleven_growing_ancestor"),rEx=examples(ra),aEx=examples(aa);
 for(const [body,record,name]of[[s,v.selection[0].source,"raw"],[ra,v.selection[0].audit,"raw_audit"],[a,v.selection[1].source,"actual"],[aa,v.selection[1].audit,"actual_audit"]])ck(name+"_identity",hash(body).git_blob===record.git_blob);
 ck("raw_full7_slots",slots(head(rt,false))===7);
 ck("actual_full21_slots",slots(head(at,true))===21);
 ck("complete_raw_named_import",rEx.length===2&&rEx[0]===rt);
 ck("complete_actual_named_import",aEx.length===2&&aEx[0]===at);
 ck("all_expanded_headers",slots(head(rEx[1],false))===7&&head(aEx[1],true)===head(at,true));
 ck("original21_literal_header",head(at,true)===e.parameters);
 ck("entire_prior_result_literal",a.includes(e.old_result)&&aa.includes(e.expanded_old_result));
 ck("entire_same_witness_literal",a.includes(e.old_witness)&&aa.includes(e.expanded_old_witness));
 ck("final_witness_contains_previous_conditional",e.expanded_old_witness.includes("columnSum a K 4 = 17 ∨ columnSum a K 4 = 18")&&e.expanded_old_witness.includes("q = 17"));
 ck("no_new_global_or_terminal_premise",!/\(hD3\b|\(hD4\b|\(hpal\b|\(hAge\b/.test(head(at,true)));
 ck("same_original_witness_selection",a.includes("obtain ⟨a, K, e, J, b, H, hWitness⟩ := hOld.2")&&a.includes("refine ⟨hOld, a, K, e, J, b, H, hWitness, ?_⟩"));
 ck("raw_entire_growing_contract_retained",rt.includes("FiveSevenFourGrowingIncoming b H ∧ TenElevenGrowingPorts b H"));
 for(const p of v.accepted_providers)ck("accepted_supplier_"+p.module,hash(p.source_body).git_blob===p.members.source.identity.git_blob);
 ck("same_private_supplier_and_exact_names",s.includes("let supplier := `P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction")&&s.includes("Lean.mkPrivateNameCore supplier (supplier ++ n.getId)")&&s.includes("savedElevenAncestor[eleven_after_two]")&&s.includes("savedElevenAncestor[eleven_after_eleven]"));
 ck("no_private_supplier_reproof",!/(?:private )?theorem eleven_after_two\b|(?:private )?theorem eleven_after_eleven\b/.test(s));
 ck("generic_interior_inverse_reused",s.includes("growing_source_balance\n      9 (s - 9) p a x y"));
 ck("generic_next_bound_reused",s.includes("growing_output_bounds\n    (nextColumns b H 4 - 9)"));
 ck("active_same_physical_indices",s.includes("folded_carry_transition b H 3 h3")&&s.includes("folded_carry_transition b H 4 h4")&&s.includes("folded_delay_update b H 4 h4")&&s.includes("folded_emission_overflow b H 5 h5"));
 ck("same_width_reflection_cases",a.includes("change s 4 = s 2 at hReflection")&&a.includes("change s 4 = s 3 at hReflection")&&a.includes("hS.2.2.2.2.1 hAncestor.1 hSRange.1"));
 ck("exact_actual_width_conclusion",at.includes("(8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L)"));
 ck("same_actual_fifth_sixth_maps",a.includes("hMapB 4 h4J")&&a.includes("hMapB 5 h5J")&&a.includes("hPorts.2.2.2.2.2.2.2.2.2.2.2"));
 ck("full_expanded_ports_literal",ra.includes(e.expanded_ports)&&aa.includes(e.expanded_ports)&&ra.includes(e.expanded_growing));
 ck("full_boundary_alternatives_literal",ra.includes(e.boundary)&&aa.includes(e.boundary));
 ck("public_solver_zero",![s.slice(s.indexOf("theorem growing_ten_eleven_ancestor_fifth")),a.slice(a.indexOf("theorem actual196000_terminal100_ten_eleven_growing_ancestor"))].some(x=>/\bomega\b/.test(x)));
 ck("no_placeholder_axiom_unsafe",![s,a,ra,aa].some(x=>/\bsorry\b|\badmit\b|^\s*(axiom|unsafe)\b/m.test(x.replace(/\/-[\s\S]*?-\//g,""))));
 ck("exact_precompile_cast_delta",s===v.raw_first_body.replace("private theorem active_five","private theorem strict_bit (x : Nat) (hx : x ≤ 1) : x < 2 := by omega\n\nprivate theorem active_five").replace("(b 5) (carry b (H - 5)) (by omega) (by omega) hPrevious5 hValue5","(b 5) (carry b (H - 5))\n    (strict_bit (carry b (H - 4)) hy) (strict_bit (carry b (H - 5)) hz)\n    hPrevious5 hValue5"));
 const boundaryRows=[];let bad=0;
 for(let av=0;av<=18;av++)for(let p=0;p<2;p++)for(let x=0;x<2;x++)for(let y=0;y<2;y++){
  if(p!==Math.floor((9+9*p+x)/10)||x!==Math.floor((av+y)/10)||18!==(av+p)%10+(9+9*p+x)%10)continue;
  const ok=av===9+9*x&&Math.floor((av+p)/10)===x&&((p===0&&x===0&&av===9&&y===0)||(p===1&&x===1&&av===18));boundaryRows.push({a:av,p,x,y,matched:ok});if(!ok)bad++;
 }
 ck("new_boundary18_arithmetic_check",boundaryRows.length===3&&bad===0);
 return {schema:"p196.ten-eleven-growing-ancestor-author-first.v1",scope:"SOURCE_API_ONLY",checks:c,passed:c.filter(x=>x.pass).length,total:c.length,new_boundary_check:{qualification:"Only the newly required boundary18 scalar inputs were checked. Existing private eleven suppliers and accepted general inverse/bound were not re-enumerated. No actual196 witness or Lean acceptance follows.",rows:boundaryRows},native_calls:0,lean_parser_calls:0};
}
