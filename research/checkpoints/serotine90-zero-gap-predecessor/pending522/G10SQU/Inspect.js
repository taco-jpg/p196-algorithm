function(input,hash,extra){
  const out=[];const ck=(name,pass,detail)=>out.push({name,pass:!!pass,...(detail?{detail}:{})});
  const raw=input.bodies.raw,ra=input.bodies.raw_audit,actual=input.bodies.actual,aa=input.bodies.actual_audit;
  const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"");
  const thContract=(s,n)=>{let i=s.indexOf("theorem "+n);i=s.indexOf("\n",i)+1;return s.slice(i,s.indexOf(" := by\n",i));};
  const exContracts=s=>[...s.matchAll(/^example\n/gm)].map(m=>{const i=m.index+"example\n".length;return s.slice(i,s.indexOf(" :=\n",i));});
  const header=c=>{const marker=c.includes("(hD2 :")?"    (hD2 : columnSum d Z 2 ≤ 9) :\n":"    (hU3 : u 3 = 13) (hRange : 9 ≤ u 4 ∧ u 4 ≤ 13) :\n";const k=c.indexOf(marker);if(k<0)throw Error("header delimiter");return c.slice(0,k+marker.length);};
  const count=h=>{let d=0,start=0,n=0;for(let i=0;i<h.length;i++){if(h[i]==="("){if(d===0)start=i+1;d++;}else if(h[i]===")"){d--;if(d===0){const c=h.slice(start,i),j=c.indexOf(":");if(j>=0)n+=c.slice(0,j).trim().split(/\s+/).length;}}}return n;};
  const rt=thContract(raw,"physical_ten_eleven_ancestor_fifth");
  const at=thContract(actual,"actual196000_terminal100_ten_eleven_ancestor_fifth");
  const re=exContracts(ra),ae=exContracts(aa);
  for(const [s,p,n] of [[raw,input.selection[0].source,"raw"],[ra,input.selection[0].audit,"raw_audit"],[actual,input.selection[1].source,"actual"],[aa,input.selection[1].audit,"actual_audit"]])ck(n+"_whole_identity",hash(s).git_blob===p.git_blob);
  for(const p of input.providers){ck("provider_source_"+p.module,hash(p.source_body).git_blob===(p.source?.git_blob||p.members.source.identity.git_blob));if(p.audit_body)ck("provider_audit_"+p.module,hash(p.audit_body).git_blob===(p.audit?.git_blob||p.members.audit.identity.git_blob));}
  ck("raw_full12_header",count(header(rt))===12,{slots:count(header(rt))});
  ck("actual_full21_header",count(header(at))===21,{slots:count(header(at))});
  ck("both_raw_named_complete_contracts",re.length===2&&re[0]===rt);
  ck("both_actual_named_complete_contracts",ae.length===2&&ae[0]===at);
  ck("actual_expanded_original21_header",header(ae[1])===header(at)&&header(at)===extra.original_parameters);
  ck("raw_expanded_full12_header",count(header(re[1]))===12);
  ck("entire_original21_parent_result_literal",actual.includes(extra.old_result)&&aa.includes(extra.expanded_old_result));
  ck("entire_same_selected_witness_literal",actual.includes(extra.old_witness)&&aa.includes(extra.expanded_witness));
  ck("same_existing_witness_extraction",actual.includes("obtain ⟨a, K, e, J, b, H, hWitness⟩ := hOld.1.2")&&actual.includes("refine ⟨hOld, a, K, e, J, b, H, hWitness, ?_⟩"));
  ck("no_new_terminal_age_or_width_premise",!/\(hD3\b|\(hD4\b|\(hpal\b|\(hAge\b/.test(header(at)));
  ck("both_raw_parent_contracts_literal",rt.includes("AncestorHistory s q u J K L ∧ AncestorFourthResult s q u J K ∧"));
  ck("raw_expanded_parent_contracts_complete",ra.includes(extra.expanded_history)&&ra.includes(extra.expanded_prior));
  ck("actual_expanded_final_witness_fields",extra.expanded_witness.includes("columnSum e J 3 ≤ 12")&&extra.expanded_witness.includes("carry (columnSum b H) (H - 4) = 1")&&aa.includes(extra.expanded_witness));
  ck("all_nine_case_definition_literal",ra.includes(extra.case_body)&&aa.includes(extra.case_body));
  ck("accepted_generic_inverse_reused",raw.includes("Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance\n    3 (a - 3) 0 q x y")&&!/theorem growing_source_balance\b/.test(raw));
  ck("boundary_helpers_keep_all_ports",raw.includes("q = 9 ∧ x = 0 ∧ y = 0 ∧ q / 10 = 0")&&raw.includes("q = 9 ∧ x = 1 ∧ y = 1 ∧ q / 10 = 0"));
  ck("same_physical_maps_and_indices",raw.includes("hMapQ 4 h4L")&&raw.includes("hMapS 4 h4K")&&raw.includes("folded_delay_update q K 3 h3K")&&raw.includes("folded_carry_transition q K 4 h4K")&&raw.includes("folded_carry_transition s J 4 h4J"));
  ck("same_original_thirteen_branch",raw.includes("rcases h.2.2.1 with h9 | h12 | h13 | h14 | h9")&&raw.includes("exact ⟨h13.1, h13.2.1, h13.2.2.2⟩"));
  ck("same_actual_range_and_tail_projections",actual.includes("hTen.2.2.2.2.2.2.2.2.2.2.2.1")&&actual.includes("hTail hNew.1 (hNew.2.2.2.2.2.2.2.2.2.2 hQHigh)"));
  ck("inherited_conditional_sixth_bound",at.includes("((columnSum a K 4 = 17 ∨ columnSum a K 4 = 18) →\n          8 ≤ columnSum e J 5)"));
  const pubs=[raw.slice(raw.indexOf("theorem physical_ten_eleven_ancestor_fifth")),actual.slice(actual.indexOf("theorem actual196000_terminal100_ten_eleven_ancestor_fifth"))];
  ck("public_omega_zero",pubs.every(x=>!/\bomega\b/.test(x)));
  ck("no_placeholders_or_new_axioms",![raw,actual,ra,aa].some(s=>/\bsorry\b|\badmit\b|^\s*(?:axiom|unsafe)\b/m.test(strip(s))));
  ck("exact_axiom_reports",raw.includes("#print axioms physical_ten_eleven_ancestor_fifth")&&actual.includes("#print axioms actual196000_terminal100_ten_eleven_ancestor_fifth"));
  ck("raw_one_private_hygiene_delta",raw===extra.raw_original.replace("private theorem twelve_sources\n    (q x y : Nat) (hq : q ≤ 18)","private theorem twelve_sources\n    (q x y : Nat) (_hq : q ≤ 18)"));
  ck("real_audit_generation_failure_retained",extra.audit_first.checks.filter(x=>x.pass).length===3&&extra.audit_first.checks.length===4);
  ck("only_expanded_witness_audit_repaired",aa===extra.audit_original.replace(extra.old_new_witness,extra.new_new_witness));
  const rows=[
    {a:9,q:6,s:12,x:0,z:1,low:0,ys:[0,1]},
    {a:9,q:15,s:17,x:1,z:0,low:1,ys:[0,1]},
    {a:10,q:7,s:13,x:0,z:0,low:0,ys:[0,1]},
    {a:10,q:16,s:17,x:1,z:1,low:1,ys:[0,1]},
    {a:11,q:8,s:13,x:0,z:1,low:0,ys:[0,1]},
    {a:11,q:17,s:18,x:1,z:0,low:1,ys:[0,1]},
    {a:12,q:9,s:14,x:0,z:0,low:0,ys:[0]},
    {a:12,q:18,s:18,x:1,z:1,low:1,ys:[0,1]},
    {a:13,q:9,s:14,x:1,z:0,low:0,ys:[1]}
  ].map(r=>({...r,closed_equations_match:r.ys.every(y=>r.x===Math.floor((r.q+y)/10)&&r.a===r.q%10+(3+r.x)%10&&r.q+20===2*r.s+1+r.z&&r.low===Math.floor(r.q/10))}));
  ck("nine_named_case_arithmetic",rows.length===9&&rows.every(r=>r.closed_equations_match));
  return {schema:"p196.ten-eleven-ancestor-author-first.v1",scope:"SOURCE_AND_API_ONLY",checks:out,passed:out.filter(x=>x.pass).length,total:out.length,closed_case_arithmetic:{qualification:"Checks the nine written scalar leaves only; no actual196 witness, exhaustive search, or Lean acceptance is inferred.",rows},lean_parser_calls:0,native_calls:0,accepted_rebuilds:0,accepted_replays:0};
}
