function reviewNineTwoSeven(I,H){
 const out=[],test=(id,ok,detail)=>out.push({id,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [n,r]of Object.entries(I)){if(r?.content)test("full_hash:"+n,eq(H(r.content),r.pin));}
 const s=I.source.content,a=I.audit.content,api=JSON.parse(I.api.content),module="P196.Actual196NongrowthAdjacency.NineTwoSevenAffineIncomingProfile",endpoint=module+".actual196_nine_two_seven_affine_incoming_profile";
 const starts=t=>Array.from(t.matchAll(/^(private )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm)),decls=t=>starts(t).map((m,i,ms)=>({name:m[2],private:!!m[1],text:t.slice(m.index,i+1<ms.length?ms[i+1].index:t.indexOf("\n#print",m.index)).replace(/\n\/--[\s\S]*$/,"").trim()}));
 const ds=decls(s),donor=decls(I.donor_source.content),get=n=>ds.find(x=>x.name===n).text;
 const pub=Array.from(s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)),ex=Array.from(a.matchAll(/^example\b/gm));
 test("exact_source_pair",I.source.commit==="9dde8a3f5430bfec3ef185a7390c5499d4ff3e5b"&&I.audit.commit===I.source.commit);
 test("one_public_one_full_example",pub.length===1&&ex.length===1&&pub[0][1]==="actual196_nine_two_seven_affine_incoming_profile");
 const raw=s.slice(pub[0].index+pub[0][0].length,s.indexOf(":=",pub[0].index)),eraw=a.slice(ex[0].index+ex[0][0].length,a.indexOf(":=",ex[0].index)),full=raw.trim();
 test("complete_public_audit_types",raw===eraw&&full===api.full_public_type,{bytes:H(full).bytes,sha256:H(full).sha256,raw_equal:raw===eraw});
 test("full_type_1098_bytes",H(full).bytes===1098);
 test("exact_module_and_endpoint",api.module===module&&api.endpoint===endpoint);
 const imports=t=>Array.from(t.matchAll(/^import (.+)$/gm),m=>m[1]);
 test("foundation_only_source_import",eq(imports(s),["P196.Foundations.LychrelDigitSums"]));
 test("audit_imports_actual_module",eq(imports(a),[module]));
 const prints=t=>Array.from(t.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);
 test("source_audit_prints",eq(prints(s),[endpoint])&&eq(prints(a),[endpoint]));
 test("source_single_namespace",eq(Array.from(s.matchAll(/^namespace (.+)$/gm),m=>m[1]),[module])&&eq(Array.from(s.matchAll(/^end (.+)$/gm),m=>m[1]),[module]));
 test("print_inside_namespace",s.indexOf("namespace "+module)<s.indexOf("#print axioms")&&s.indexOf("#print axioms")<s.indexOf("end "+module));
 test("strict_options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&a.includes("set_option autoImplicit false")&&a.includes("set_option Elab.async false"));
 test("bounded_author_options",s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 4000000")&&!s.includes("maxHeartbeats 0"));
 test("no_holes_or_unsafe_proof_bypass",!/\b(sorry|admit|native_decide|run_tac|unsafe|axiom)\b/.test(s.replace(/^#print axioms .*$/gm,"")));
 test("no_linter_or_resource_disable",!/set_option\s+(?:linter\.\S+|warningAsError)\s+false/.test(s));
 const args=["k","W","b","c","e","d","hk","hcanon","hW","hb","hc","he","h0","h1","h2","h3"];
 test("exact16_argument_order",api.explicit_argument_count===16&&eq(api.explicit_argument_order,args));
 test("full_audit_application",a.includes(endpoint+"\n    "+args.join(" ")+"\n"));
 test("original_positive_time_and_width",full.includes("(hk : 0 < k)")&&full.includes("(hcanon : Canonical (orbit 196 k) d W)")&&full.includes("(hW : 5 ≤ W)"));
 test("all3_input_bits",full.includes("(hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)"));
 test("all4_literal_input_columns",["(h0 : columnSum d W 0 = 9)","(h1 : columnSum d W 1 = 2+5*b)","(h2 : columnSum d W 2 = 2+10*(1-b)+5*c)","(h3 : columnSum d W 3 = 2+b+10*(1-c)+(5-b)*e)"].every(x=>full.includes(x)));
 test("actual_same_time_predecessor",full.includes("Canonical (orbit 196 (k-1)) a L")&&full.includes("Admissible L (columnSum a L) ∧ 4 ≤ L"));
 test("whole_column_join_preserved",full.includes("nextWidth (columnSum a L) L = W")&&full.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i)"));
 test("non_growth_and_same_width_conclusion",full.includes("carry (columnSum a L) L = 0 ∧ L = W"));
 test("actual_prefix_formula",full.includes("[4,11+2*b,5+5*b+3*c,1+15*(1-c)+2*e]"));
 test("actual_low_array",full.includes("[0,0,1,b,1-c]"));
 test("actual_reflected_array",full.includes("[0,1,b,1-c,e*(1-b)]"));
 test("not_occurrence_or_exclusion",full.includes("∃ a : Nat → Nat, ∃ L : Nat")&&!/:\s*False/.test(full));
 test("nine_authenticated_reused_declarations",api.reused_declarations.length===9&&ds.length===15&&ds.filter(x=>x.private).length===14);
 for(const r of api.reused_declarations){test("exact_reuse:"+r.name,get(r.name)===r.exact_body&&get(r.name)===donor.find(x=>x.name===r.name)?.text);}
 test("donor_original_identity",I.donor_source.pin.git_blob===api.reused_helper_source.git_blob&&I.donor_source.commit===api.reused_helper_source.commit);
 test("donor_genuine_prior_review",I.donor_review.reviewed_commit===I.donor_source.commit&&I.donor_review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&I.donor_review.checks_failed===0&&eq(I.donor_review.blockers,[]));
 test("actual_predecessor_not_reproved",get("actual_predecessor")===donor.find(x=>x.name==="actual_predecessor").text);
 for(const n of ["ng_two_seven_second","ng_two_seven_third","ng_two_seven_fourth"]){
  test("scalar_deconstructs_exact_cell:"+n,get(n).includes("rcases h with ⟨_hx, _ha, _hz, _hl, _hh, _he⟩"));
  test("scalar_ordinary_omega:"+n,get(n).includes("Nat.reduceSub] at * <;> omega")&&!get(n).includes("decide"));
 }
 test("finite_bit_splits_2_4_8",get("ng_two_seven_second").includes("rcases hbCases with rfl | rfl")&&get("ng_two_seven_third").includes("rcases hcCases with rfl | rfl")&&get("ng_two_seven_fourth").includes("rcases heCases with rfl | rfl"));
 const core=I.core_nat_simprocs.content;
 test("exact_core_nat_simproc_namespace",I.core_nat_simprocs.commit==="v4.19.0"&&core.includes("namespace Nat"));
 for(const n of ["reduceMul","reduceAdd","reduceSub","reduceMod"])test("core_simproc:"+n,core.includes("builtin_dsimproc [simp, seval] "+n+" "));
 test("growing_small_second_both_high_bits",get("growing_nine_small_second_impossible").includes("carry p (L-1) = 0 ∨ carry p (L-1) = 1")&&get("growing_nine_small_second_impossible").includes("growing_head_nine")&&get("growing_nine_small_second_impossible").includes("growing_emission p L 1"));
 test("growing_delayed_digit_is_previous_outer",get("growing_nine_small_second_impossible").includes("(p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10"));
 test("profile_exact_first_ng_cell",get("nongrowing_profile").includes("ng_cell p L 0 0 0 9 ha (by omega) hng hl0 hh0 h0"));
 for(const [i,params]of [[1,"0 1 (2+5*b)"],[2,"1 b (2+10*(1-b)+5*c)"],[3,"b (1-c) (2+b+10*(1-c)+(5-b)*e)"]])test("profile_cell_wiring:"+i,get("nongrowing_profile").includes("ng_cell p L "+i+" "+params));
 test("profile_chain_uses_actual_cuts",get("nongrowing_profile").includes("(p 3) (carry p 4) (carry p (L-4)) b c e hb hc he"));
 const main=get(pub[0][1]);
 test("same_canonical_witness_used_once",main.split("actual_predecessor k W d hk hcanon hW").length===2&&main.includes("⟨a, L, hprev, ha, hL, hstep, hcols⟩"));
 test("all4_target_columns_from_same_join",[0,1,2,3].every(i=>main.includes("(hcols "+i+" (by omega)).trans h"+i)));
 test("nongrowth_from_bounded_terminal_not_premise",main.includes("apply Decidable.byContradiction")&&main.includes("have hg : carry (columnSum a L) L = 1 := by omega")&&main.includes("growing_nine_small_second_impossible"));
 test("same_width_from_nextWidth",main.includes("simpa only [nextWidth, if_pos hng] using hstep"));
 test("complete_conjunction_return",main.includes("⟨a, L, hprev, ha, hL, hstep, hcols, hng, hwidth,")&&main.includes("nongrowing_profile (columnSum a L) L b c e ha hL hb hc he hng ht0 ht1 ht2 ht3"));
 const ng=(x,lo,hi,y,lowNext,highNext)=>x>=0&&x<=18&&lowNext>=0&&lowNext<=1&&highNext>=0&&highNext<=1&&10*lowNext<=x+lo&&x+lo<10*(lowNext+1)&&10*hi<=x+highNext&&x+highNext<10*(hi+1)&&y+10*(lowNext+hi)===2*x+lo+highNext;
 const bad=[],families=[];let total=0;
 for(const [kind,arity] of [["second",1],["third",2],["fourth",3]]){
  let assignments=0;const solutions=[];
  for(let b=0;b<2;b++)for(let c=0;c<(arity>1?2:1);c++)for(let e=0;e<(arity>2?2:1);e++)for(let x=0;x<19;x++)for(let lowNext=0;lowNext<2;lowNext++)for(let highNext=0;highNext<2;highNext++){
   assignments++;const lo=kind==="second"?0:kind==="third"?1:b,hi=kind==="second"?1:kind==="third"?b:1-c,y=kind==="second"?2+5*b:kind==="third"?2+10*(1-b)+5*c:2+b+10*(1-c)+(5-b)*e;
   if(!ng(x,lo,hi,y,lowNext,highNext))continue;
   const actual=[x,lowNext,highNext],expected=kind==="second"?[11+2*b,1,b]:kind==="third"?[5+5*b+3*c,b,1-c]:[1+15*(1-c)+2*e,1-c,e*(1-b)];
   solutions.push({b,c,e,x,a:lowNext,z:highNext});if(!eq(actual,expected))bad.push({kind,b,c,e,actual,expected});
  }
  total+=assignments;families.push({kind,assignments,solutions});
 }
 test("all1064_new_scalar_assignments",total===1064&&eq(families.map(x=>x.assignments),[152,304,608])&&bad.length===0,{assignments:total,counterexamples:bad});
 test("exact2_4_8_scalar_solutions",eq(families.map(x=>x.solutions.length),[2,4,8]));
 const author=JSON.parse(I.author_scalar_result.content);test("independent_scalar_solutions_match_saved",eq(families,author.families));
 const profiles=[];let equalities=0;
 for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let e=0;e<2;e++){
  const p=[4,11+2*b,5+5*b+3*c,1+15*(1-c)+2*e],q=[9,2+5*b,2+10*(1-b)+5*c,2+b+10*(1-c)+(5-b)*e],lo=[0,0,1,b,1-c],hi=[0,1,b,1-c,e*(1-b)];
  const ports=q.map((v,i)=>{const ck=[Math.floor((p[i]+lo[i])/10)===lo[i+1],Math.floor((p[i]+hi[i+1])/10)===hi[i],(p[i]+lo[i])%10+(p[i]+hi[i+1])%10===v];equalities+=3;return ck.every(Boolean);});
  profiles.push({b,c,e,target:q,predecessor:p,low:lo,high:hi,all_four_cells_pass:ports.every(Boolean)});
 }
 test("eight_complete_local_profiles",profiles.length===8&&profiles.every(x=>x.all_four_cells_pass)&&equalities===96,{cells:32,equalities});
 test("exact_saved_profile_arrays",eq(profiles,author.chains));
 test("both_growing_delayed_digits_exceed_seven",18%10>7&&19%10>7);
 test("all8_inputs_retain_small_second",profiles.every(x=>x.target[1]<=7));
 test("all_nat_subtractions_guarded",profiles.every(x=>[x.b,x.c,x.e].every(v=>v<=1))&&full.includes("(hb : b ≤ 1) (hc : c ≤ 1)"));
 test("author_checks_not_native_claim",JSON.parse(I.author_checks.content).native_executions===0&&author.native_executions===0&&I.argument.content.includes("not compiled or independently reviewed"));
 test("standalone_next_edge_without_pending_import",imports(s).length===1&&!imports(s).some(x=>x.includes("EighteenAffine")));
 return {schema:"p196-r134-nine-two-seven-independent-checks-v1",reviewed_commit:I.source.commit,checks_passed:out.filter(x=>x.status==="PASS").length,checks_failed:out.filter(x=>x.status==="FAIL").length,checks:out,full_type:{endpoint,raw_public:raw,raw_expanded:eraw,full_public:full,full_expanded:eraw.trim(),pin:H(full),argument_order:args},scalar_checks:{assignments:total,families,counterexamples:bad,profile_count:8,profile_cells:32,profile_equalities:equalities,profiles},native_executions:0};
}

