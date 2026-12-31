function checkSeventhCaller(a,p,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok}),eq=H.equal;
 const A=new Map(a.own_declarations.filter(d=>d.module===a.subjects[1].module).map(d=>[d.name,d]));
 const P=new Map(a.own_declarations.filter(d=>d.module===a.subjects[0].module).map(d=>[d.name,d]));
 const ds=[...a.own_declarations,...a.retained_defining_contracts],body=(m,n)=>m.get(n)?.full_declaration||"";
 const ac=(n,t)=>ck("actual."+n+"."+t.slice(0,65),body(A,n).includes(t));
 const pc=(n,t)=>ck("pure."+n+"."+t.slice(0,65),body(P,n).includes(t));
 const deep=["A","B","C","D","E","F","G","J","K","L","M","N","O","P","R","S"],coarse=["a","b","c","d","e","f"],sixth=Array.from({length:16},(_,i)=>"L"+(i+5));
 const args=["w","x","y","z",...deep,...coarse,...sixth].join(" ");
 for(const n of ["profile_gates","profile_columns","caps_phase5_ten_eight_seventh_refined_values"])ac(n,"Terminal5TenEightSixthValues.SixthProfile width rows base "+args);
 ac("SeventhProfile","prior : Terminal5TenEightSixthValues.SixthProfile width rows base "+args);
 ac("profile_columns","exact { prior := old, gates := gates, selected := selected }");
 ac("profile_columns","profile_values w x.val y z "+deep.join(" ")+" old.selected");
 ac("profile_gates","A B C D E F G J K L M N O P R S old.prior.deep old.prior.prior_values");
 ac("profile_gates","take_value _ _ 5 3 (by decide) old.columns.q11");
 ac("profile_gates","exact old.gates.2.1.2.2.1");
 ac("profile_gates","take_value _ _ 6 3 (by decide) old.prior.deep.q11");
 ac("profile_gates","rw [←deep11]");
 ac("profile_gates","have actual19 := old.common_future.2.2.1");
 ac("profile_gates","have actual20 := old.common_future.2.2.2");
 ac("profile_gates","(crop_model _ _ 4 3 (by decide) old.prior.deep.q19).symm.trans actual19");
 ac("profile_gates","(crop_model _ _ 4 3 (by decide) old.prior.deep.q20).symm.trans actual20");
 ac("profile_gates","⟨g5,⟨g9.1,g9.2.1,bound11,g9.2.2.1,g9.2.2.2⟩,g13,");
 ac("profile_gates","⟨g17.1,model19,model20,g17.2.2.2⟩⟩");
 ac("crop_model","simpa only [List.take_take, Nat.min_eq_left hm] using cropped");
 ac("caps_phase5_ten_eight_seventh_refined_values","rw [←old.prior.wvalue,←old.prior.xvalue,←old.prior.deep.yvalue]");
 const gate=body(A,"profile_gates");
 ck("same19_or_arms",gate.includes("take 3=[6,7,9] ∨")&&gate.includes("take 3=[6,7,14]"));
 ck("same20_triple",gate.includes("take 3=[12,15,9]"));
 const names=["six_one_refined_values","six_six_refined_values","seven_one_refined_values","seven_five_refined_values"];
 for(const [i,n]of names.entries()){
  ac("profile_values",n+" y z "+deep.join(" ")+" previous g5 g9 g13 g17");
  pc(n,"indexed_refined_values "+i+" y z A B C D E F G H I J K L M N O P previous g5 g9 g13 g17");
 }
 const lists=t=>[...t.matchAll(/\[([\d,\s]+)\]/g)].map(m=>m[1].split(",").map(x=>Number(x.trim())));
 const prev=lists(body(P,"previousAllowed")),allowed=lists(body(P,"allowed"));
 ck("previous48_literal_lists",eq(prev,a.results.previous_allowed)&&prev.reduce((n,r)=>n+r.length,0)===48);
 ck("selected29_literal_lists",eq(allowed,a.results.allowed)&&allowed.reduce((n,r)=>n+r.length,0)===29);
 ck("selected_subset_literal",allowed.every((r,i)=>r.every(v=>prev[i].includes(v))));
 ck("nineteen_literal_exclusions",prev.reduce((n,r)=>n+r.length,0)-allowed.reduce((n,r)=>n+r.length,0)===19);
 ck("six_six_zero_preserved",allowed[1].includes(0));
 const priorSixth=ds.find(d=>d.qualified_name==="W20ScalarT240.Terminal5TenEightSixthValues.SixthValues");
 ck("previous_lists_match_exact_parent_definition",!!priorSixth&&eq(lists(priorSixth.full_declaration),prev));
 ck("actual_result_lists_match_pure",eq(lists(body(A,"RefinedValues")),allowed));
 for(const [i,n]of names.entries()){ck("specialized_previous."+n,eq(lists(P.get(n).full_type).slice(0,1),[prev[i]]));ck("specialized_selected."+n,eq(lists(P.get(n).full_type).slice(-1),[allowed[i]]));}
 pc("allFourBits","(List.range 2).all");
 pc("all_four_bits_elim","List.all_eq_true.mp checked a.val (List.mem_range.mpr a.isLt)");
 pc("all_four_bits_elim","List.all_eq_true.mp ha b.val (List.mem_range.mpr b.isLt)");
 pc("all_four_bits_elim","List.all_eq_true.mp hb c.val (List.mem_range.mpr c.isLt)");
 pc("all_four_bits_elim","List.all_eq_true.mp hc d.val (List.mem_range.mpr d.isLt)");
 for(const n of ["phase5_certificate","phase9_certificate","phase13_certificate","phase17_certificate"])ck("certificate_kernel_only."+n,body(P,n).slice(body(P,n).indexOf(":= by")).trim()===":= by\n  decide +kernel");
 for(const [n,g]of [["phase9_from_seam","phase9_certificate"],["phase13_from_seam","phase13_certificate"],["phase17_from_seam","phase17_certificate"]]){pc(n,"List.all_eq_true.mp "+g);pc(n,"all_four_bits_elim _ all a b c d");pc(n,"of_decide_eq_true cell");}
 pc("indexed_refined_values","phase5_certificate k y z A B C D previous selected g5");
 pc("indexed_refined_values","phase9_from_seam (branchW k) _ mem9 E F G H g9");
 pc("indexed_refined_values","phase13_from_seam _ mem13 I J K L g13");
 pc("indexed_refined_values","False.elim (phase17_from_seam _ mem17 M N O P g17)");
 for(const n of [5,9,13,17]){const ins=a.own_declarations.find(d=>d.kind==="instance"&&d.full_type.includes("Decidable (Gate"+n+" "));ck("computable_gate_instance."+n,!!ins&&ins.full_declaration.includes("unfold Gate"+n)&&ins.full_declaration.includes("infer_instance")&&!ins.full_declaration.includes("classical"));}
 const oldw=a.original_caller.ordered_witnesses.join(" "),params="width rows base "+oldw,orig=body(A,"profile_original"),pub=body(A,"caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_seventh_refined_values_profile"),val=body(A,"caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_seventh_refined_values");
 ac("OriginalProfile","prior : Terminal5TenEightSixthValues.OriginalProfile "+params);
 ac("profile_original","refine { prior := old, refined_columns := columns, refined_values := ?_ }");
 ac("profile_original","old.sixth_columns six seven eight height75 nine");
 ac("profile_original","(nextBase_allowed base hb)");
 const tuple="cw,cx,cy,cz,deepA,deepB,deepC,deepD,deepE,deepF,deepG,deepJ,deepK,deepL,deepM,deepN,deepO,deepP,deepR,deepS,coarsea,coarseb,coarsec,coarsed,coarsee,coarsef,"+sixth.join(",");
 ck("same42_column_witnesses_obtained",orig.includes("⟨"+tuple+",oldColumns⟩"));
 ck("same42_column_witnesses_returned",orig.includes("exact ⟨"+tuple+",current⟩"));
 ck("same42_column_witnesses_selected",orig.includes("⟨"+tuple+",current⟩ := columns six seven eight height75 nine"));
 ck("public105_obtained",pub.includes("⟨"+a.original_caller.ordered_witnesses.join(",")+",old⟩"));
 ck("public105_returned",pub.includes("exact ⟨"+a.original_caller.ordered_witnesses.join(",")+",profile⟩"));
 ck("public_profile_call105",pub.includes("profile_original width rows hc base hb "+oldw+" old"));
 for(const [depth,field]of [[5,"selected"],[4,"fifth_four_excluded"],[3,"seven_two_excluded"],[2,"four_pairs"],[1,"sixth_values"],[0,"refined_values"]])ck("endpoint_projection."+field,val.includes("profile"+".prior".repeat(depth)+"."+field+" six seven eight height75 nine"));
 ck("endpoint_early19",val.includes("profile"+".prior".repeat(19)+".fifth"));
 ck("nextBase_distinct",val.includes("Terminal0SixOneFifth.ActualProfile width rows (nextBase base)"));
 ck("public_profile_no_added_entrance",A.get("caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_seventh_refined_values_profile").full_type.split(" :\n    ∃")[0]===p.own_declarations.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_sixth_values_profile").full_type.split(" :\n    ∃")[0].replace("high_sixth_values_profile","high_seventh_refined_values_profile"));
 return{schema:"P196_SEVENTH_REFINED_CALLER_AND_CERTIFICATE_GLUE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.ok),checks,qualification:"Text/structure/list-literal equality only. No step recurrence, arithmetic tuple enumeration, Boolean certificate evaluation, Lean or provider invocation."};
}
