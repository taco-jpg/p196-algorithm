function generateFiveCertificates(engine,trees){
 const jobs=[{name:"prefix_one",from:"cut1",to:"cut2",out:9,filter:"prefixOne"},{name:"prefix_two",from:"cut2",to:"cut3",out:10,filter:"prefixTwo"},{name:"prefix_three",from:"cut3",to:"cut4",out:9,filter:"prefixThree"},{name:"enter_nine",from:"cut4",inclusion:"stableNine"},{name:"nine_closed",from:"stableNine",to:"stableNine",out:9,filter:"keepAll"},...[4,17,16,5,9,13,2].map((out,i)=>({name:"tail_"+(i+1),from:i?"afterTail"+i:"stableNine",to:i===6?"StateTree.empty":"afterTail"+(i+1),out,filter:i===6?"keepCenter":"keepAll"}))];
 let proofs=[],publics=[];
 for(const j of jobs){const pred=j.inclusion?"(contains "+j.inclusion+")":"(cellCheck "+j.to+" "+j.out+" "+j.filter+")";
 for(const r of trees.records.filter(r=>r.set===j.from)){const name=j.name+"_"+r.name+"_ok";let proof=r.leaf?"by decide":"by\n  exact allStates_node_intro _ _ _ _ (by decide)\n    "+j.name+"_"+r.left+"_ok "+j.name+"_"+r.right+"_ok";proofs.push("private theorem "+name+" :\n    allStates "+pred+" "+r.name+" = true := "+proof+"\n");}
 const prop=j.inclusion?"allStates (contains "+j.inclusion+") "+j.from+" = true":"stepCheck "+j.from+" "+j.to+" "+j.out+" "+j.filter+" = true";
 proofs.push("private theorem "+j.name+"_ok : "+prop+" :=\n  "+j.name+"_"+j.from+"_root_ok\n");publics.push({name:j.name,prop});}
 let source=engine+trees.source+"\n"+proofs.join("\n");
 source+="\ntheorem five_row_residual_finite_certificate :\n  "+publics.map(x=>x.prop).join(" ∧\n  ")+" := by\n  exact ⟨"+publics.map(x=>x.name+"_ok").join(", ")+"⟩\n\n";
 const initial=trees.sets.find(x=>x.name==="cut1").states;
 source+="theorem initial_cut_membership (s : FiveState)\n    (hs : s ∈ ["+initial.map(s=>"⟨"+s.join(", ")+"⟩").join(",\n      ")+"]) : contains cut1 s = true := by\n  have h : (["+initial.map(s=>"(⟨"+s.join(", ")+"⟩ : FiveState)").join(",\n      ")+"]).all (contains cut1) = true := by decide\n  exact (List.all_eq_true.mp h) s hs\n\n";
 source+="#print axioms five_row_residual_finite_certificate\nend P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates\n";
 return {source,jobs,publics,proofCount:proofs.length};}
