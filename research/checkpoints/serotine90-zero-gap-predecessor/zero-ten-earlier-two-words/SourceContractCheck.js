return function(input,D){
 const body=r=>input.pool[input.roles[r]].body,c=input.construction;
 const s=body("source"),a=body("audit"),p=D(body("parent_source"),"global_not_nine_three_nongrowing_zero_ten_earlier_five_words");
 const d=D(s,c.theorem),q=[],push=(name,pass,detail)=>q.push({name,pass:!!pass,detail});
 let n=0;const auditNamed=a.replace(/^example\b/gm,()=>"theorem audit_case_"+(++n));
 const a8=D(auditNamed,"audit_case_1"),a17=D(auditNamed,"audit_case_2");
 const norm=x=>x.replace(/\s+/g," ").trim();
 push("original caller interface",JSON.stringify(d.args)===JSON.stringify(p.args)&&d.args.length===8,"Same original8 caller arguments; no rank premise.");
 push("whole parent and selected witness result",d.result.startsWith("("+p.result+") ∧")&&norm(d.result)===norm(c.full_result)&&c.selected_result.startsWith(c.selected_parent+" ∧"),"Whole parent retained; new condition appended inside SAME existential result.");
 const obtain=d.proof.match(/obtain ⟨([^⟩]+)⟩ :=\s*hParent\.2/),refine=d.proof.match(/refine ⟨([^⟩]+),\?_⟩\s*intro hSeven/);
 const names=x=>x.replace(/\s+/g,"").split(",");
 push("same98 witnesses",obtain&&refine&&JSON.stringify(names(obtain[1]))===JSON.stringify(c.retained_names)&&JSON.stringify(names(refine[1]))===JSON.stringify(c.retained_names)&&c.retained_names.length===98,"Obtain and return vectors exactly preserve all parent witnesses including five-word condition.");
 push("full imported audits",n===2&&a8.args.length===8&&a17.args.length===17&&norm(a8.result)===norm(d.result)&&norm(a17.result)===norm(c.selected_result),"Literal full8 and selected full17 goals.");
 push("rank source reuse",s.includes("FiveEarlierPrefixFreshCertificates.root_ranks")&&s.includes("FiveEarlierPrefixFreshCertificates.checked_rows")&&s.includes("FiveEarlierPrefixFreshCertificates.checked_widths")&&!/native_decide|prefixPredecessors\s+\[/.test(s),"Existing root lookups and checked finite certificate reused.");
 push("actual clock and width transport",s.includes("196 (by decide : 0<196) (t-8) b K r hb hKFive hActualLookup")&&s.includes("Nat.le_trans (by decide : 5≤29) hK")&&s.includes("(hAge : 110≤t) (hRank : t-8≤r) (hSmall : r≤4)"),"Exact numeric_time_le_rank operands; subtraction handled by separate two-Nat helper.");
 push("guarded two words and fringe",c.new_condition.startsWith("(columnSum p L j=7 → L=2*j+3 →")&&d.proof.includes("hBFiveWords hSeven hMinimal")&&d.proof.includes("hBThree.symm.trans hThree")&&d.proof.includes("exact ⟨hTwo,hPhase⟩"),"Returned guards preserved; first two fringe rows contradict B3=9.");
 push("proof admission boundary",! /\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s+"\n"+a)&&!(d.proof.match(/\bomega\b/g)||[]).length&&(s.match(/^theorem\s/gm)||[]).length===1,"No proof holes/new axioms; public proof has no omega; one full original-domain endpoint.");
 return{schema:"p196-actual-earlier-two-words-source-comparison-v1",status:q.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"SOURCE_COMPARISON_FAILURE",observations:q,total:q.length,passed:q.filter(x=>x.pass).length,failed:q.filter(x=>!x.pass).length,native_calls:0,inverse_calls:0,rank_recomputations:0};
};