function checkCanonical000Recovery(input) {
 const norm=s=>s.replace(/\s+/g,"");
 const src=input.source,audit=input.audit;
 const names=["positive_age_one_six_third_lower_bound","actual196000_ten_nine_third_profiles"];
 const calls=["t L p ht hp hL h0 h1","T L W p g hT hp hg hL hu0 hcU hcV hcR hG hG1"];
 const starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
 const checks=[{name:"Two complete imported audits",pass:starts.length===2}];
 const heads=names.map(n=>{const tag="theorem "+n,at=src.indexOf(tag),end=src.indexOf(" := by",at);return src.slice(at+tag.length,end);});
 for(let i=0;i<2;i++){
  const at=starts[i],mark=" :=\n  "+names[i],end=audit.indexOf(mark,at);
  const aHead=at===undefined?"":audit.slice(at+7,end);
  const bodyEnd=audit.indexOf("\n\n",end+mark.length);
  const aCall=end<0?"":audit.slice(end+4,bodyEnd<0?audit.length:bodyEnd).trim();
  checks.push({name:"Entire let-preserving contract and ordered application "+names[i],pass:end>at&&norm(heads[i])===norm(aHead)&&norm(aCall)===norm(names[i]+" "+calls[i]),arity:calls[i].split(" ").length});
 }
 const begin=input.physical_source.indexOf("    (let v :="),end=input.physical_source.indexOf(" := by",begin);
 const physical=input.physical_source.slice(begin,end).trim().replaceAll("let g := nextColumns r L","let g := columnSum g W");
 checks.push({name:"Entire frozen physical result transported",pass:begin>=0&&norm(heads[1]).includes(norm(physical))});
 checks.push({name:"Same canonical rows, positive age, exact width and full map",pass:heads[1].includes("(hT : 7 ≤ T)")&&heads[1].includes("Canonical (orbit 196 (T - 6)) p L")&&heads[1].includes("Canonical (orbit 196 (T - 3)) g W")&&heads[1].includes("W = L ∧")&&heads[1].includes("(∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i)")});
 checks.push({name:"Accepted large-delay theorem and canonical representation reused",pass:["DecimalWidthGrowth.numeric196_width_bounds (t - 1)","DecimalPrefixObstruction.represented_prefix_iff","DecimalPrefixObstruction.no_overflow_outer_ge_two","DecimalPrefixObstruction.overflow_one_six_forces_large_delay","folded_emission_overflow q K 2"].every(x=>src.includes(x))&&heads[0].includes("(ht : 1 ≤ t)")&&heads[0].includes("4 ≤ columnSum p L 2")});
 checks.push({name:"Exact three clocks and resolved U2/five-output profile",pass:heads[1].includes("(hcU : carry (columnSum p L) L = 0)")&&heads[1].includes("(hcV : carry (nextColumns (columnSum p L) L) L = 0)")&&heads[1].includes("(hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 0)")&&heads[1].includes("u 1 = 6 ∧ u 2 = 4")&&["9","14","15","16","17"].every(n=>heads[1].includes("columnSum g W 2 = "+n))});
 const privateHeads=[...src.matchAll(/private theorem\s+(\w+)([\s\S]*?) := by/g)].map(m=>({name:m[1],header:m[2]}));
 const helperNatCounts=privateHeads.map(m=>({name:m.name,nat_variables:[...m.header.matchAll(/\(([\w\s]+)\s*:\s*Nat\)/g)].reduce((n,x)=>n+x[1].trim().split(/\s+/).length,0)}));
 const proofs=names.map((n,i)=>{const at=src.indexOf("theorem "+n),start=src.indexOf(" := by",at)+6,end=i===0?src.indexOf("theorem "+names[1],start):src.indexOf("#print axioms",start);return src.slice(start,end);});
 checks.push({name:"Fourteen isolated helpers at most three Nat variables and no public solvers",pass:privateHeads.length===14&&Math.max(...helperNatCounts.map(x=>x.nat_variables))===3&&proofs.every(x=>!/\b(omega|simp_all|aesop|native_decide)\b/.test(x)),helperNatCounts});
 const clean=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 checks.push({name:"Exact imports and no holes or custom axioms",pass:[...clean.matchAll(/^import\s+(.+)$/gm)].map(x=>x[1]).join("|")==="P196.Direct196Nongrowth.Earlier000TenNineThirdColumn|P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"&&!/\b(sorry|admit|axiom|unsafe)\b/.test(clean)});
 return{status:checks.every(x=>x.pass)?"PASS_SOURCE_OBSERVATIONS_ONLY":"FAIL",checks,recovery_invocation:1,original_observer_outcome:"UNKNOWN after environment replacement",selected_source_changed:false,native:false,provider_replay:false};
}