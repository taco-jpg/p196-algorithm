export function run(I) {
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const S=I.core_source.body,A=I.core_audit.body,T=I.thin_source.body,U=I.thin_audit.body,P=JSON.parse(I.combined_plan_text),Q=JSON.parse(I.parent_plan_text),C=JSON.parse(I.core_plan_text);
 const pubs=s=>[...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 add("two core theorem bodies",JSON.stringify(pubs(S))===JSON.stringify(["actual_two_seven_seven_fifth_bound","actual_four_fourteen_fourteen_fifteen_fifteen_impossible"]));
 add("one actual thin theorem",JSON.stringify(pubs(T))===JSON.stringify(["actual_sixteen_eight_four_zero_seventh_restricted"]));
 add("four full audit endpoints",(A.match(/^#check \(@/gm)||[]).length===2&&(U.match(/^#check \(@/gm)||[]).length===2);
 add("four source axiom endpoints",(S.match(/^#print axioms /gm)||[]).length===2&&(T.match(/^#print axioms /gm)||[]).length===2);
 add("no deferred proof or unchecked axiom",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S+A+T+U));
 add("no unavailable by_contra tactic",!/\bby_contra\b/.test(S+T));
 const d=T.split("def RestrictedLowBranchSeventhAt (t n : Nat) (d : Nat → Nat) : Prop :=\n")[1].split("\n\ntheorem ")[0];
 const parent=I.parent_source.body.split("def LowBranchSeventhAt (t n : Nat) (d : Nat → Nat) : Prop :=\n")[1].split("\n\ntheorem ")[0];
 add("whole seventh predicate retained",d.startsWith("  LowBranchSeventhAt t n d ∧"));
 add("whole same U/V/W/X existential retained literally",d.includes(parent.slice(parent.indexOf("  ∃"))));
 add("literal predicate expansion audited",U.includes("("+d+") := rfl"));
 add("thin only adds b+e+h<=2",d==="  LowBranchSeventhAt t n d ∧\n"+parent.slice(parent.indexOf("  ∃"))+" ∧\n      b+e+h≤2");
 add("accepted actual277 forced-G theorem used directly",S.includes("accepted41414Nine[actual_two_seven_seven_growing_predecessor]")&&!S.includes("private theorem actual_two_seven_seven_growing_predecessor"));
 add("accepted three growing balances and output bound",(S.match(/:= growing_source_balance /g)||[]).length===3&&S.includes(":= growing_output_bounds (3+2*b)"));
 add("five accepted same-row NG inverses",(S.match(/accepted41414Ten\[ng_old_inverse\]/g)||[]).length===5);
 add("core width guards explicit",A.includes("6≤L → b<2 →")&&A.includes("Nat → Nat), 6≤L →"));
 add("thin entrance has no additional premise",T.includes("(head : wordPrefix (columnSum d n) 4=[16,8,4,0]) :\n    RestrictedLowBranchSeventhAt t n d := by"));
 add("thin obstruction uses SAME actual X",T.includes("(t-7) J x (by omega) canX bad"));
 add("all139 accepted combined rows literal",Object.keys(P.providers).length===139&&JSON.stringify(P.providers)===JSON.stringify(Q.providers));
 add("all5 pending records literal",JSON.stringify(P.pending_providers)===JSON.stringify({...Q.pending_providers,[Q.targets[0].module]:Q.targets[0]}));
 add("136 accepted-only standalone closure",Object.keys(C.providers).length===136&&Object.keys(C.pending_providers).length===0&&Object.entries(C.providers).every(([k,v])=>JSON.stringify(v)===JSON.stringify(P.providers[k])));
 for(const [name,plan,nodes,edges] of [["core",C,137,208],["combined",P,146,221]]){
  const at=new Map(plan.topological_order.map((x,i)=>[x,i]));
  add(name+" exact acyclic dependency graph",Object.keys(plan.graph).length===nodes&&at.size===nodes&&Object.values(plan.graph).reduce((n,ds)=>n+ds.filter(x=>x.startsWith("P196.")).length,0)===edges&&Object.entries(plan.graph).every(([m,ds])=>ds.filter(x=>x.startsWith("P196.")).every(x=>at.has(x)&&at.get(x)<at.get(m))));
 }
 const correction=JSON.parse(I.source_correction);
 add("exact12-byte qualification repair/inverse",I.original_core_source.body.replace(correction.original_fragment,correction.selected_fragment)===S&&S.replace(correction.selected_fragment,correction.original_fragment)===I.original_core_source.body&&S.length-I.original_core_source.body.length===12);
 const actual=new Function(I.diagnostic_code.replace("export function run","function run")+";return run;")()();
 add("actual bounded computation reproduced exactly",JSON.stringify(actual)===JSON.stringify(JSON.parse(I.diagnostic_result))&&actual.failed===0&&actual.passed===5&&actual.growing_profiles.length===16);
 const retained=[];for(let b=0;b<2;b++)for(let e=0;e<2;e++)for(let h=0;h<2;h++)if(b+e+h<=2)retained.push([b,e,h]);
 add("exactly7 bit profiles retained",retained.length===7&&!retained.some(x=>x.every(y=>y===1)));
 return {schema:"p196.low16840.seventh_restricted.author_checks.v1",status:"SOURCE_ONLY_UNCOMPILED",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,retained_profiles:retained,qualification:"Static source/interface/dependency and bounded arithmetic only. Not Lean parsing, elaboration, accepted proof, or actual orbit occurrence.",native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,object_acquisitions:0};
}
