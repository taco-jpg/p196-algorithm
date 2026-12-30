export function run(I) {
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const P=JSON.parse(I.combined_plan_text),J=JSON.parse(I.joined_plan_text),B=JSON.parse(I.parent_plan_text);
 const G=JSON.parse(I.growing_plan_text),N=JSON.parse(I.nongrowing_plan_text);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.joined_source.body,T=I.thin_source.body,A=I.joined_audit.body,U=I.thin_audit.body;
 add("no proof escape in new sources and audits",!(/\b(sorry|admit|native_decide|axiom)\b/.test([S,T,A,U].join("\n").replace(/#print axioms/g,""))));
 add("exact one public join",eq([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),["actual_four_nine_fifteen_one_low_fifth_impossible"]));
 add("exact one public consumer",eq([...T.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),["actual_sixteen_eight_four_zero_five_cases"]));
 add("join full public annotation",A.includes("∀ (t L h : Nat) (d : Nat → Nat), 6≤L → h<2 →")&&A.includes("wordPrefix (columnSum d L) 5=[4,9,15,1,1+5*h] → False)"));
 add("consumer original actual assumptions",U.includes("∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n →")&&U.includes("wordPrefix (columnSum d n) 4=[16,8,4,0] →"));
 const expected=I.parent_definition.replace("LowBranchSeventhAt t n d","RestrictedLowBranchSeventhAt t n d")+" ∧\n      1≤b+e";
 add("entire same-history definition retained",I.thin_definition.trim()===expected.trim());
 add("complete predicate expanded in audit",U.includes(I.thin_definition));
 add("same canonical predecessor from G-history",S.includes("⟨x,K,canX,same,_next,maps,zero,_raw⟩")&&S.includes("actual_four_nine_fifteen_one_nongrowing_history t L d room can head4"));
 add("same predecessor passed into NG-exclusion",S.includes("(t-1) L h x room hbit canX zero image5"));
 add("fifth transported through full actual maps",S.includes("rw [image4,maps 4 (by omega),fifth]"));
 add("same X from whole prior witness",T.includes("x,e,canX,adX,nextX,mapsX,zeroX,rawX")&&T.includes("(t-7) J h x (by omega) hbit canX bad"));
 add("same parent proof retained",T.includes("have parentKeep := parent")&&T.includes("exact ⟨parentKeep,u,v,w,R,J,b,h"));
 add("previous bound retained",T.includes("b+e+h≤2 ∧")&&T.includes("cutX5,priorBit,lowerBit"));
 add("new lower bound uses both exact bit alternatives",T.includes("have b0 : b=0 := by omega")&&T.includes("have e0 : e=0 := by omega")&&T.includes("show h=0 ∨ h=1 by omega"));
 add("139 accepted rows literally unchanged",eq(P.providers,B.providers)&&Object.keys(P.providers).length===139);
 add("seven prior pending rows literally unchanged",eq(P.pending_providers,Object.fromEntries([...Object.entries(B.pending_providers),...B.targets.map(x=>[x.module,x])])));
 add("136 joined accepted rows unchanged",eq(J.providers,G.providers)&&eq(J.providers,N.providers)&&Object.keys(J.providers).length===136);
 for(const [label,plan,nodes,edges] of [["joined",J,139,212],["combined",P,150,229]]){
  const names=Object.keys(plan.graph), order=new Map(plan.topological_order.map((m,i)=>[m,i]));
  add(label+" complete topological graph",names.length===nodes&&plan.node_count===nodes&&plan.topological_order.length===nodes&&new Set(plan.topological_order).size===nodes&&Object.values(plan.graph).reduce((a,x)=>a+x.filter(d=>d.startsWith("P196.")).length,0)===edges&&plan.project_import_edges===edges&&names.every(m=>plan.graph[m].every(d=>(d==="Lean"||d==="Std")||(order.has(d)&&order.get(d)<order.get(m)))));
 }
 const selected=[["growing",I.growing_source,I.growing_audit],["nongrowing",I.nongrowing_source,I.nongrowing_audit],["joined",I.joined_source,I.joined_audit],["thin",I.thin_source,I.thin_audit]];
 for(let k=0;k<selected.length;k++){const [label,s,a]=selected[k],r=P.targets[k];add(label+" selected source and audit pins",r.source.git_blob===s.sha&&r.audit.git_blob===a.sha);}
 const profiles=[];for(let b=0;b<2;b++)for(let e=0;e<2;e++)for(let h=0;h<2;h++)if(b+e+h<=2&&b+e>=1)profiles.push({b,e,h,prefix:[4,9+5*e,15-e,1+4*b+10*e,10*b+Math.floor((3+9*h-e)/2)]});
 add("five exact remaining bit profiles",eq(profiles.map(x=>""+x.b+x.e+x.h),["010","011","100","101","110"]));
 add("removed two profiles exactly match forbidden fifths",[0,1].every(h=>Math.floor((3+9*h)/2)===1+5*h));
 return {schema:"p196.low16840.five_cases.author_checks.v1",status:"SOURCE_ONLY_UNCOMPILED",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,remaining_profiles:profiles,qualification:"Source/API/plan and finite scalar checks only; no Lean compilation or actual occurrence claim.",native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0};
}
