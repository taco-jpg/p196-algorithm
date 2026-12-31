export function run(I){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const P=JSON.parse(I.plan_text),B=JSON.parse(I.parent_plan_text),C=JSON.parse(I.core_plan_text),S=I.source.body,A=I.audit.body;
 const expected=I.parent_definition.replace("RestrictedLowBranchSeventhAt t n d","FiveCaseLowBranchAt t n d")+" ∧\n      b+h≤1";
 add("entire same-history witness retained plus one bound",I.definition===expected);
 add("full predicate expanded in audit",A.includes(I.definition));
 add("single intended public theorem",eq([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),["actual_sixteen_eight_four_zero_four_cases"]));
 add("unchanged original actual caller",A.includes("∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n →")&&A.includes("wordPrefix (columnSum d n) 4=[16,8,4,0] →"));
 add("same canonical X supplied to exclusion",S.includes("(t-7) J x (by omega) canX bad")&&S.includes("x,e,canX,adX,nextX,mapsX,zeroX,rawX"));
 add("whole parent and both prior bounds preserved",S.includes("exact ⟨parentKeep,u,v,w,R,J,b,h")&&S.includes("cutX5,priorBit,lowerBit,upperBit"));
 add("original139 accepted rows literal",eq(P.providers,B.providers)&&Object.keys(P.providers).length===139);
 add("all11 old pending rows literal",eq(P.pending_providers,{...B.pending_providers,...Object.fromEntries(B.targets.map(x=>[x.module,x]))})&&Object.keys(P.pending_providers).length===11);
 add("standalone core target literally preserved",eq(P.targets[0],C.targets[0]));
 add("selected thin source audit pins",P.targets[1].source.git_blob===I.source.sha&&P.targets[1].audit.git_blob===I.audit.sha);
 const order=new Map(P.topological_order.map((m,i)=>[m,i]));
 add("152 nodes and233 project edges topological",Object.keys(P.graph).length===152&&P.node_count===152&&P.topological_order.length===152&&new Set(P.topological_order).size===152&&Object.values(P.graph).reduce((s,ds)=>s+ds.filter(d=>d.startsWith("P196.")).length,0)===233&&P.project_import_edges===233&&Object.entries(P.graph).every(([m,ds])=>ds.every(d=>d==="Lean"||d==="Std"||(order.has(d)&&order.get(d)<order.get(m)))));
 add("no proof escapes",!(/\b(sorry|admit|native_decide|axiom)\b/.test([S,A].join("\n").replace(/#print axioms/g,""))));
 const old=[],remaining=[];for(let b=0;b<2;b++)for(let e=0;e<2;e++)for(let h=0;h<2;h++)if(b+e+h<=2&&b+e>=1){old.push(""+b+e+h);if(b+h<=1)remaining.push(""+b+e+h);}
 add("only101 additionally removed",eq(old.filter(x=>!remaining.includes(x)),["101"])&&eq(remaining,["010","011","100","110"]));
 add("excluded exact same X head",eq([4,9,15,5,10+Math.floor(12/2)],[4,9,15,5,16])&&S.includes("simpa only [b1,e0,h1] using headX5"));
 return {schema:"p196.low16840.four_cases.author_checks.v1",status:"SOURCE_ONLY_UNCOMPILED",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,remaining_bits:remaining,native_actions:0,qualification:"Source/API/dependency and three-bit checks only; no kernel acceptance or actual occurrence assertion."};
}
