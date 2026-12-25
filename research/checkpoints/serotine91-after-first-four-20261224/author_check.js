function(I,B,builder,fixedRows,H){
 const reproduced=eval(builder)(I),checks=[];
 const ck=(name,ok,detail={})=>{checks.push({name,status:ok?"PASS":"FAIL",...detail});if(!ok)throw Error(name);};
 ck("pure text source reconstruction",reproduced.source===B.source);
 ck("pure text full2 audit reconstruction",reproduced.audit===B.audit);
 ck("all expanded predicates reconstructed",JSON.stringify(reproduced.expansions)===JSON.stringify(B.expansions));
 ck("source draft bytes preserved",H.pin(B.source).bytes===24960&&H.pin(B.source).sha256==="5f6c2678bee2d50483bb71b7298109587eb9bc8e8619097fa3c6144d8550142c");
 ck("audit draft bytes preserved",H.pin(B.audit).bytes===9712&&H.pin(B.audit).sha256==="d46a12a41eb165c85b6ef4900e128ecc033d36e7e30824a045e04b05be3ae67a");
 ck("exact sole project import",B.source.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition");
 ck("two public endpoints",B.metadata.endpoints.length===2&&[...B.source.matchAll(/^theorem /gm)].length===2);
 ck("batched audit enum",B.metadata.audit_layout==="batched");
 ck("native audit renderer",B.metadata.audit_header+B.metadata.type_examples.join("\n")+"\n"+B.metadata.endpoints.map(n=>"#print axioms "+n+"\n").join("")===B.audit);
 ck("canonical audit renderer",B.metadata.audit_header+B.metadata.type_examples.map(s=>s.trimEnd()).join("\n\n")+"\n\n"+B.metadata.endpoints.map(n=>"#print axioms "+n+"\n").join("")===B.audit);
 for(const [name,raw] of Object.entries(I.helpers))ck("copied helper "+name,B.source.includes(raw));
 for(const [name,raw] of Object.entries(I.defs))ck("exact added predicate "+name,B.source.includes(raw));
 for(const [name,raw] of [["outgoing scalar",I.scalar],["phase scalars",I.phaseScalars],["physical bridges",I.physicalHelpers],["A-row bridge",I.aHelper],["no-immediate-state helper",I.noStateHelper]])ck("exact preserved component "+name,B.source.includes(raw));
 ck("first entire parent first conjunct",I.public.type.includes("("+I.public.parentConclusion.trimStart()+") ∧")&&B.source.includes(I.public.type));
 ck("second entire parent first conjunct",I.second.type.includes("("+I.second.parentConclusion.trimStart()+") ∧")&&B.source.includes(I.second.type));
 ck("same parent conclusion both endpoints",I.public.parentConclusion===I.second.parentConclusion);
 ck("first endpoint explicit next room",I.public.type.includes("(hNextRoom : (i+1)+1<A)"));
 ck("first endpoint explicit ordinary Q cover",I.public.type.includes("hNextQ")&&["Q ((i+1)+1)=0","Q ((i+1)+1)=1","Q ((i+1)+1)=2","Q ((i+1)+1)=4","Q ((i+1)+1)=9"].every(x=>I.public.type.includes(x)));
 ck("second endpoint no next cover",!I.second.type.includes("hNextQ"));
 ck("second endpoint no additional next room",!I.second.type.includes("hNextRoom"));
 const originalParams=I.public.original.slice(I.public.original.indexOf("\n")+1,I.public.original.lastIndexOf(" :\n"));
 ck("second endpoint original parameter bytes",I.second.params===originalParams);
 ck("first endpoint original parameter bytes",I.public.params===originalParams);
 ck("source no placeholders or admitted proof",!/\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b/.test(B.source));
 ck("source standard synchronous options",B.source.includes("set_option autoImplicit false")&&B.source.includes("set_option Elab.async false"));
 ck("ordinary finite cases only",!/\binterval_cases\b|\bfin_cases\b|\bnative_decide\b/.test(B.source));
 ck("seven supplied outgoing rows",fixedRows.length===7);
 for(let index=0;index<fixedRows.length;index++){
  const [u,t,r,q,eta,theta,phi,tl,rl]=fixedRows[index],ul=0;
  const equations=[Math.floor((u+eta)/10)===0,Math.floor((t+theta)/10)===1,Math.floor((r+phi)/10)===1,ul===Math.floor(u/10),tl===Math.floor(t/10),rl===Math.floor(r/10),t+10*ul===2*u+eta,r+10*(tl+1)===2*t+theta,q+10*(rl+1)===2*r+phi];
  ck("supplied fixed outgoing tuple "+(index+1),equations.every(Boolean),{tuple:fixedRows[index],equation_count:9,assignment_search:false});
 }
 ck("all seven explicit scalar arms retained",["x=4 ∧ y=9 ∧ z=9 ∧ q=9","x=7 ∧ y=14 ∧ z=9 ∧ q=9","x=7 ∧ y=15 ∧ z=10 ∧ q=0","x=7 ∧ y=15 ∧ z=10 ∧ q=1","x=7 ∧ y=15 ∧ z=11 ∧ q=2","x=8 ∧ y=16 ∧ z=12 ∧ q=4","x=8 ∧ y=17 ∧ z=14 ∧ q=9"].every(x=>I.scalar.includes(x)));
 ck("E modulo aliases 11 and 12 retained",I.scalar.includes("e=11 ∧ eb=1 ∧ el=1")&&I.scalar.includes("e=12 ∧ eb=1 ∧ el=1"));
 ck("both phase-five arms retained",I.aHelper.includes("hFiveNine")&&I.aHelper.includes("hFiveEighteen"));
 ck("phase-five A18 reflected split retained",I.phaseScalars.includes("(c=0 ∧")&&I.phaseScalars.includes("(c=1 ∧"));
 ck("no GrowingBoundary dependency",!B.source.includes("GrowingBoundary"));
 ck("immediate state contradiction uses E and its low recurrence",I.noStateHelper.includes("hLow : carry e z=1")&&I.noStateHelper.includes("hNextOne : carry e (z+1)=1")&&I.noStateHelper.includes("hEL0.symm.trans hNextOne"));
 ck("no U-nine assumption in second helper",!I.noStateHelper.includes("u z=9"));
 return checks;
}
