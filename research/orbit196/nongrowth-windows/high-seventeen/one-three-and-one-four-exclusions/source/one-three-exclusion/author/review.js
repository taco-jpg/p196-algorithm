function reviewHigh17OneThreeExclusion(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")(),checks=[];
 const ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});};
 const by=r=>{const x=input.files.find(f=>f.role===r);if(!x)throw Error("missing "+r);return x.raw;};
 for(const f of input.files){U.exactPin(f.raw,f.pin,f.role);ok(true,"complete pin "+f.role);}
 for(const role of["older","forward","physical","actual"]){
  const src=by(role+"_source"),audit=by(role+"_audit"),m=JSON.parse(by(role+"_metadata")),bi=JSON.parse(by(role+"_input"));
  ok(H.textPin(src).git_blob===m.source.git_blob,role+" source metadata exact");
  ok(H.textPin(audit).git_blob===m.audit.git_blob,role+" audit metadata exact");
  ok(!/\b(sorry|admit|axiom|native_decide)\b/.test(src),role+" no unchecked proof construct");
  for(const e of m.endpoints){
   const s=U.signature(src,e.name);
   ok(s.names.length===e.arity,role+" full arity "+e.name);
   ok(audit.includes(m.module+"."+e.name+" "+s.names.join(" ")),role+" complete imported application "+e.name);
  }
  if(bi.parentSource){
   let restored=src.replace("\n"+bi.declaration+"\n#print axioms "+bi.endpoint+"\n","");
   for(const im of bi.extraImports||[])restored=restored.replace("import "+im+"\n","");
   ok(restored===bi.parentSource.raw,role+" complete parent source inverse");
   ok(audit.startsWith(bi.parentAudit.raw),role+" complete parent audit prefix");
  }
 }
 const older=U.decl(by("older_source"),"high_seventeen_one_three_four_five_impossible"),os=U.signature(by("older_source"),"high_seventeen_one_three_four_five_impossible");
 ok(os.names.length===29,"older exact29");
 ok(os.returnType==="False","older local contradiction endpoint");
 for(const x of["(hRoom : i+1<N)","m (i-1)=4 ∨ m (i-1)=13","(hF : f i=4 ∨ f i=5)"])ok(os.binderText.includes(x),"older required premise "+x);
 for(const x of["k i=5 ∧ j i=12 ∧ c i=5 ∧ b i=12","m i=1+9*backCarry m N i","OlderHighAdjacentBounds.growing_next_bound_of_matched_previous","m k N i 1 hm hMG","OlderHighAdjacentBounds.three_nongrowing_outputs_from_small_high_pair","k j c b (N+1) (i+1)","c (i+1)=0 := hNext.2.2.1"])ok(older.includes(x),"older exact bound attachment "+x);
 const future=U.signature(by("forward_source"),"after_fifteen_nine_small_d"),fd=U.decl(by("forward_source"),"after_fifteen_nine_small_d");
 ok(future.names.length===29,"forward exact29");
 for(const x of["(hQPrev : q (i-1)=15)","carry u i=1","carry r i=1","backCarry u N i=0","backCarry r N i=1"])ok(future.binderText.includes(x),"new next-column inlet "+x);
 ok(!future.binderText.includes("Guard")&&!future.binderText.includes("Residue"),"forward29 requires no extra future guard");
 for(const x of["s i=9 ∧ v i=9","d i=2 ∧ u i=5 ∧ r i=11 ∧ q i=3","d i=3 ∧ u i=7 ∧ r i=15 ∧ q i=12","backCarry q N i=0","backCarry q N i=1"])ok(future.returnType.includes(x),"exact future profile "+x);
 const growing=U.signature(by("forward_source"),"three_growing_six_fifteen_lower"),gd=U.decl(by("forward_source"),"three_growing_six_fifteen_lower");
 ok(growing.names.length===19,"growing exact19");
 for(const x of["(hRoom : i+1<L)","f i=6 ∧ backCarry f L i=0 ∧ carry f (i+1)=0","f i=15 ∧ backCarry f L i=1 ∧ carry f (i+1)=1","a i=9 ∧ e i=13","backCarry a (L+1) i=0","carry a (i+1)=0 ∧ carry e (i+1)=1"])ok(growing.binderText.includes(x),"matched previous growing inlet "+x);
 for(const x of["9≤d (i+1)","a (i+1)+4=d (i+1)","5≤a (i+1)","e (i+1)=a (i+1)+9"])ok(growing.returnType.includes(x),"growing lower conclusion "+x);
 ok(gd.includes("have hAI := column_constraints a (L+1) i"),"previous A9 reflected-bound constraint retained");
 const physical=U.decl(by("physical_source"),"high_seventeen_one_three_six_fifteen_impossible"),ps=U.signature(by("physical_source"),"high_seventeen_one_three_six_fifteen_impossible");
 ok(ps.names.length===12,"physical exact12");
 for(const x of["hPorts.1","hPorts.2.1","hPorts.2.2","hGrowing.2.2.2.2.2.2.2.2.2.1 (Or.inl hF12Three)","hForward.2.2.2.2.2.1 hQ12","hf.2.2.2.1 6","L-1-6=7","rw [hIndex,hF6Value,hF7] at hSym","HighSeventeenOneThreeLast.after_fifteen_nine_small_d","d u r q s v N 14","HighSeventeenOneThreeLast.three_growing_six_fifteen_lower","f a e d L 13","have hD14Upper : d 14≤3"])ok(physical.includes(x),"same-history physical binding "+x);
 ok(!ps.binderText.includes("15≤L"),"physical width15 is derived internally");
 ok(ps.returnType.endsWith("False)"),"physical same-guard result is contradiction");
 const actual=U.decl(by("actual_source"),"actual_high_seventeen_one_three_thirteenth_not_six_fifteen"),as=U.signature(by("actual_source"),"actual_high_seventeen_one_three_thirteenth_not_six_fifteen");
 ok(as.names.join(",")==="t,W,f,ht,hf,hRoom,hPrefix","canonical original7 preserved");
 for(const x of["Palindrome (orbit 196 (t+7)) →","columnSum f W 11=1 → columnSum f W 12=3 →","columnSum f W 13≠6 ∧ columnSum f W 13≠15"])ok(as.returnType.includes(x),"canonical exact conclusion-side restriction "+x);
 const guards=[...actual.matchAll(/hGuards (\d+) \(by omega\)/g)].map(m=>Number(m[1]));
 ok(JSON.stringify(guards)===JSON.stringify([7,8,10,11,13]),"exact original five guards; no guard14");
 ok(actual.includes("high_seventeen_one_three_six_fifteen_impossible\n        ff W hAdm"),"canonical calls exact physical supplier");
 ok(JSON.parse(by("actual_metadata")).endpoints.every(e=>e.arity===7),"all ten canonical publics retain original7");
 return {schema:"p196-high17-one-three-exclusion-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:12,findings_detail:[
 "The older four/five contradiction preserves both M predecessor phases and requires room for the actual next column.",
 "Existing growing bound10 and nongrowing chain21 are reused without a new ray or mixed-phase identification.",
 "The future29 inlet differs from the earlier nine-return inlet; all low/reflected carries remain explicit.",
 "The future29 proves the exact two D/U/R/Q profiles with no new S14 guard.",
 "The growing19 uses the previous A9 reflected-carry constraint; omitting that constraint would change the bound.",
 "The physical caller binds the exact F12three arm, derives Q12three, and selects D13nine from the correlated current equation.",
 "The retained physical history gives A13nine and E13thirteen on the same functions and widths.",
 "Width15 is proved internally by excluding L14 using the original F6nine/F7seventeen reflection.",
 "The two exact suppliers give D14 at most three and at least nine on the same D.",
 "All ten canonical public endpoints keep the original seven callers; new F12three is conclusion-side.",
 "Only existing guards7/8/10/11/13 are supplied by the actual seven-step history.",
 "Actual24 combination, all compilation, and P196 resolution remain separately unverified."],native:0,global_conclusion:false};
}
