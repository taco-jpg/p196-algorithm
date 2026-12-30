function reviewHigh17OneFourExclusion(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")(),checks=[];
 const ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});};
 const by=r=>{const x=input.files.find(f=>f.role===r);if(!x)throw Error(r);return x.raw;};
 for(const f of input.files){U.exactPin(f.raw,f.pin,f.role);ok(true,"complete pin "+f.role);}
 for(const role of["older","forward","physical","actual"]){
  const src=by(role+"_source"),audit=by(role+"_audit"),m=JSON.parse(by(role+"_metadata")),bi=JSON.parse(by(role+"_input"));
  ok(H.textPin(src).git_blob===m.source.git_blob,role+" source metadata");
  ok(H.textPin(audit).git_blob===m.audit.git_blob,role+" audit metadata");
  ok(!/\b(sorry|admit|axiom|native_decide)\b/.test(src),role+" no unchecked mechanism");
  for(const e of m.endpoints){const s=U.signature(src,e.name);ok(s.names.length===e.arity,role+" fullarity "+e.name);ok(audit.includes(m.module+"."+e.name+" "+s.names.join(" ")),role+" full audit application "+e.name);}
  if(bi.parentSource){let r=src.replace("\n"+bi.declaration+"\n#print axioms "+bi.endpoint+"\n","");for(const im of bi.extraImports||[])r=r.replace("import "+im+"\n","");ok(r===bi.parentSource.raw,role+" exact parent inverse");ok(audit.startsWith(bi.parentAudit.raw),role+" complete parent audit");}
 }
 const specs=[
 ["forward","after_six_nine_two_profiles",29,["q (i-1)=6","carry d i=1","carry u i=0","carry r i=0","carry q i=0","backCarry d N i=1","backCarry u N i=0","backCarry r N i=0"],["s i=9 ∧ v i=9","d i=9 ∧ u i=0 ∧ r i=1 ∧ q i=3","d i=11 ∧ u i=3 ∧ r i=6 ∧ q i=12"]],
 ["forward","three_growing_four_thirteen_next_candidates",20,["f i=4 ∧ backCarry f L i=0 ∧ carry f (i+1)=0","f i=13 ∧ backCarry f L i=1 ∧ carry f (i+1)=1","a i=8 ∧ e i=13","d (i+1)=9 ∨ d (i+1)=11"],["(f (i+1)=2 ∨ f (i+1)=4 ∨ f (i+1)=11 ∨ f (i+1)=13)"]],
 ["older","high_seventeen_one_four_thirteen_impossible",30,["(hRoom : i+1<N)","m (i-1)=4 ∨ m (i-1)=13","(hF : f i=13)","f (i+1)=2 ∨ f (i+1)=4 ∨ f (i+1)=11 ∨ f (i+1)=13"],["False"]],
 ["physical","high_seventeen_one_four_next_candidates",12,["hF12Four : f 12=4","hF13Cases : f 13=4 ∨ f 13=13"],[]],
 ["actual","actual_high_seventeen_one_four_next_candidates",7,[],["columnSum f W 12=4 →","(columnSum f W 13=4 ∨ columnSum f W 13=13) →","columnSum f W 14=11 ∨ columnSum f W 14=13"]]
 ];
 for(const[role,name,n,bs,rs]of specs){const s=U.signature(by(role+"_source"),name);ok(s.names.length===n,name+" complete arity");for(const x of bs)ok(s.binderText.includes(x),name+" premise "+x);for(const x of rs)ok(s.returnType.includes(x),name+" result "+x);}
 const fd=U.decl(by("forward_source"),"after_six_nine_two_profiles"),fs=U.signature(by("forward_source"),"after_six_nine_two_profiles");
 ok(!fs.binderText.includes("Guard")&&!fs.binderText.includes("Residue"),"future29 no new guard");
 ok(fd.includes("have hQPreviousBack : backCarry q N (i-1)=0")&&fd.includes("have hSLower : 6≤s i"),"previous Qsix supplies lower6");
 const od=U.decl(by("older_source"),"high_seventeen_one_four_thirteen_impossible"),os=U.signature(by("older_source"),"high_seventeen_one_four_thirteen_impossible");
 ok(!os.binderText.includes("i+2<N"),"ray room derived internally");
 for(const s of["m i=3+9*backCarry m N i","m i=3 ∧ m (i+1)=9 ∧ k (i+1)=13 ∧ j (i+1)=7 ∧ c (i+1)=15","have hMLowAfter : carry m (i+2)=0","by_cases hEnd : i+2=N","rw [hEnd] at hMLowAfter","change k (i+2) + backCarry m N (i+1) ≤ 10 at hKLastBound","have hKNine : k (i+2)=9","have hMNine : m (i+2)=9","GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible","hMNine hKNine hMLowAfter (by omega) (by omega)"])ok(od.includes(s),"matched ray binding "+s);
 ok(H.textPin(by("ray")).git_blob==="1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903","admitted ray exact");
 const correction=JSON.parse(by("correction"));ok(correction.public_audit_byte_identical===true&&!correction.native_failure_observed,"normalization preventive only");ok(correction.after.source.git_blob===H.textPin(by("older_source")).git_blob,"corrected current source");
 const pd=U.decl(by("physical_source"),"high_seventeen_one_four_next_candidates");
 for(const s of["hForward.2.2.2.2.2.2 hQ12","hGrowing.2.2.2.2.2.2.2.2.2.2 (Or.inl hF12Four)","have hD13 : d 13=10","have hA13 : a 13=8","have hE13 : e 13=13","have hQ13 : q 13=6","HighSeventeenOneFourFollowing.after_six_nine_two_profiles","HighSeventeenOneFourFollowing.three_growing_four_thirteen_next_candidates","hf.2.2.2.1 6"])ok(pd.includes(s),"physical same history "+s);
 const as=U.signature(by("actual_source"),"actual_high_seventeen_one_four_next_candidates"),ad=U.decl(by("actual_source"),"actual_high_seventeen_one_four_next_candidates");
 ok(as.names.join(",")==="t,W,f,ht,hf,hRoom,hPrefix","original7 unchanged");
 ok(JSON.stringify([...ad.matchAll(/hGuards (\d+) \(by omega\)/g)].map(m=>+m[1]))===JSON.stringify([7,8,10,11,13]),"five existing guards only");
 ok(ad.includes("exact hPorts.2.1"),"full20 candidate projection");
 ok(JSON.parse(by("actual_metadata")).endpoints.every(e=>e.arity===7),"all eleven original7 publics");
 return{schema:"p196-high17-one-four-exclusion-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:13,findings_detail:["Qprevsix is used with its exact new inlet.","Q growth forces S>=6; S=Vnine follows without guard14.","The two future profiles are9/0/1/3 and11/3/6/12.","Growing20 retains both current F phases and all four next values.","Older30 retains both original M predecessor phases.","Current thirteen forces K/J/C/B7/16/12/6 with exact next carries.","The future Fset forces Mnextnine/Knextthirteen/Jnextseven and reflected K-afterone.","Strict ray room follows from the growing boundary.","The second bound10 is explicitly normalized at i+2.","The identical M/K meet admitted one-ray with lowMzero and both reflected carriesone.","Physical Q13six/A13eight/E13thirteen use the same history.","Canonical original7 supplies only guards7/8/10/11/13.","Actual24 integration, compilation and P196 resolution remain separate."],native:0,global_conclusion:false};
}
