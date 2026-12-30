function reviewOneFourFourSmall(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")(),checks=[];
 const ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});};
 for(const f of input.files){U.exactPin(f.raw,f.pin,f.role);ok(true,"whole "+f.role);}
 const by=r=>input.files.find(x=>x.role===r).raw,source=by("source"),audit=by("audit"),m=JSON.parse(by("metadata"));
 const n="high_seventeen_one_four_four_small_impossible",s=U.signature(source,n),d=U.decl(source,n);
 ok(s.names.length===30,"exact full30");ok(s.returnType==="False","explicit contradiction");
 ok(audit.includes(m.module+"."+n+" "+s.names.join(" ")),"complete imported application");
 ok(H.textPin(source).git_blob===m.source.git_blob&&H.textPin(audit).git_blob===m.audit.git_blob,"metadata literal");
 ok(!/\b(sorry|admit|axiom|native_decide)\b/.test(source),"no unchecked proof");
 for(const x of["(hRoom : i+2<N)","(hMK : ∀ r, r<N+1 →","m (i-1)=4 ∨ m (i-1)=13","(hF : f i=4)","(hNextF : f (i+1)=2 ∨ f (i+1)=4)"])ok(s.binderText.includes(x),"required generic premise "+x);
 for(const x of["k i=7 ∧ j i=15 ∧ c i=10 ∧ b i=2","m i=3+9*backCarry m N i","m i=12 ∧ m (i+1)=9 ∧ k (i+1)=2 ∧ j (i+1)=4 ∧ c (i+1)=10","carry m (i+2)=1 ∧ backCarry m N (i+2)=0","backCarry k (N+1) (i+2)=0","have hBothNine : m (i+2)=9 ∧ k (i+2)=9","GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible","m k N (i+2) hm hk hAfterRoom hMG hMK"])ok(d.includes(x),"same zero-phase binding "+x);
 const ray=U.signature(by("zero_ray"),"growing_matched_nine_zero_ray_impossible");
 ok(ray.names.length===14,"reused zero-ray full14");ok(ray.binderText.includes("(hMK : ∀ r, r<N+1 →"),"zero-ray boundary map preserved");
 ok(H.textPin(by("zero_ray")).git_blob==="ad3d3555417ceeebee040853d685087109029643","exact frozen177 dependency");
 ok(d.includes("change k (i+2)+10*(carry m (i+3)+backCarry m N (i+1))="),"last growing equation normalized");
 const valid=[];for(let mv=0;mv<=9;mv++){const low=Math.floor((mv+1)/10),kv=mv+10-10*low;if(kv<=9)valid.push([mv,kv,low]);}
 ok(JSON.stringify(valid)==="[[9,9,1]]","independent exact last-pair algebra");
 return{schema:"p196-one-four-four-small-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:8,findings_detail:["Both original M predecessor phases are retained.","The next small F alternatives force the actual Mcurrent12 phase; it is a consequence.","The identical Mnext9/Knext2 lead to lowMafter1 and both reflected carries0.","The strict next-index room is explicit and must be derived by the actual caller.","The M->K map includes the growing boundary required by the held zero-ray.","The last growing equation and reflected bounds force the identical M/K pair9/9.","Existing ad3d zero-ray is reused, with frozen177 compilation still pending.","No actual24 attachment, native admission or P196 resolution is inferred."],native:0,global_conclusion:false};
}
