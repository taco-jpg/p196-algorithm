function reviewM18ZeroK(input) {
 const {H,U,bareDecl}=new Function(input.utilities+"return{H,U,bareDecl};")();
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 const norm=s=>s.replace(/\s+/g," ").trim(),name="growing_previous_eighteen_zero_k_profiles";
 const s=U.signature(input.source,name),old=U.signature(input.old_source,name),a=U.signature(input.audit,"audit_"+name);
 const body=U.decl(input.source,name).split(":= by").slice(1).join(":= by");
 check("exact selected source",H.textPin(input.source).git_blob==="ba0b00b770aa8c3c8933c92198be2b9750637a61");
 check("exact unchanged audit",H.textPin(input.audit).git_blob==="fea51e5abcf92da64f21f24239f026ec1531f1e1");
 check("full21 domain",s.names.length===21,s.names);
 check("unchanged original21 type",s.source_type===old.source_type);
 check("audit binders exact",norm(s.binderText)===norm(a.binderText));
 check("audit conclusion exact",norm(s.returnType)===norm(a.returnType));
 check("complete audit application",input.audit.includes(name+" "+s.names.join(" ")));
 check("one narrow inverse",input.source.replace(input.repair.new_literal,input.repair.old_literal)===input.old_source);
 check("explicit classical contradiction",body.includes("apply Classical.byContradiction\n    intro hNot")&&!body.includes("by_contra"));
 for(const h of ["back_bit","column_constraints","growing_balance","nongrowing_balance"])check("literal helper "+h,bareDecl(input.source,h)===bareDecl(input.donor,h));
 check("current-only four maps",norm(s.groups.find(g=>g.startsWith("(hMaps"))) === "(hMaps : nextColumns m N i=k i ∧ nextColumns k (N+1) i=j i ∧ nextColumns j (N+1) i=c i ∧ nextColumns c (N+1) i=b i)");
 check("previousM18 and precedingMback1",norm(s.groups.find(g=>g.startsWith("(hPrevious"))) === "(hPrevious : m (i-1)=18 ∧ backCarry m N (i-1)=1)");
 check("ordinary inlets1100",norm(s.groups.find(g=>g.startsWith("(hLow"))) === "(hLow : carry m i=1 ∧ carry k i=1 ∧ carry j i=0 ∧ carry c i=0)");
 check("explicit current reflected alternatives",norm(s.groups.find(g=>g.startsWith("(hBack"))) === "(hBack : backCarry k (N+1) i=0 ∧ ((backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0) ∨ backCarry j (N+1) i=0))");
 check("explicit next room",norm(s.groups.at(-2))==="(hNextRoom : i+1<N)");
 check("explicit same next maps",norm(s.groups.at(-1))==="(hNextMaps : nextColumns m N (i+1)=k (i+1) ∧ nextColumns k (N+1) (i+1)=j (i+1))");
 for(const [n,stmt]of [["M","column_constraints m N i hm hRoom.2"],["K","column_constraints k (N+1) i hk hWide"],["J","column_constraints j (N+1) i hj hWide"],["C","column_constraints c (N+1) i hc hWide"],["B","column_constraints b (N+1) i hb hWide"]])check("window supplier "+n,body.includes(stmt));
 check("growth supplier7",body.includes("growing_balance m N i hm hRoom.1 hRoom.2 hMGrow"));
 check("three nongrowth suppliers18",["k (N+1) i hk hWide hNG.1","j (N+1) i hj hWide hNG.2.1","c (N+1) i hc hWide hNG.2.2"].every(x=>body.includes("nongrowing_balance "+x)));
 check("K eight/nine interval retained",body.includes("have hKBounds : 8≤k i ∧ k i≤9 := by omega"));
 check("all reflected alternatives split",body.includes("rcases hBack.2 with h110 | hJZero"));
 check("six exact obstruction inlets",norm(body).includes("have hInlets : m i=9 ∧ carry m (i+1)=1 ∧ backCarry m N i=0 ∧ carry k (i+1)=0 ∧ backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=0 := by omega"));
 check("17 following-index application",norm(body).includes("growing_previous_nine_mixed_zero_backs_impossible m k j N (i+1) hm hk hj ⟨by omega,hNextRoom⟩ hMGrow hNG.1 hNextMaps.1 hNextMaps.2 (by simpa only [hIndex] using hInlets.1) ⟨hInlets.2.1,hInlets.2.2.2.1⟩ (by simpa only [hIndex] using hInlets.2.2.1) ⟨hInlets.2.2.2.2.1,hInlets.2.2.2.2.2⟩"));
 check("Nat predecessor transport",body.includes("have hIndex : (i+1)-1=i := by omega"));
 check("prerequisite17 exact",H.textPin(input.obstruction).git_blob==="851afd1f45eb83a3a334ac9a015816b4e78236cc");
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no holes or new axioms",!/^\s*(axiom|opaque)\b|\b(sorry|admit)\b/m.test(strip(input.source+"\n"+input.audit)));
 check("no new forward guard",!s.names.some(n=>/guard/i.test(n)));
 let choices=0;const retained=[],excluded=[],violations=[];
 const digit=x=>Number.isInteger(x)&&0<=x&&x<=18;
 for(let m=0;m<=18;m++)for(let mask=0;mask<32;mask++){
  choices++;
  const [ma,ka,ja,ca,ba]=[0,1,2,3,4].map(n=>(mask>>n)&1);
  const mb=Math.floor((m+ma)/10),ml=Math.floor((m+1)/10);
  const k=m+19+mb-10*(ml+1);if(!digit(k)||Math.floor((k+ka)/10)!==0)continue;
  const kl=Math.floor((k+1)/10),j=2*k+1+ka-10*kl;if(!digit(j))continue;
  const jb=Math.floor((j+ja)/10),jl=Math.floor(j/10),c=2*j+ja-10*(jl+jb);if(!digit(c))continue;
  const cb=Math.floor((c+ca)/10),cl=Math.floor(c/10),b=2*c+ca-10*(cl+cb);if(!digit(b))continue;
  const bb=Math.floor((b+ba)/10);if(!(jb===0||(jb===1&&cb===1&&bb===0)))continue;
  const model={m,k,j,c,b,ml,mb,kl,jl,jb,cb,bb,after:[ma,ka,ja,ca,ba]};
  if(k===8){const inlets=[m,ml,mb,kl,ka,ja];if(inlets.join(",")!=="9,1,0,0,0,0")violations.push({model,inlets});excluded.push(model);continue;}
  const good=k===9&&j===9&&kl===1&&ka===0&&jl===0&&ja===jb&&((m===0&&ml===0&&mb===0)||(m===9&&ml===1&&mb===1&&ma===1))&&((jb===0&&c===18)||(jb===1&&c===9));
  if(!good)violations.push({model,failed_conclusion:true});retained.push(model);
 }
 check("new608-choice relaxation exhaustive",choices===608,choices);
 check("all K8 models have17 inlets",excluded.length>0&&violations.every(v=>!v.inlets),excluded.length);
 check("all unexcluded models satisfy full conclusion",retained.length>0&&violations.length===0,retained.length);
 check("both M preimages retained",new Set(retained.map(x=>x.m)).size===2);
 check("both J reflected phases retained",new Set(retained.map(x=>x.jb)).size===2);
 return{schema:"p196-M18-zeroK-author-review-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL",checks,counts:{checks:checks.length,supplier_operands:67,audit_operands:21,choices,compatible_models:retained.length+excluded.length,excluded_K8_models:excluded.length,retained_models:retained.length},models:{excluded,retained,violations},findings:[
 "Original21 public type and imported audit are unchanged by the single preventive proof-syntax edit.",
 "Four literal donor helpers are reused, with no new scalar theorem or parent replay.",
 "The M18 growing balance gives K≥8; its zero reflected window gives K≤9.",
 "K8 with Jback0 conflicts with the J reflected window.",
 "K8 with J/C/B backs110 supplies all six exact17 inlets at the following index.",
 "The next-index current maps and room are explicit caller hypotheses.",
 "Nat subtraction is transported by (i+1)-1=i, valid for all natural i.",
 "K9 forces J9, followingKlower1, followingKback0 and followingJlower0.",
 "The M0 and M9 preimages retain their distinct following lower/reflected carries.",
 "Both current J reflected phases and correlated C18/9 values survive.",
 "The608-choice calculation covers a bounded necessary-condition relaxation; it does not assert realization or replace Lean validation.",
 "No original196 occurrence, actual24 integration, universal prefix or global closure is supplied."
 ],native:null,source_edits:1,audit_edits:0,prerequisite_review_replays:0};
}