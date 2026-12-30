function makeFirst8Literal(input){
 const {ns,module,names,image,predecessor,palindrome}=input;
 const and=xs=>xs.map(x=>"("+x+")").join(" ∧ ");
 const at=(q,i)=>"("+q+" ("+i+"))";
 const carry=(q,i)=>"(carry ("+q+") ("+i+"))";
 const next=(q,n)=>"(nextColumns ("+q+") ("+n+"))";
 const adm=(q,n)=>and(["0<("+n+")","0<"+at(q,"0"),
 "∀ j : Nat,j<("+n+") → "+at(q,"j")+"≤18",
 "∀ j : Nat,j<("+n+") → "+at(q,"j")+"="+at(q,"("+n+")-1-j"),
 "∀ j : Nat,j<("+n+") → j=("+n+")-1-j → "+at(q,"j")+"%2=0"]);
 const canonical=(n,d,w)=>and(["0<("+w+")","∀ j : Nat,j<("+w+") → "+at(d,"j")+"≤9","0<"+at(d,"("+w+")-1"),"value ("+d+") ("+w+")=("+n+")"]);
 const matched=(a,v,i,b)=>and([at(a,i)+"=("+b+")+9*"+carry(a,"("+v+")-("+i+")"),carry(a,"("+i+")+1")+"="+carry(a,"("+v+")-("+i+")")]);
 const phase=(a,v,i)=>"(∃ base : Nat,base≤9 ∧ ("+matched(a,v,i,"base")+")) ∨ ("+and([at(a,i)+"=9",carry(a,"("+i+")+1")+"=1",carry(a,"("+v+")-("+i+")")+"=0"])+") ∨ ("+and([at(a,i)+"=9",carry(a,"("+i+")+1")+"=0",carry(a,"("+v+")-("+i+")")+"=1"])+")";
 const boundary=(p,u,w,l,i)=>{const t=next(u,l),r=next(t,l),f="("+i+")+1",back="("+l+")-(("+i+")+1)",d=at(p,i)+"/10";return and([
 f+"<("+w+")","("+at(p,i)+"=1 ∨ "+at(p,i)+"=10) ∨ ("+at(p,i)+"=8 ∨ "+at(p,i)+"=17)",
 carry(p,f)+"="+d,carry(p,"("+w+")-("+i+")")+"="+d,
 carry(u,f)+"=0",carry(t,f)+"=1",carry(r,f)+"=1",
 carry(u,back)+"=1",carry(t,back)+"=0",carry(r,back)+"=0"]);};
 const future=(q,l,i)=>and([at(q,i)+"=9",carry(q,i)+"=1",carry(next(q,l),"("+i+")+1")+"=0",carry(next(next(q,l),"("+l+")+1"),"("+i+")+1")+"=0"]);
 const original=(a,p,u,v,w,l,i)=>{const t=next(u,l),r=next(t,l),q=next(r,l),b=next(q,l),c=next(b,"("+l+")+1"),d=next(c,"("+l+")+1");return and([
 adm(a,v),adm(p,w),adm(u,l),adm(t,l),adm(r,l),adm(q,l),adm(b,"("+l+")+1"),
 "("+w+")=("+v+")+1","("+l+")=("+w+")+1",carry(a,v)+"=1",carry(p,w)+"=1",
 "∀ j : Nat,j<("+v+")+1 → "+at(next(a,v),"j")+"="+at(p,"j"),
 "∀ j : Nat,j<("+w+")+1 → "+at(next(p,w),"j")+"="+at(u,"j"),
 at(p,"0")+"=10",carry(u,l)+"=0",carry(t,l)+"=0",carry(r,l)+"=0",carry(q,l)+"=1",carry(b,"("+l+")+1")+"=0",carry(c,"("+l+")+1")+"=0",
 "∀ j : Nat,j<("+l+")+1 → "+at(d,"j")+"≤9",phase(a,v,i),boundary(p,u,w,l,i),future(q,l,i)]);};
 const realized=n=>"∃ predecessor : Nat,∃ dA : Nat → Nat,∃ dP : Nat → Nat,∃ A : Nat → Nat,∃ P : Nat → Nat,∃ U : Nat → Nat,∃ V : Nat,∃ W : Nat,∃ L : Nat,∃ i : Nat,"+and([canonical("predecessor","dA","V"),"∀ j : Nat,j<V → columnSum dA V j=A j",canonical(n,"dP","W"),"∀ j : Nat,j<W → columnSum dP W j=P j","step predecessor="+n,original("A","P","U","V","W","L","i")]);
 const pal=(n,k)=>"reverse10 (orbit ("+n+") ("+k+"))=orbit ("+n+") ("+k+")";
 const early=n=>"∀ k : Nat,k<8 → ("+pal(n,"k")+") → False";
 const orig=original("WitnessA","WitnessP","WitnessU","20","21","22","15");
 const first=and([orig,canonical(predecessor,"PredecessorDigits","20"),"∀ k : Nat,k<20 → columnSum PredecessorDigits 20 k=WitnessA k",canonical(image,"ImageDigits","21"),"∀ k : Nat,k<21 → columnSum ImageDigits 21 k=WitnessP k","step "+predecessor+"="+image,"nextWidth WitnessA 20=21","nextWidth WitnessP 21=22",early(image),pal(image,"8"),"orbit "+image+" 8="+palindrome,matched("WitnessA","20","15","9"),"WitnessP 1=4","WitnessP 2=14"]);
 const rows=[["A",20,"P",21],["P",21,"U",22],["U",22,"T",22],["T",22,"R",22],["R",22,"Q",22],["Q",22,"B",23],["B",23,"C",23],["C",23,"D",23]].map(([a,n,b,m])=>"∀ k : Nat,k<"+m+" → nextColumns Witness"+a+" "+n+" k=Witness"+b+" k");
 const fourth=and([orig,...rows,"WitnessB 10=12","∀ j : Nat,j<10 → WitnessB j≤9","WitnessC 1=14","∀ j : Nat,j<1 → WitnessC j≤9","∀ j : Nat,j<23 → WitnessD j≤9",early(image),pal(image,"8")]);
 const ans=ns+"LiteralAudit";
 let out="import "+module+"\n\nnamespace "+ans+"\nopen DecimalDigits FoldedDecimal Lychrel196\nopen "+ns+"\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n/- All project Prop abbreviations are expanded. Numeric witness functions\n   and original arithmetic/transition functions retain their definitions. -/\n\n";
 out+="theorem "+names[0]+"_literal :\n    "+first+" := by\n  exact "+names[0]+"\n\n";
 out+="theorem "+names[1]+"_literal\n    (hNoFirstEight : ∀ n : Nat, ("+realized("n")+") →\n      ("+early("n")+") → ("+pal("n","8")+") → False) : False := by\n  exact "+names[1]+" hNoFirstEight\n\n";
 out+="theorem "+names[2]+"_literal\n    (t : Nat) (hMembership : orbit 196 t="+image+") : False := by\n  exact "+names[2]+" t hMembership\n\n";
 out+="theorem "+names[3]+"_literal :\n    "+fourth+" := by\n  exact "+names[3]+"\n\n";
 out+=names.map(n=>"#check "+ans+"."+n+"_literal\n#print axioms "+ans+"."+n+"_literal\n").join("")+"\nend "+ans+"\n";
 return {audit:out,templates:{Admissible:adm("q","N"),Canonical:canonical("n","d","L"),Matched:matched("A","V","i","base"),AncestorPhase:phase("A","V","i"),NineBoundary:boundary("P","U","W","L","i"),FutureBoundary:future("Q","L","i"),Original31Data:original("A","P","U","V","W","L","i"),RealizedOriginal31:realized("n"),Palindrome:pal("n","k")},public_literal_names:names.map(n=>ans+"."+n+"_literal")};
}