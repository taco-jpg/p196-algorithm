function extendU36(original){
 const n1="caps_phase36_zero_eighth_profile",n2="caps_phase20_low_twelve_zero_eighth_profile",v1="caps_phase36_zero_eighth_junction_profile",v2="caps_phase20_low_twelve_zero_eighth_junction_profile";
 const a=original.indexOf("theorem "+n1),b=original.indexOf("theorem "+n2),c=original.indexOf("#print axioms "+n1);
 function parts(s){const x=s.indexOf(" :\n"),y=s.indexOf(" := by\n");if(x<0||y<x)throw Error("boundary");return{head:s.slice(0,x),ret:s.slice(x+3,y),body:s.slice(y+7).trimEnd()};}
 const p=parts(original.slice(a,b)),q=parts(original.slice(b,c));
 const extra1="    (rows.getD (b+45) []).getD 4 0≤15 ∧\n    (label d=7 → (rows.getD (b+45) []).getD 4 0∈[6,7,8,14,15])";
 const extra2="    (rows.getD (b+45) []).getD 4 0≤15 ∧\n    ((rows.getD (b+36) []).getD 7 0=7 →\n      (rows.getD (b+45) []).getD 4 0∈[6,7,8,14,15])";
 const old="  refine ⟨final.1,?_,seven⟩",rep="  have junction := of_decide_eq_true (List.all_eq_true.mp\n    (Terminal36N12ZeroEighthJunction.phase45Profile d) _ reach45)\n  rw [crop 45 5 4 (by decide) (by omega) (by decide)] at junction\n  refine ⟨?_,junction.1,junction.2⟩\n"+old;
 if(p.body.split(old).length!==2)throw Error("final block");
 const strong1=p.head.replace(n1,v1)+" :\n    (\n"+p.ret+"\n    ) ∧\n"+extra1+" := by\n"+p.body.replace(old,rep);
 const old1=p.head+" :\n"+p.ret+" := by\n  exact ("+v1+" width rows hc b hb hw8 d h36 h45 h53).1";
 const args="width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36";
 const strong2=q.head.replace(n2,v2)+" :\n    (\n"+q.ret+"\n    ) ∧\n"+extra2+" := by\n"+q.body.replace("have result := "+n1,"have result := "+v1);
 const old2=q.head+" :\n"+q.ret+" := by\n  exact ("+v2+" "+args+").1";
 return original.slice(0,a).replace("import P196.W20ScalarT240.Terminal36N12ZeroEighthTrees","import P196.W20ScalarT240.Terminal36N12ZeroEighthJunction")+strong1+"\n\n"+old1+"\n\n"+strong2+"\n\n"+old2+"\n\n#print axioms "+v1+"\n#print axioms "+v2+"\n"+original.slice(c);
}
