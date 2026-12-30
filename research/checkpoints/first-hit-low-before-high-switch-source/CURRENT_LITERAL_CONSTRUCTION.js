function buildLowBeforeHighAudit(sourceText,definitions,makeTypeReader,rendererText){
 const R=makeTypeReader(),counter={next:0};
 const render=new Function("counter",rendererText+";return render;")(counter);
 const inline=a=>Array.isArray(a)?(a[0]==="id"&&a[1]==="Decimal196Conjecture"?["app",["id","IsLychrel"],["num","196"]]:a.map(x=>Array.isArray(x)?inline(x):x)):a;
 const norm=a=>R.normalizer(definitions)(inline(a));
 const names=["same_low_before_high_switch","original_first_hit_complete31_low_before_high_switch_join"],ns="P196.Research.OneEightLow111FirstHitLowBeforeHighSwitch";
 let text="import OneEightLow111FirstHitLowBeforeHighSwitchCore\n\nnamespace P196.Research.OneEightLow111FirstHitLowBeforeHighSwitchLiteralAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n/- Complete10/1 interfaces and all reached Prop templates. The whole prior\n   actual first-hit/original31 and B14 results remain explicit. The b<c\n   and B b=10/11/12 condition is an output guard. The selected reflected-C\n   switch and the possibly empty nine tail add no public hypothesis. -/\n\n";
 for(const name of names){const d=R.declaration(sourceText,name),groups=d.groups.map(g=>({name:g.name,ast:norm(g.ast)}));
 text+="theorem "+name+"_literal\n"+groups.map(g=>"    ("+g.name+" : "+render(g.ast)+")").join("\n")+" :\n    "+render(norm(d.resultAst))+" := by\n  exact "+ns+"."+name+"\n    "+groups.map(g=>g.name).join(" ")+"\n\n";}
 text+=names.map(n=>"#check "+n+"_literal\n#print axioms "+n+"_literal").join("\n")+"\nend "+ns+"LiteralAudit\n";return text;
}
