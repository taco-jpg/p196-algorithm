function buildCorridorAudit(sourceText,definitions,makeTypeReader,rendererText){
 const R=makeTypeReader(),counter={next:0};
 const render=new Function("counter",rendererText+";return render;")(counter);
 const inline=a=>Array.isArray(a)?(a[0]==="id"&&a[1]==="Decimal196Conjecture"?["app",["id","IsLychrel"],["num","196"]]:a.map(x=>Array.isArray(x)?inline(x):x)):a;
 const norm=a=>R.normalizer(definitions)(inline(a));
 const names=["same_leading_fourteen_nine_corridor","original_first_hit_complete31_fourteen_nine_join"],module="OneEightLow111FirstHitFourteenNineCorridorCore",ns="P196.Research.OneEightLow111FirstHitFourteenNineCorridor";
 let text=`import ${module}\n\nnamespace ${ns}LiteralAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n/- Both complete 10/1 interfaces are expanded literally. The entire prior\n   actual first-hit result, original31 data and SAME witnesses are retained.\n   The b<c and B b=14 condition is a conclusion guard. No interval-length\n   bound, global contradiction, or actual admission is asserted. -/\n\n`;
 for(const name of names){
  const d=R.declaration(sourceText,name),groups=d.groups.map(g=>({name:g.name,ast:norm(g.ast)}));
  text+=`theorem ${name}_literal\n${groups.map(g=>`    (${g.name} : ${render(g.ast)})`).join("\n")} :\n    ${render(norm(d.resultAst))} := by\n  exact ${ns}.${name}\n    ${groups.map(g=>g.name).join(" ")}\n\n`;
 }
 text+=names.map(n=>`#check ${n}_literal\n#print axioms ${n}_literal`).join("\n")+`\nend ${ns}LiteralAudit\n`;
 return text;
}
