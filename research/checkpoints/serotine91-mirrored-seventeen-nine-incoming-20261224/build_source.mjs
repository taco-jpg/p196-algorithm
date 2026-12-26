function buildMirroredSeventeenNine(X) {
  const theorem = "theorem "+X.name+"\n"+X.args+" :\n"+X.goal+" := by\n"+X.proof;
  const source=X.header+X.copied.back_equation+X.copied.growth_identity+X.private+X.rows+X.scalarRows+X.profileScalar+"private theorem actual_mirrored_bounded\n"+X.pointArgs+" :\n"+X.pointGoal+" := by\n"+X.pointProof+theorem+"\nend "+X.module+"\n\n#print axioms "+X.module+"."+X.name+"\n";
  const names=(X.args.match(/\([A-Za-z][^():]*:/g)||[]).flatMap(t=>t.slice(1,t.lastIndexOf(":")).trim().split(/\s+/));
  const replacements={x:"(u k)",t:"(T k)",r:"(R k)",q:"(Q k)",eta:"(carry u (L-(k+1)))",theta:"(carry T (L-(k+1)))",phi:"(carry R (L-(k+1)))",ul:"(carry u (k+1))",tl:"(carry T (k+1))",rl:"(carry R (k+1))"};
  const expanded=X.rowExpansion.replace(/\b(x|t|r|q|eta|theta|phi|ul|tl|rl)\b/g,s=>replacements[s]);
  const application="MirroredSeventeenRows (u k) (T k) (R k) (Q k)\n        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))\n        (carry u (k+1)) (carry T (k+1)) (carry R (k+1))";
  if(!X.goal.includes(application)) throw Error("missing row application");
  const auditGoal=X.goal.replace(application,"("+expanded+")");
  const audit="import "+X.module+"\n\n"+X.settings+"example\n"+X.args+" :\n"+auditGoal+" := by\n  simpa only ["+X.module+".MirroredSeventeenRows] using\n    ("+X.module+"."+X.name+" "+names.join(" ")+")\n\n#print axioms "+X.module+"."+X.name+"\n";
  return {source,audit,names,auditGoal,expanded,public_statement:theorem.slice(0,theorem.indexOf(" := by\n"))};
}
