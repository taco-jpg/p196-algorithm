function buildAudit(input) {
 const R=new Function(input.reader.text+";return makeTypeReader();")();
 const defs=JSON.parse(JSON.stringify(input.old_definitions));
 const localNames=[...input.source.matchAll(/^def (\w+)/gm)].map(m=>m[1]);
 for(const name of localNames)defs[name]=R.defFrom(input.source,name);
 const N=R.normalizer(defs);
 const firstName="same_selected_five_four_nine_lower_eight_high_return";
 const secondName="same_selected_five_four_nine_immediate_endpoint";
 const first=R.declaration(input.source,firstName);
 const second=R.declaration(input.source,secondName);
 const oldLiteral=R.declaration(input.old_audit,firstName+"_literal");
 const start=input.old_audit.indexOf("theorem "+firstName+"_literal");
 const end=input.old_audit.indexOf("#check "+firstName+"_literal",start);
 const oldBlock=input.old_audit.slice(start,end).trimEnd();
 const right=N(second.resultAst[3]);
 const rendered=new Function("ast","counter",input.renderer.text+";return render(ast);")(right,{next:0});
 const secondBlock="theorem "+secondName+"_literal\n"+
  oldLiteral.groups.map(g=>"    ("+g.name+" : "+g.type+")").join("\n")+
  " :\n    ("+oldLiteral.result+") ∧\n    ("+rendered+") := by\n  exact "+
  secondName+"\n    "+first.groups.map(g=>g.name).join(" ");
 const ns="P196.Research.OneEightLow111LowerEightImmediateEndpoint";
 return "import OneEightLow111LowerEightImmediateEndpointCore\n\nnamespace "+ns+
  "\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n"+
  "/- Complete22/22 literal interfaces. The first complete literal declaration\n   and the entire inherited second result are retained from the exact prior\n   Source288 audit. Every new predicate is expanded with lexical alpha-safe\n   substitution. This audit does not assert native admission. -/\n\n"+
  oldBlock+"\n\n"+secondBlock+"\n\n"+
  [firstName,secondName].flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"]).join("\n")+
  "\n\nend "+ns+"\n";
}

