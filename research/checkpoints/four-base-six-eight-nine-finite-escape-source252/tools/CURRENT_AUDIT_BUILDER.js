function buildSource252Audit(ctx){
 const source=ctx.source;
 const sourceNames=[
  "same_triple_nine_low110_has_finite_first_escape",
  "same_matched_six_eighteen_return_eight_nine_finite_escape",
  "same_small_low110_four_six_eleven_base_six_eight_nine_finite_escape"
 ];
 const expectedArities=[18,17,17];
 const defs=makeDefinitions(ctx.definition_sources.concat([source]));
 const records=[];
 let raw="import OneEightLow111FourBaseSixEightNineFiniteEscape\n\nnamespace P196.Research.OneEightLow111FourBaseSixEightNineFiniteEscapeLiteralAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.OneEightLow111FourBaseSixEightNineFiniteEscape\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n/- SOURCE_ONLY_UNCOMPILED. Complete18/17/17 input telescopes and results.\n   The complete251 parent and both SAME selected return witnesses remain\n   literal. The new finite escape retains every actual c0/c1 exit and\n   only the internally proved exit-column room. Native admission pending. -/\n\n";
 for(let index=0;index<sourceNames.length;index++){
  const name=sourceNames[index],decl=literalDeclaration(source,name),args=binders(decl.header),used=new Set();
  if(args.length!==expectedArities[index])throw Error("Wrong current public arity: "+name);
  const expandedArgs=args.map(x=>({name:x.name,type:expand(x.type,defs,used)}));
  const result=expand(parseLean(decl.result),defs,used);
  const literal="literal_"+name;
  raw+="theorem "+literal+"\n";
  raw+=expandedArgs.map(x=>"    ("+x.name+" : "+render(x.type)+")").join("\n");
  raw+=" :\n    "+render(result)+" := by\n  exact "+name+" "+args.map(x=>x.name).join(" ")+"\n\n";
  records.push({source:name,literal,arity:args.length,binder_names:args.map(x=>x.name),used_definitions:[...used].sort(),expanded_result_tokens:lexLean(render(result)).length,full_result:canonicalAst(result),expanded_input_types:expandedArgs.map(x=>({name:x.name,type:canonicalAst(x.type)}))});
 }
 for(const name of sourceNames)raw+="#check literal_"+name+"\n#print axioms literal_"+name+"\n";
 raw+="\nend P196.Research.OneEightLow111FourBaseSixEightNineFiniteEscapeLiteralAudit\n";
 return {raw,records,definition_count:Object.keys(defs).length,old_verifiers_executed:false};
}
