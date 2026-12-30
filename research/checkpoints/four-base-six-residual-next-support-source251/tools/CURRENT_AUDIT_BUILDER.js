function buildSource251Audit(ctx){
 const source=ctx.source;
 const sourceNames=[
  "same_matched_six_eighteen_return_residual_next_support",
  "same_small_low110_four_six_eleven_base_six_residual_next_support"
 ];
 const defs=makeDefinitions(ctx.definition_sources.concat([source]));
 const records=[];
 let raw="import OneEightLow111FourBaseSixResidualNextSupport\n\nnamespace P196.Research.OneEightLow111FourBaseSixResidualNextSupportLiteralAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.OneEightLow111FourBaseSixResidualNextSupport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n/- SOURCE_ONLY_UNCOMPILED. Both original17 interfaces and complete results\n   are expanded literally. The full250 parent and the SAME first/later\n   selected witnesses are preserved. Local compatible rows are necessary\n   conditions, not complete trajectories or native acceptance. -/\n\n";
 for(const name of sourceNames){
  const decl=literalDeclaration(source,name),args=binders(decl.header),used=new Set();
  if(args.length!==17)throw Error("Wrong current public arity: "+name);
  const expandedArgs=args.map(x=>({name:x.name,type:expand(x.type,defs,used)}));
  const result=expand(parseLean(decl.result),defs,used);
  const literal="literal_"+name;
  raw+="theorem "+literal+"\n";
  raw+=expandedArgs.map(x=>"    ("+x.name+" : "+render(x.type)+")").join("\n");
  raw+=" :\n    "+render(result)+" := by\n  exact "+name+" "+args.map(x=>x.name).join(" ")+"\n\n";
  records.push({source:name,literal,arity:args.length,binder_names:args.map(x=>x.name),used_definitions:[...used].sort(),expanded_result_tokens:lexLean(render(result)).length,full_result:canonicalAst(result),expanded_input_types:expandedArgs.map(x=>({name:x.name,type:canonicalAst(x.type)}))});
 }
 for(const name of sourceNames)raw+="#check literal_"+name+"\n#print axioms literal_"+name+"\n";
 raw+="\nend P196.Research.OneEightLow111FourBaseSixResidualNextSupportLiteralAudit\n";
 return {raw,records,definition_count:Object.keys(defs).length,definition_templates:Object.values(defs).map(d=>({name:d.name,params:d.params,ast:d.ast,authority:d.authority||"Exact full retained source definition"})),old_verifiers_executed:false};
}
