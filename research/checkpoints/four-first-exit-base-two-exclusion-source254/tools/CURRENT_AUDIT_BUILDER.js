function buildSource254Audit(ctx){
 const source=ctx.source;
 const sourceNames=[
  "same_lower_four_existing_exit_excludes_twelve",
  "same_small_low110_four_six_eleven_base_two_excluded"
 ];
 const defs=makeDefinitions(ctx.definition_sources.concat([source]));
 const records=[];
 let raw="import OneEightLow111FourBaseTwoExclusion\n\nnamespace P196.Research.OneEightLow111FourBaseTwoExclusionLiteralAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.OneEightLow111FourBaseTwoExclusion\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n/- SOURCE_ONLY_UNCOMPILED. Both complete original17 interfaces and results\n   are expanded literally. The original244 caller result and the SAME\n   selected first finish, full run, exit and conditional support remain.\n   Only U12 at the supplied first exit is excluded; native audit pending. -/\n\n";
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
 raw+="\nend P196.Research.OneEightLow111FourBaseTwoExclusionLiteralAudit\n";
 return {raw,records,definition_count:Object.keys(defs).length,definition_templates:Object.values(defs).map(d=>({name:d.name,params:d.params,ast:d.ast,authority:d.authority||"Exact full retained source definition"})),old_verifiers_executed:false};
}