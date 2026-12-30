function buildSource256Audit(ctx,U){
 const source=ctx.source,defs=ctx.definitions,names=[
  "same_two_nongrowing_small_no_eighteen",
  "same_growing_future_no_adjacent_eighteen",
  "same_selected_lower_four_exit_is_immediate",
  "same_complete_phase_b_global_small_four_immediate_exit"
 ];
 let text="import OneEightLow111GlobalSmallFourImmediateExit\n\nnamespace P196.Research.OneEightLow111GlobalSmallFourImmediateExitLiteralAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.OneEightLow111GlobalSmallFourImmediateExit\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n/- SOURCE_ONLY_UNCOMPILED. Complete8/9/17/31 interfaces and full results.\n   The accepted HeadTen parent literal result is retained byte-exact.\n   All new project predicates and all Admissible input predicates are expanded.\n   No caller premise or selected endpoint is replaced. -/\n\n";
 const records=[];
 for(let i=0;i<names.length;i++){
  const name=names[i],d=U.literalDeclaration(source,name),sourceArgs=U.binders(d.header),used=new Set();
  let args,resultText,result;
  if(i<3){
   args=sourceArgs.map(x=>({name:x.name,type:U.expand(x.type,defs,used)}));
   result=U.expand(U.parseLean(d.result),defs,used);
   resultText=U.render(result);
  }else{
   const old=ctx.global_literal_parent;
   args=U.binders(old.header).map(x=>({name:x.name,type:U.expand(x.type,defs,used)}));
   const current=U.parseLean(d.result),parent=U.parseLean(ctx.global_source_parent.result);
   if(current.k!=="op"||current.op!=="∧")throw Error("global conjunction absent");
   if(JSON.stringify(U.canonicalAst(current.a))!==JSON.stringify(U.canonicalAst(parent)))throw Error("original global parent changed");
   const added=U.expand(current.b,defs,used),oldLiteral=U.parseLean(old.result);
   result={k:"op",op:"∧",a:oldLiteral,b:added};
   resultText="("+old.result+") ∧\n    "+U.render(added);
  }
  if(sourceArgs.length!==[8,9,17,31][i]||args.length!==sourceArgs.length)throw Error("wrong current arity");
  text+="theorem literal_"+name+"\n"+args.map(x=>"    ("+x.name+" : "+U.render(x.type)+")").join("\n")+" :\n    "+resultText+" := by\n  exact "+name+" "+sourceArgs.map(x=>x.name).join(" ")+"\n\n";
  records.push({name,literal:"literal_"+name,arity:sourceArgs.length,binder_names:sourceArgs.map(x=>x.name),used_definitions:[...used].sort(),result_tokens:U.lexLean(resultText).length,expanded_types:args.map(x=>({name:x.name,type:U.canonicalAst(x.type)})),result:U.canonicalAst(result)});
 }
 for(const name of names)text+="#check literal_"+name+"\n#print axioms literal_"+name+"\n";
 text+="\nend P196.Research.OneEightLow111GlobalSmallFourImmediateExitLiteralAudit\n";
 return {body:text,records};
}
