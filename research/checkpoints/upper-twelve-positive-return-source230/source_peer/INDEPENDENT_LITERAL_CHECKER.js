function review230LiteralContracts(files, parser) {
 const s=files["source/OneEightLow111UpperTwelvePositiveReturn.lean"];
 const a=files["source/OneEightLow111UpperTwelvePositiveReturnAudit.lean"];
 const parent=files["reference/OneEightLow111SmallSurvivorSuccessor.lean"];
 const defs=[
  ["Matched",files["reference/NineMatchedAncestorPorts.lean"]],
  ["UpperMismatch",files["reference/ActualAncestorPhaseClosure.lean"]],
  ...["SmallLow110Survivor","SmallLow110SurvivingAt","SmallLow110SurvivingEntry","SmallMatchedNextRange","SmallLow011SelectedRows","SmallLow110NextSupport"].map(n=>[n,parent]),
  ...["UpperTwelveLow011Entry","UpperTwelveReturnedRows","UpperTwelvePositiveReturn"].map(n=>[n,s])
 ];
 defs.forEach(([n,t])=>parser.define(n,t));
 const flatten=x=>x.groups.flatMap(g=>g.names.map(name=>({name,type:g.type})));
 const out=[];
 for(const [index,name] of ["same_upper_twelve_low011_positive_return","same_small_low110_q14_upper_positive_return"].entries()){
  const source=parser.signature(s,name,"theorem"),literal=parser.signature(a,"literal_"+name,"theorem");
  const sg=flatten(source),lg=flatten(literal),expected=index===0?16:18;
  const binders=sg.length===expected&&lg.length===expected&&sg.every((g,i)=>g.name===lg[i].name&&JSON.stringify(parser.normalized(g.type))===JSON.stringify(parser.normalized(lg[i].type)));
  const result=JSON.stringify(parser.normalized(source.result))===JSON.stringify(parser.normalized(literal.result));
  const call=literal.body.replace(/\s+/g," ")==="by exact "+name+" "+sg.map(x=>x.name).join(" ");
  out.push({name,arity:expected,binders,result,fully_applied_literal:call});
 }
 const old=parser.signature(parent,"same_small_low110_surviving_next_support","theorem");
 const current=parser.signature(s,"same_small_low110_q14_upper_positive_return","theorem");
 const result=parser.parse(current.result);
 return {contracts:out,whole_parent_telescope:JSON.stringify(flatten(current).slice(0,17))===JSON.stringify(flatten(old)),whole_parent_result:JSON.stringify(parser.normalizedNode(result.left))===JSON.stringify(parser.normalized(old.result)),named_predicates_absent:!(new RegExp("\\b("+defs.map(x=>x[0]).join("|")+")\\b")).test(a)};
}
return review230LiteralContracts;