function buildThreeDepthCalledApi(helper,prior,forest,pin) {
 const needed=["PrefixTreeThreeDepth.projectedForestStepClaim","PrefixTreeThreeDepth.from_projected_tree_step","PrefixTreeThreeDepth.extend_projected_forests","PrefixTreeThreeDepth.append_projected_sources","PrefixTreeThreeDepth.tripleTreeStepClaim","PrefixTreeForest.Forest","PrefixTreeForest.forestMembers","PrefixTreeForest.forestContains","PrefixTreeForest.forestStepClaim","PrefixTreeMembership.PrefixTree","PrefixTreeMembership.members","PrefixTreeMembership.contains","ExceptionalPrefix.partialRaw","ExceptionalPrefix.partialEdgeB","advance","PrefixTreeMixedDepth.trimLast"];
 const generic=needed.map(n=>{const r=helper.records.find(r=>r.qualified_name==="W20ScalarT240."+n);if(!r)throw Error(n);return r;});
 const inherited=prior.records.filter(r=>{const n=r.declaration.name;if(n==="oneGuard")return true;const a=n.match(/^(one|two)(Tree|At|Step)([0-9]+)$/);return a&&22<=+a[3]&&+a[3]<=(a[2]==="Tree"?53:52);});
 if(inherited.length!==189)throw Error("prior API scope");
 const extra=["extend_right","append_sources"].map(name=>{
  const m=new RegExp("^theorem "+name+"\\b","m").exec(forest);if(!m)throw Error(name);
  const tail=forest.slice(m.index),stop=/\n(?=theorem |\/--|#print axioms)/.exec(tail.slice(1));
  const full=(stop?tail.slice(0,stop.index+1):tail).trimEnd(),k=full.indexOf(":=");
  const left=full.slice(0,k),right=full.slice(k+2),type=left.trimEnd(),body=right.trimStart(),separator=left.slice(type.length)+":="+right.slice(0,right.length-body.length);
  if(type+separator+body!==full)throw Error("separator");
  return {module:"P196.W20ScalarT240.PrefixTreeForest",qualified_name:"W20ScalarT240.PrefixTreeForest."+name,source:pin(forest),name,kind:"theorem",full,type,body,separator,full_pin:pin(full+"\n"),type_pin:pin(type+"\n"),body_pin:pin(body+"\n")};
 });
 return {schema:"p196-three-depth-finite185-complete-called-api-v1",generic_records:generic,forest_extension_records:extra,prior_forest_records:inherited,counts:{generic:16,forest_extensions:2,prior:189,total:207},helper_api:"c47098ffc8ee34ad973681502c01241471d4b173",prior_api:"0cc2aa8f2d762e7673b5aaf0446d226200a8755e",prior_source_index:"8fd2461ad5fd9762052c9decdfaca3081b4283dd",qualification:"Complete retained declarations/types/bodies are copied from the exact prior APIs; only the two short Forest extension records are extracted directly from its full unchanged source. No theorem is rerun or strengthened. All imported native qualifications remain separate.",Lean_invocations:0};
}
