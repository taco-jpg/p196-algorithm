function buildMinimalNineLiteral(source,T){
 const R=new Function(T.reader.text+";return makeTypeReader();")();
 const nat=new Function(T.explicit_nat_binders.text+";return nat;")();
 const aliases=new Function(T.zero_argument_alias.text+";return aliases;")();
 const N=R.normalizer(Object.fromEntries(Object.entries(T.definitions).map(([n,d])=>[n,{params:d.params,ast:nat(aliases(d.ast))}])));
 const render=new Function("counter",T.renderer.text+";return render;")({next:0});
 const C=a=>N(nat(aliases(a)));
 const ns="P196.Research.OneEightLow111FirstHitHeadElevenMinimalNinePredecessor";
 const lines=["import OneEightLow111FirstHitHeadElevenMinimalNinePredecessorCore","",
 "namespace "+ns+"LiteralAudit",
 "open DecimalDigits FoldedDecimal Lychrel196 DecimalWidthGrowth NormalizationBridge",
 "open OverflowCarryNormalization CarryHistory SevenColumnProjection",
 "open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.FullProfiledFrontier",
 "open P196.Research.OneEightLow111FirstHitOddHighNineCorridor",
 "open P196.Research.OneEightLow111FirstHitGrowingSmallPrefix",
 "open P196.Research.OneEightLow111FirstHitHeadElevenSmallPrefix",
 "open P196.Research.OneEightLow111FirstHitHeadElevenZeroSecondBoundary",
 "open P196.Research.OneEightLow111FirstHitHeadElevenZeroRunAncestry",
 "open P196.Research.OneEightLow111FirstHitHeadElevenZeroRunLate","",
 "set_option autoImplicit false","set_option Elab.async false",
 "set_option maxRecDepth 10000","set_option maxHeartbeats 8000000",""];
 for(const spec of T.interfaces){
  const d=R.declaration(source,spec.name);
  lines.push("theorem "+spec.literal);
  for(const g of d.groups)lines.push("    ("+g.name+" : "+render(C(g.ast))+")");
  lines.push("    : "+render(C(d.resultAst))+" := by");
  lines.push("  exact "+ns+"."+spec.name+(d.groups.length?" "+d.groups.map(g=>g.name).join(" "):""));
  lines.push("");
 }
 for(const spec of T.interfaces){lines.push("#check "+ns+"LiteralAudit."+spec.literal);lines.push("#print axioms "+ns+"LiteralAudit."+spec.literal);}
 lines.push("","end "+ns+"LiteralAudit","");
 return lines.join("\n");
}
