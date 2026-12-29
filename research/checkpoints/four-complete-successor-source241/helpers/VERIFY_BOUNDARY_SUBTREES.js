function verifyCompleteBoundarySubtrees(defs,interfaceResult,api){
 const full=JSON.stringify(interfaceResult.literal_result);
 const cases=[
 ["exact LowerMismatch at the next actual column","LowerMismatch P W ((i+1)+1)"],
 ["exact UpperMismatch at the next actual column","UpperMismatch P W ((i+1)+1)"],
 ["whole base5 minimum including actual Lower/U4 boundary","FourMiddleMinimum P U W L (i+1) 5"],
 ["whole base4 maximum including actual Upper/U14 boundary","FourMiddleMaximum P U W L (i+1) 4"],
 ["whole base5 maximum including matched9/U14 and Upper/U15","FourMiddleMaximum P U W L (i+1) 5"]
 ];
 return cases.map(([name,term])=>{
  const expected=api.canonicalAst(api.expand(api.parseLean(term),defs));
  return{name,term,pass:full.includes(JSON.stringify(expected)),scope:"focused exact expanded boundary subtree",expected};
 });
}
