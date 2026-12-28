function buildActualRippleFour(I) {
  const {H,U}=new Function(I.hashAndParser+";return{H,U};")();
  for(const[role,f]of Object.entries(I.files)){
    const p=H.textPin(f.raw);
    if(["bytes","sha256","git_blob"].some(k=>p[k]!==f.pin[k]))throw Error("input identity "+role);
  }
  const parent=I.files.consumer.raw;
  const s=U.signature(parent,"even_residual_growth_image");
  const proof=parent.indexOf(":= by",s.colon);
  if(proof<0)throw Error("parent theorem boundary");
  const result=parent.slice(s.colon+1,proof).trim();
  const appended="(let M := N - 2 * r\n      let v := nextColumns (Crop a r) M\n      let w := nextColumns v (M + 1)\n      carry w (M + 1) = 1 →\n        FourRippleIsolation u w (N + 1) r (M + 1))";
  const type="("+result+") ∧\n    "+appended;
  const opens="open DecimalDigits FoldedDecimal\nopen P196.Direct196Nongrowth.UniformEvenResidual\nopen P196.Direct196Nongrowth.CorrectedGrowthImage\nopen P196.Direct196Nongrowth.CorrectedSecondClock\nopen P196.Direct196Nongrowth.EvenResidualGrowthImage\nopen P196.Direct196Nongrowth.NongrowingFourRippleIsolation\nopen Direct196Nongrowth.K3NotNineFifteenIncomingLower\n";
  const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
  const consumer="import P196.Direct196Nongrowth.NongrowingFourRippleIsolation\nimport P196.Direct196Nongrowth.EvenResidualGrowthImage\n\n/-! SOURCE_ONLY_UNCOMPILED. Retain the entire SAME growth-image result.\nThe only possible corrected carry ripple is at return value4 with following\noriginal reflected carry0, still requiring its full zero-inlet nine-prefix.\nNo additional caller, actual guard or old three-nongrowth reset is used. -/\nnamespace "+I.consumerModule+"\n\n"+opens+options+"\n"+"theorem "+I.consumerEndpoint+s.binderText+":\n    "+type+" := by\n"+I.templates.consumerProof+"\n#print axioms "+I.consumerEndpoint+"\nend "+I.consumerModule+"\n";
  const consumerAudit="import "+I.consumerModule+"\n\n"+opens+"set_option autoImplicit false\nset_option Elab.async false\n\nexample"+s.binderText+":\n    "+type+" := by\n  exact "+I.consumerModule+"."+I.consumerEndpoint+" "+s.names.join(" ")+"\n\n#print axioms "+I.consumerModule+"."+I.consumerEndpoint+"\n";
  const artifacts={core:I.templates.core,coreAudit:I.templates.coreAudit,consumer,consumerAudit};
  const pins=Object.fromEntries(Object.entries(artifacts).map(([k,v])=>[k,H.textPin(v)]));
  return {artifacts,pins,metadata:{schema:"actual-growth-ripple-four-first-build-v1",author:387,status:"SOURCE_ONLY_UNCOMPILED",source_constructions:1,comparison_count:0,public_arities:[11,9],parent:I.files.consumer.pin,prior337:I.prior_growth337,prior711:I.prior_actual711.pin,selected:pins,native:0}};
}
