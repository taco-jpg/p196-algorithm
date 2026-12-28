function buildEarlierEighteenFollowingOneK(I){
 const {H,U}=new Function(I.utility+"return {H,U};")();
 const signature=I.header+"("+I.parent_return+") ∧\n    ("+I.append+")";
 const source=I.imports.map(x=>"import "+x).join("\n")+"\n\n"+
 "/-! SOURCE_ONLY_UNCOMPILED. Whole34 and both zero-K preimages are retained; a separate one-K implication uses the SAME next-index maps. -/\n"+
 "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
 "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+I.module+"\n\n"+
 I.physical_helpers+"\n\n"+I.arithmetic_helpers+"\n"+
 "theorem "+I.endpoint+"\n    "+signature+" := by\n"+I.proof+"\n\n"+
 "#print axioms "+I.module+"."+I.endpoint+"\nend "+I.module+"\n";
 const S=U.signature(source,I.endpoint);
 const audit="import "+I.module+"\nset_option autoImplicit false\nset_option Elab.async false\n"+
 "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
 "theorem audit_"+I.endpoint+"\n    "+signature+" := by\n  exact "+I.module+"."+I.endpoint+" "+S.names.join(" ")+"\n\n"+
 "#print axioms "+I.module+"."+I.endpoint+"\n";
 const metadata=U.json({schema:"p196-earlier-eighteen-following-one-k-metadata-v1",module:I.module,endpoint:I.endpoint,full_arity:S.names.length,arguments:S.names,complete_type:S.source_type,source:H.textPin(source),audit:H.textPin(audit),retained_parent:I.parent.pin,whole_parent:true,zero_K_branches:"Both M0/M9 preimages remain literal in the first conjunct.",reused:I.reuse,ownership:I.ownership,status:I.status,independent:"PENDING",native:null});
 return {source,audit,metadata};
}
