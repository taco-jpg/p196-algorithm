function buildM18ZeroK(input) {
 const {H,U,bareDecl}=new Function(input.utilities+"return{H,U,bareDecl};")();
 const module="P196.Direct196Nongrowth.GrowingPreviousEighteenZeroK";
 const endpoint="growing_previous_eighteen_zero_k_profiles";
 const helpers=["back_bit","column_constraints","growing_balance","nongrowing_balance"].map(n=>bareDecl(input.donor,n)).join("\n\n");
 const source="import P196.Foundations.LychrelDigitSums\nimport P196.Direct196Nongrowth.GrowingPreviousNineMixedZeroBacks\n\n/-! SOURCE_ONLY_UNCOMPILED. Conditional next-column contraction for the two zero-K-reflected profiles. No actual196 occurrence or global exclusion. -/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+module+"\n\n"+helpers+"\n\n"+input.declaration+"\n#print axioms "+module+"."+endpoint+"\nend "+module+"\n";
 const sig=U.signature(source,endpoint);
 const audit="import "+module+"\nset_option autoImplicit false\nset_option Elab.async false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\ntheorem audit_"+endpoint+"\n    "+sig.binderText+" :\n    "+sig.returnType+" := by\n  exact "+module+"."+endpoint+" "+sig.names.join(" ")+"\n\n#print axioms "+module+"."+endpoint+"\n";
 return{source,audit,metadata:{schema:"p196-M18-zeroK-first-source-v1",status:"SOURCE_ONLY_UNCOMPILED_AUTHOR_PENDING",module,endpoint,full_arity:sig.names.length,arguments:sig.names,complete_type:sig.source_type,source:H.textPin(source),audit:H.textPin(audit),donor:H.textPin(input.donor),obstruction:H.textPin(input.obstruction),scope:input.scope,native:null}};
}