function buildGrowingOneFollowing(I) {
 const {H,U}=new Function(I.utility+"return {H,U};")();
 if(H.textPin(I.parent.raw).git_blob!==I.parent.pin.git_blob)throw Error("parent");
 if(H.textPin(I.strong.raw).git_blob!==I.strong.pin.git_blob)throw Error("strong");
 const prior=U.signature(I.parent.raw,"growing_one_free_future_joined_range");
 const helper=U.decl(I.helper_donor.raw,"back_bit");
 const result="("+prior.returnType+") ∧\n    (s i=11 → "+I.following+")";
 const source="import P196.Direct196Nongrowth.GrowingOneFreeFutureJoinedRange\nimport P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet\n\n/-! SOURCE_ONLY_UNCOMPILED. The entire joined35 result is retained. The conditional S=11 consequence uses an explicit SAME whole Q-to-S map and the existing stronger one-back theorem; no new ray induction is introduced. -/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+I.namespace+"\n\n"+helper+"\ntheorem "+I.endpoint+I.header+" :\n    "+result+" := "+I.proof+"\nend "+I.namespace+"\n";
 const sg=U.signature(source,I.endpoint);if(sg.names.length!==36)throw Error("full36");
 const audit="import "+I.module+"\n\nset_option autoImplicit false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\nexample"+I.header+" :\n    "+result+" := by\n  exact "+I.namespace+"."+I.endpoint+"\n    "+I.arguments.join(" ")+"\n\n#print axioms "+I.namespace+"."+I.endpoint+"\n";
 const ledger={schema:"p196-growing-one-following-caller-ledger-v1",endpoint:I.endpoint,arguments:I.arguments,public_arguments:36,complete_type:sg.source_type,conclusions:{whole_joined35:"h.1",conditional_following:"h.2"},supplier_calls:[{name:"growing_one_free_future_joined_range",arguments:35},{name:"previous_nine_zero_low_one_back_impossible",arguments:14,index:"i+1",room:"Derived from retained freeA next-low-zero room; no extra room caller."},{name:"back_bit",arguments:4,applications:2}],supplier_arguments:57,audit_arguments:36,free_following_port:"backCarry v (N+1) (i+1) stays free, bounded only by its original admissibility."};
 const metadata={schema:"p196-growing-one-following-source-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:36,source:H.textPin(source),audit:H.textPin(audit),complete_type:sg.source_type,dependencies:I.dependency_status,helper:{name:"back_bit",literal_donor:I.helper_donor.pin,computed_body:H.textPin(helper)},source_corrections:0,audit_corrections:0,native:{execution:null,object:null,admission:null,activation:null}};
 return{source,audit,metadata,ledger};
}
