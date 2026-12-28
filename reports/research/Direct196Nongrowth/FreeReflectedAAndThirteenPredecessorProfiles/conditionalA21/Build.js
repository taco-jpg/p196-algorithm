function buildOnePorts(I) {
 const {H,U}=new Function(I.utility+"return {H,U};")();
 const old=U.signature(I.base.raw,I.base_name);
 if(old.names.length!==21)throw Error("base arity");
 const from="(hQPrevious : q (i-1)=2)",to="(hQPrevious : q (i-1)=1)";
 if(U.count(old.binderText,from)!==1)throw Error("inlet replacement");
 const binders=old.binderText.replace(from,to);
 const helper=U.decl(I.helper_donor.raw,"growing_balance");
 const declaration="theorem "+I.target+binders+":\n    "+I.result+" := "+I.proof+"\n";
 const imports="import P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards\nimport P196.Direct196Nongrowth.NongrowingFourTenSmallFuture\n";
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const opens="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n";
 const fqn=I.module+"."+I.target;
 const source=imports+"\n/-! SOURCE_ONLY_UNCOMPILED. Previous-Q-one composition of the existing two full12 bounds. Current Q is forced to zero by its actual reflected equation; following S/V reflected carries remain free. -/\n"+options+opens+"namespace "+I.module+"\n\n"+helper+"\n"+declaration+"\n#print axioms "+fqn+"\nend "+I.module+"\n";
 const audit="import "+I.module+"\nset_option autoImplicit false\nset_option Elab.async false\n"+opens+"\ntheorem audit_"+I.target+binders+":\n    "+I.result+" := by\n  exact "+fqn+" "+old.names.join(" ")+"\n\n#print axioms "+fqn+"\n";
 const meta={schema:"p196-growing-one-zero-future-ports-metadata-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.target,source:H.textPin(source),audit:H.textPin(audit),public_arity:21,arguments:old.names,return_fields:16,complete_type:U.signature(source,I.target).source_type,domain_change:{donor:I.base.pin,find:from,replace:to,changes:1},literal_helper:{donor:I.helper_donor.pin,declaration:"growing_balance",pin:H.textPin(helper)},dependencies:I.dependencies,free_bits:["backCarry q N (i+1)","backCarry s (N+1) (i+1)","backCarry v (N+1) (i+1)"],derived_new_room:"i+1<N; no extra caller room",native:{execution:null,object:null,admission:null,controller:null},old_proofs_replayed:false};
 const ledger={schema:"p196-growing-one-zero-future-ports-ledger-v1",module:I.module,endpoint:I.target,arguments:old.names,complete_type:meta.complete_type,fields:I.result.split("∧").map((x,index)=>({index:index+1,type:x.trim()})),domain_inverse:{selected_binders:binders,original_binders:old.binderText,exact_inverse:binders.replace(to,from)===old.binderText},scope:"Exact same21 domain as B21 except previousQone; no new guard, fixed following bit, or room premise. No actual24 attachment."};
 return {source,audit,metadata:U.json(meta),ledger:U.json(ledger)};
}
