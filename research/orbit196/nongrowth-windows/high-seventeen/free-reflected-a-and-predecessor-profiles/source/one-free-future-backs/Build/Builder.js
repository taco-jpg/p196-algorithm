function buildGrowingOneFreeFuture(I) {
  "use strict";
  const {H,U}=new Function(I.utility+"return {H,U};")();
  for(const k of ["donor","base","base_qualification"]) {
    if(H.textPin(I[k].raw).git_blob!==I[k].pin.git_blob) throw Error("input pin "+k);
  }
  const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
  const opens="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n";
  const helpers=I.helper_names.map(n=>U.decl(I.donor.raw,n));
  const source="import P196.Foundations.LychrelDigitSums\n\n"+
    "/-! SOURCE_ONLY_UNCOMPILED. Previous-Q-one current-column profiles with both current S/V reflected carries free. The existing guard is retained; no next guard or actual196 occurrence is assumed. -/\n"+
    options+opens+"namespace "+I.module+"\n\n"+helpers.join("\n")+"\n"+I.private_scalars+"\n"+
    "theorem "+I.endpoint+"\n"+I.header+" :\n    "+I.result+" := by\n"+I.proof+
    "\n#print axioms "+I.module+"."+I.endpoint+"\nend "+I.module+"\n";
  const sig=U.signature(source,I.endpoint);
  if(sig.names.length!==21||JSON.stringify(sig.names)!==JSON.stringify(I.arguments)) throw Error("public21");
  const audit="import "+I.module+"\n\n"+options+opens+"\n"+
    "theorem audit_"+I.endpoint+"\n"+I.header+" :\n    "+I.result+" := by\n"+
    "  exact @"+I.module+"."+I.endpoint+" "+I.arguments.join(" ")+"\n\n"+
    "#print axioms "+I.module+"."+I.endpoint+"\n";
  const metadata={schema:"p196-growing-one-free-future-source-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:21,top_level_fields:7,future_families:9,source:H.textPin(source),audit:H.textPin(audit),complete_type:sig.source_type,imports:["P196.Foundations.LychrelDigitSums"],helpers:helpers.map((raw,k)=>({name:I.helper_names[k],pin:H.textPin(raw),donor:I.donor.pin,literal:true})),private_scalar_names:["guarded_one_to_eleven_values","growing_one_small_profile","growing_one_eleven_profile"],historical_conditional_source:I.historical_source_preserved,qualification:I.base_qualification.pin,scope:I.actual_scope,source_corrections:0,audit_corrections:0,native:I.native};
  const bs=U.signature(I.base.raw,"growing_one_with_zero_future_backs_ports");
  const ledger={schema:"p196-growing-one-free-future-caller-ledger-v1",arguments:sig.names,complete_type:sig.source_type,domain_change:{original_binders:bs.binderText,selected_binders:sig.binderText,change:"Remove exactly the current Sback0/Vback0 conjuncts; retain previousQback0/Wback0 and every other caller."},current_back_cases:[[0,0],[0,1],[1,0]],excluded_back_pair:[1,1],S_values:[1,4,5,6,9,10,11],Q_values:[0,3,4,5,8,9,12,13,14,17,18],future_families:9,following_bits:"The formulas retain the actual following Q/S/V reflected carries. They are fixed only in explicitly forced subcases.",room:"Original 0<i and i<N only; next room follows conditionally when next Q lower carry is zero.",scope:I.actual_scope};
  return {source,audit,metadata:U.json(metadata),ledger:U.json(ledger)};
}