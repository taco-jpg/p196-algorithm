
const {H,U,bareDecl}=new Function(input.utilities+"return{H,U,bareDecl};")();
if(H.textPin(input.donor).git_blob!=="4d074a92bc0ef718e8a1d958c028fbea37d5e43c")throw Error("exact donor");
const module="P196.Direct196Nongrowth.SixNineNongrowingReturnProfiles";
const endpoint="six_nine_nongrowing_return_profiles";
const helperNames=["back_bit","nongrowing_balance","column_constraints"];
const helpers=helperNames.map(n=>bareDecl(input.donor,n));
const source="import P196.Foundations.LychrelDigitSums\n\n/-! SOURCE_ONLY_UNCOMPILED. Same-row S/V/W nongrowing return with both unforced reflected ports retained. Future V/W are distinct from earlier canonical witnesses. -/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+module+"\n\n"+helpers.join("\n\n")+"\n\n"+input.declaration+"\n\n#print axioms "+module+"."+endpoint+"\nend "+module+"\n";
const sig=U.signature(source,endpoint);if(sig.names.length!==19)throw Error("full19");
const audit="import "+module+"\nset_option autoImplicit false\nset_option Elab.async false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+sig.header.replace("theorem "+endpoint,"theorem audit_"+endpoint)+" := by\n  exact "+module+"."+endpoint+" "+sig.names.join(" ")+"\n\n#print axioms "+module+"."+endpoint+"\n";
return{source,audit,metadata:{schema:"p196-six-nine-nongrowing-return-source-v1",status:"SOURCE_ONLY_UNCOMPILED",module,endpoint,full_arity:19,arguments:sig.names,complete_type:sig.source_type,source:H.textPin(source),audit:H.textPin(audit),donor:H.textPin(input.donor),literal_helpers:helperNames.map((n,j)=>({name:n,pin:H.textPin(helpers[j])})),foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",donor_independent:"d5097344425e04576faac2e9e63b06b1bb572eda",scope:"Root370 exclusive S/V/W full19. Direct386 owns actual guard17 attachment on851faa. Five nongrowing maps, six column constraints; no additional guard or W admissibility.",guard17:"9b2dbc092316eeaa072ce04b0e2f7d03ad59ee2f",native:0,old_program_replay:0,new_orbit_enumeration:0}};
