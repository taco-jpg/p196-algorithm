function buildNongrowingOneBackMinimum(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
const open="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n";
const source=I.imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. A current-column lower bound under exact reflected-carry alternatives. No following map, future guard, or actual196 occurrence is assumed. -/\n"+options+open+"namespace "+I.module+"\n\n"+I.physical_helpers+I.arithmetic_helpers+"theorem "+I.endpoint+"\n    "+I.signature+" := by\n"+I.proof+"\n#print axioms "+I.module+"."+I.endpoint+"\nend "+I.module+"\n";
const sig=U.signature(source,I.endpoint);
if(sig.names.length!==16)throw Error("public arity");
const audit="import "+I.module+"\nset_option autoImplicit false\nset_option Elab.async false\n"+open+"\ntheorem audit_"+I.endpoint+"\n    "+sig.source_type+" := by\n  exact "+I.module+"."+I.endpoint+" "+sig.names.join(" ")+"\n\n#print axioms "+I.module+"."+I.endpoint+"\n";
const metadata=U.json({schema:"p196-nongrowing-one-back-minimum-metadata-v1",module:I.module,endpoint:I.endpoint,full_arity:16,arguments:sig.names,complete_type:sig.source_type,source:H.textPin(source),audit:H.textPin(audit),status:I.status,ownership:I.ownership,reused:I.reuse,native:null,independent:"PENDING"});
return {source,audit,metadata};
}
