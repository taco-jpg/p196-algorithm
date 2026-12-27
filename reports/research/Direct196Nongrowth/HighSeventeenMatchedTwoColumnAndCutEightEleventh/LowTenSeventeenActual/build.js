function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const ns="P196.Direct196Nongrowth."+I.module,settings="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth\n";
const source="import P196.Direct196Nongrowth.GroupThreeSevenTenElevenActual\nimport P196.Direct196Nongrowth.GroupThreeTenSeventeenSmallNinthObstruction\n\n/-! SOURCE_ONLY_UNCOMPILED. Whole old full8 retained; SAME canonical F, SAME seventh iterate and all guards. -/\n"+settings+"\nnamespace "+ns+"\n\ntheorem "+I.endpoint+"\n    "+I.domain+" :\n    "+I.result+" := "+I.proof+"\n#print axioms "+I.endpoint+"\n\nend "+ns+"\n";
const audit="import "+ns+"\n\n"+settings+"\nnamespace P196.Audit."+I.module+"\n\ntheorem full_type\n    "+I.domain+" :\n    "+I.result+" := by\n  exact "+ns+"."+I.endpoint+" t W f ht hf hRoom hPrefix hExit\n\n#print axioms full_type\n\nend P196.Audit."+I.module+"\n";
const metadata=JSON.stringify({schema:"p196-endpoints-v1",status:I.status,module:ns,endpoints:[{name:I.endpoint,arguments:8,source:pin(source),audit:pin(audit)}],parent:I.parent.source.pin,physical:I.physical.source.pin,prior_peer:I.prior_peer,native:0},null,2)+"\n";
return{source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},metadata:{raw:metadata,pin:pin(metadata)}};
}