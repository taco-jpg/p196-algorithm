function finalCheck(I,H){
const R=[],F=[];function ck(label,a,b){const ok=H.equal(a,b);R.push({label,ok});if(!ok)F.push({label,actual:a,expected:b});}
const A=JSON.parse(I.API.raw),D=JSON.parse(I.DECLARATIONS.raw),T=JSON.parse(I.TYPES.raw),K=JSON.parse(I.CONTRACTS.raw);
ck("API.source",A.subject.source,I.SOURCE.pin);ck("API.fullsource",A.subject.full_source_utf8,I.SOURCE.raw);ck("API.driver",A.subject.driver,I.DRIVER.pin);ck("API.fulldriver",A.subject.full_driver_utf8,I.DRIVER.raw);
ck("API.own",A.own_declarations,D.declarations);ck("API.types",A.public_types,T.types);ck("API.contracts",A.direct_defining_contracts,K.contracts);
for(const[field,tag]of [["complete_declarations","DECLARATIONS"],["used_defining_contracts","CONTRACTS"],["standard_library_contracts","SDK"],["dependency_closure","CLOSURE"]])ck(field,A[field].document,I[tag].pin);
for(const[field,tag]of [["full_type_packet","TYPES"],["current_qualification","QUALIFICATION"],["whole_addition","ADDITION"],["literal_reuse","REUSE"],["source_packet","SOURCE_PACKET"],["WORK","WORK"],["source_inverse","SOURCE_INVERSE"]])ck(field,A[field],I[tag].pin);
ck("audits",A.ordered_axiom_audits,T.ordered_axiom_audits);ck("count.source",A.counts.source_bytes,I.SOURCE.pin.bytes);ck("count.driver",A.counts.driver_bytes,I.DRIVER.pin.bytes);ck("count.types",A.counts.full_public_types,T.types.length);ck("count.SDK",A.counts.SDK_contracts,JSON.parse(I.SDK.raw).contracts.length);
for(const row of I.inverseRows){const x=JSON.parse(row.inverse.raw);ck(row.tag+".before.pin",H.textPin(x.full_before_utf8),x.before);ck(row.tag+".after.pin",H.textPin(x.full_after_utf8),x.after);ck(row.tag+".before",x.full_before_utf8,row.before.raw);ck(row.tag+".after",x.full_after_utf8,row.after.raw);}
ck("static.zero",JSON.parse(I.CHECKS.raw).findings,[]);ck("core.zero",JSON.parse(I.CORE_CHECKS.raw).findings,[]);
return {schema:"P196_LONGCAP_CURRENT_API_AND_INVERSES_FINAL_CHECKS_V1",comparisons:R.length,findings:F,checks:R,execution:"Pure metadata joins only."};
}
