function checkRepair(I,P,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const a=P.declarations(I.before),b=P.declarations(I.after),ea=P.auditExamples(I.audit);
 add("before exact source",H(I.before).git_blob==="afa5ace84e6a829a91ca471a4ebb52896ddaec96");
 add("after exact source",H(I.after).git_blob==="108165f8d632d9b18b682aa2ee88375766a8cb44");
 add("audit exact unchanged",H(I.audit).git_blob==="c9a0f35fccad4cdd516d02a8d963ef3516508ece");
 add("one old span",I.before.split(I.oldSpan).length===2);
 add("forward frame",I.before.replace(I.oldSpan,I.newSpan)===I.after);
 add("inverse frame",I.after.replace(I.newSpan,I.oldSpan)===I.before);
 add("21 declaration inventory",a.length===21&&b.length===21);
 for(let i=0;i<a.length;i++){
   add("unchanged identity/type "+a[i].name,b[i].name===a[i].name&&b[i].kind===a[i].kind&&b[i].private===a[i].private&&b[i].raw_type===a[i].raw_type);
   if(a[i].name!=="nongrowing_two_five_upper")add("unchanged whole declaration "+a[i].name,b[i].whole===a[i].whole);
 }
 const pub=b.filter(x=>!x.private);
 add("one unchanged public endpoint",pub.length===1&&pub[0].name==="actual196_two_five_upper_even_incoming_profile");
 add("13 public explicit arguments",P.explicitArguments(pub[0].raw_type).length===13);
 add("one full audit type",ea.length===1&&ea[0].raw_type.trim()===pub[0].raw_type.trim());
 add("raw2818 public type",H(pub[0].raw_type).bytes===2818);
 add("no proof escape tokens",!(/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(I.after)));
 add("only original Foundation import",I.after.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
 add("exact private change",b.filter((x,i)=>x.whole!==a[i].whole).map(x=>x.name).join(",")==="nongrowing_two_five_upper");
 return {schema:"p196-two-five-upper-even-parity-repair-source-checks-v1",status:"SOURCE_CHECKS_ONLY_NATIVE_PENDING",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,native_invocations:0};
}
