function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact};")(),checks=[];
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks};throw e;}checks.push({name,pass:true});}
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 function exact(name,a){const p=pin(a.raw);for(const k of["git_blob","bytes","sha256"])check(name+" "+k,p[k]===a.pin[k]);}
 exact("donor",I.donor);exact("donor audit",I.donorAudit);exact("Foundation",I.foundation);
 for(const[k,v]of Object.entries(O))exact("new "+k,v);
 check("literal donor declaration",I.donor.raw.includes(I.donorDeclaration));
 check("only private visibility removed",I.publicDeclaration.replace("theorem one_eleven_scalar","private theorem one_eleven_scalar")===I.donorDeclaration);
 check("literal public declaration in source",O.source.raw.includes(I.publicDeclaration));
 const before=P.decl(I.donorDeclaration,"private theorem one_eleven_scalar"),after=P.decl(O.source.raw,"theorem one_eleven_scalar"),audit=P.decl(O.audit.raw,"example");
 check("old full14 domain literal",before.domain===after.domain);
 check("old complete result literal",before.result===after.result);
 check("old whole proof literal",before.body===after.body);
 check("ordered full14",after.names.length===14&&after.names.join(",")===I.arguments.join(","));
 check("audit full14 domain",P.compact(audit.domain)===P.compact(after.domain));
 check("audit whole result",P.compact(audit.result)===P.compact(after.result));
 check("audit entire applied call",P.compact(audit.body)===P.compact("by exact "+I.namespace+".one_eleven_scalar "+I.arguments.join(" ")));
 after.names.forEach((n,k)=>check("audit operand "+k,n===I.arguments[k]));
 check("Foundation only import",O.source.raw.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
 check("source axiom query",O.source.raw.includes("#print axioms one_eleven_scalar"));
 check("audit qualified axiom query",O.audit.raw.includes("#print axioms "+I.namespace+".one_eleven_scalar"));
 check("no proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(O.source.raw));
 check("donor7ce immutable",I.donor.pin.git_blob==="7ce0cc22c4c22a68ca9e462cde4c9334f17f86d7");
 return{schema:"one-eleven-scalar-public-extraction-author-v1",status:"PASS_LITERAL_EXTRACTION_SOURCE_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,donor:I.donor.pin,donorAudit:I.donorAudit.pin,checks:checks.length,results:checks,publicArguments:after.names,arity:14,sourceBuilds:1,successfulComparisons:1,oldScalarReplay:0,nativeInvocations:0};
}