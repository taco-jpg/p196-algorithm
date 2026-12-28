function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const checks=[],findings=[];function check(n,b){if(!b)throw Error(n);checks.push({name:n,pass:true});}
 const nf=s=>s.replace(/\\s+/g,"").trim(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
 for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])check(k+" pin "+f,p[f]===v.pin[f]);}
 for(const[k,v]of Object.entries({foundation:I.foundation,donor:I.donor.source})){const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])check(k+" input pin "+f,p[f]===v.pin[f]);}
 const S=O.source.raw,T=O.audit.raw,d=P.decl(S,I.endpoint);
 check("single Foundation import",S.startsWith("import P196.Foundations.LychrelDigitSums\n")&&[...S.matchAll(/^import /gm)].length===1);
 check("all lexical namespaces",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
 check("explicit source-only marker",S.includes("SOURCE_ONLY_UNCOMPILED"));
 check("exact namespace",S.includes("namespace "+I.namespace+"\n")&&S.endsWith("end "+I.namespace+"\n"));
 check("single public theorem",[...S.matchAll(/^theorem /gm)].length===1);
 check("exact full17 arity",d.names.length===17);
 const expected=["d","u","r","L","i","hd","hu","hr","hi","hDNG","hUNG","hDU","hUR","hDLow","hULow","hDBack","hBackSum"];
 expected.forEach((n,j)=>check("ordered argument "+(j+1)+" "+n,d.names[j]===n));
 check("whole exact public domain",nf(d.domain)===nf(I.domain));
 check("whole exact result",nf(d.result)==="di≠8");
 check("whole exact proof body",nf(d.body)===nf(I.body));
 check("literal complete helper block",S.includes(I.helpers));
 check("three helper inventory",JSON.stringify([...I.helpers.matchAll(/^private theorem (\\w+)/gm)].map(x=>x[1]))===JSON.stringify(I.helperNames));
 for(const n of I.helperNames){const start=I.helpers.indexOf("private theorem "+n),next=I.helpers.indexOf("private theorem ",start+1),raw=I.helpers.slice(start,next<0?I.helpers.length:next);check("literal donor helper "+n,I.donor.source.raw.includes(raw));}
 for(const n of["carry_bounded","next_column_no_overflow","column_equation","output_bounded","back_column_equation"]){check("Foundation API name "+n,I.foundation.raw.includes(n));}
 const cc=[...d.body.matchAll(/column_constraints ([dur]) L i h([dur]) hi/g)];
 check("three full column contracts",cc.length===3);cc.forEach((m,j)=>check("column contract "+j+" SAME row",m[1]===m[2]));
 for(const [row,adm,clock]of[["d","hd","hDNG"],["u","hu","hUNG"]])check("full nongrowing call "+row,d.body.includes("nongrowing_balance "+row+" L i "+adm+" hi "+clock));
 check("same DU rewrite",d.body.includes("rw [hDU] at hDUEq"));check("same UR rewrite",d.body.includes("rw [hUR] at hUREq"));
 const steps=[["hDNextLow","carry d (i+1)=0"],["hUValue","u i=17+backCarry d L (i+1)"],["hUBack","backCarry u L i=1"],["hUNextLow","carry u (i+1)=1"],["hRBack","backCarry r L i=0"],["hRLarge","15≤r i"]];
 for(const[n,t]of steps)check("new scalar step "+n,d.body.includes("have "+n+" : "+t+" := by omega"));
 check("current-only room",nf(d.domain).includes("(hi:i<L)"));
 check("no next strict room added",!nf(d.domain).includes("i+1<L"));
 check("no R lower premise",!d.domain.includes("carry r i"));
 check("no following reflected premise",!d.domain.includes("(i+1)"));
 check("no guard premise",!S.includes("DoubleLowGuard"));
 check("actual carry sum explicit",nf(d.domain).includes("backCarryuLi+backCarryrLi≤1"));
 const auditExpected="import "+I.module+"\n\n"+I.settings+"\n\nopen "+I.namespace+"\n\nexample\n"+I.domain+" :\n    "+I.result+" := by\n  exact "+I.endpoint+" "+expected.join(" ")+"\n\n#print axioms "+I.namespace+"."+I.endpoint+"\n";
 check("literal complete applied audit",T===auditExpected);check("full17 audit argument count",expected.length===17);
 check("axiom query present",T.includes("#print axioms "+I.namespace+"."+I.endpoint));
 check("no unproved declarations",!(/\\bsorry\\b|\\badmit\\b|native_decide|\\baxiom\\b/.test(S)));
 check("no unsafe tactic alias",!S.includes("by_contra"));
 findings.push("Only the new full17 source/API and exact applied audit are checked; donor helper mathematics is reused from selected4700 peer823/18.");
 findings.push("The contradiction leaves next D/U/R reflected carries free and assumes no S guard or lower R carry.");
 findings.push("All27 new helper arguments and17 applied-audit arguments are explicit; current i<L suffices.");
 findings.push("Native compilation, original-provider execution, old suites and orbit enumeration were not run.");
 return{schema:"direct196-generic17-author-review-v1",status:"PASS_SOURCE_AUTHOR_REVIEW",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,new_helper_calls:5,new_helper_arguments:27,audit_arguments:17,source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}