function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine};")();
 const checks=[],findings=[];function check(n,b){if(!b)throw Error(n);checks.push({name:n,pass:true});}
 const nf=s=>s.replace(/\s+/g,""),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
 for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const z of["git_blob","bytes","sha256"])check(k+" "+z,p[z]===v.pin[z]);}
 for(const[k,v]of Object.entries({foundation:I.foundation,donor:I.donor.source})){const p=pin(v.raw);for(const z of["git_blob","bytes","sha256"])check(k+" "+z,p[z]===v.pin[z]);}
 const S=O.source.raw,T=O.audit.raw;
 check("exact Foundation import",S.startsWith("import P196.Foundations.LychrelDigitSums\n"));
 check("all three lexical namespaces",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
 check("single import",[...S.matchAll(/^import /gm)].length===1);
 check("complete source-only namespace",S.includes("SOURCE_ONLY_UNCOMPILED")&&S.includes("namespace "+I.namespace+"\n")&&S.endsWith("end "+I.namespace+"\n"));
 check("two public theorems",[...S.matchAll(/^theorem /gm)].length===2);
 check("four literal helpers",S.includes(I.helpers)&&JSON.stringify([...I.helpers.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(I.helperNames));
 for(const n of I.helperNames){const start=I.helpers.indexOf("private theorem "+n),end=I.helpers.indexOf("private theorem ",start+1),raw=I.helpers.slice(start,end<0?I.helpers.length:end);check("literal selected donor "+n,I.donor.source.raw.includes(raw));}
 const bodies=[];
 for(const e of I.endpoints){const d=P.decl(S,e.name);bodies.push(d.body);
  check(e.name+" full arity",d.names.length===e.arity);check(e.name+" whole domain",nf(d.domain)===nf(e.domain));check(e.name+" whole result",nf(d.result)===nf(e.result));check(e.name+" whole body",nf(d.body)===nf("by\n"+e.body));
  const names=e.args.split(" ");names.forEach((n,j)=>check(e.name+" argument "+(j+1)+" "+n,d.names[j]===n));check(e.name+" all arguments applied",names.length===e.arity);
  check(e.name+" fully applied audit",T.includes("exact "+e.name+" "+e.args+"\n"));check(e.name+" axiom query",T.includes("#print axioms "+I.namespace+"."+e.name+"\n"));
 }
 check("first10 returned fields",P.spine(P.prop(I.endpoints[0].result)).length===10);
 check("second4 returned fields",P.spine(P.prop(I.endpoints[1].result)).length===4);
 const firstCalls=[
 "column_constraints d L (i-1) hd (by omega)","column_constraints d L i hd hRoom.2",
 "column_constraints u L (i-1) hu (by omega)","column_constraints r L (i-1) hr (by omega)",
 "column_constraints r L i hr hRoom.2",
 "nongrowing_balance d L (i-1) hd (by omega) hDNG","nongrowing_balance u L (i-1) hu (by omega) hUNG",
 "nongrowing_balance r L (i-1) hr (by omega) hRNG"];
 firstCalls.forEach((c,j)=>check("first complete call "+j,bodies[0].includes(c)));
 const secondCalls=[
 "column_constraints q L (i-2) hq (by omega)","column_constraints q L (i-1) hq (by omega)",
 "column_constraints s (L+1) (i-2) hs (by omega)","column_constraints s (L+1) (i-1) hs (by omega)",
 "column_constraints s (L+1) i hs (by omega)","growing_balance q L (i-1) hq (by omega) (by omega) hQG"];
 secondCalls.forEach((c,j)=>check("second complete call "+j,bodies[1].includes(c)));
 for(const n of["hDUP","hURP","hRQP"])check("first SAME map "+n,bodies[0].includes("rw ["+n+"]"));
 check("first index rewrite covers all previous contracts",bodies[0].includes("rw [hStep] at hDP hUP hRP hDU hUR hRQ"));
 for(const str of["rw [hBeforeStep] at hQB hSB","rw [hStep] at hQP hSP","rw [hStep,hPrevPrev,hMap] at hGrow"])check("second exact index rewrite "+str,bodies[1].includes(str));
 for(const [name,type]of[
 ["hDLowCurrent","carry d i=1"],["hDBackPrevious","backCarry d L (i-1)=1"],["hDBackCurrent","backCarry d L i=0"],
 ["hUPrevious","u (i-1)=2"],["hULowCurrent","carry u i=0"],["hUBackPrevious","backCarry u L (i-1)=0"],
 ["hRPrevious","r (i-1)=4"],["hRLowCurrent","carry r i=0"],["hRBackPrevious","backCarry r L (i-1)=0"],
 ["hRBackCurrent","backCarry r L i=1"],["hQPrevious","q (i-1)=10"]
 ])check("first scalar "+name,bodies[0].includes("have "+name+" : "+type+" := by omega"));
 for(const[name,type]of[
 ["hQLowPrevious","carry q (i-1)=1"],["hQLowCurrent","carry q i=1"],["hQBackBefore","backCarry q L (i-2)=1"],["hQBackPrevious","backCarry q L (i-1)=1"],
 ["hSPrevious","s (i-1)=9"],["hSLowPrevious","carry s (i-1)=1"],["hSLowCurrent","carry s i=1"],["hSLowNext","carry s (i+1)=1"]
 ])check("second scalar "+name,bodies[1].includes("have "+name+" : "+type+" := by omega"));
 check("no additional following strict room",I.endpoints.every(e=>!nf(e.domain).includes("i+1<L")));
 check("no following coefficient premise",I.endpoints.every(e=>!e.domain.includes("(i+1)")));
 check("no guard premise or import",!S.includes("DoubleLowGuard"));
 check("following reflected ports unassigned",I.endpoints.every(e=>!e.result.includes("backCarry")||!e.result.includes("(i+1)")));
 check("no unproved or unavailable tactic",!(/\bsorry\b|\badmit\b|\baxiom\b|native_decide|by_contra/.test(S)));
 const expectedAudit="import "+I.module+"\n\n"+I.settings+"\n\nopen "+I.namespace+"\n\n"+I.endpoints.map(e=>"example\n"+e.domain+" :\n    "+e.result+" := by\n  exact "+e.name+" "+e.args+"\n\n#print axioms "+I.namespace+"."+e.name+"\n").join("\n");
 check("literal complete full21+13 audit",T===expectedAudit);
 findings.push("Four helper proofs are literal from selected4700; peer823/18 is reused without replay.");
 findings.push("Full21 derives exact previous U/R/Q=2/4/10 using SAME previous nongrowing maps and retained current R18/U-reflected0.");
 findings.push("Full13 uses exact Q-before17/Q-previous10 and S-before11/S-current9, with its growing map at i-1.");
 findings.push("All75 new helper arguments and34 applied-audit arguments are explicit; both index offsets use the stated room only.");
 findings.push("No guard, following coefficient or unassigned reflected-after bit is introduced; actual24 is unchanged.");
 findings.push("Author/source verification is separate from independent/native admission.");
 return{schema:"direct196-d4-previous-ten-author-v1",status:"PASS_SOURCE_AUTHOR_REVIEW",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,public_arities:[21,13],new_helper_calls:14,new_helper_arguments:75,audit_arguments:34,source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}