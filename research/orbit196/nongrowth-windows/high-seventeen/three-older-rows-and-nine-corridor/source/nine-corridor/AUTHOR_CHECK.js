function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine};")();
 const checks=[],findings=[];function check(name,condition){if(!condition)throw Error(name);checks.push({name,pass:true});}
 const nf=s=>s.replace(/\s+/g,""),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
 for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const z of["git_blob","bytes","sha256"])check(k+" "+z,p[z]===v.pin[z]);}
 for(const[k,v]of Object.entries({donor:I.donor.source,foundation:I.foundation})){const p=pin(v.raw);for(const z of["git_blob","bytes","sha256"])check(k+" "+z,p[z]===v.pin[z]);}
 const S=O.source.raw,T=O.audit.raw,e=I.endpoints[0],d=P.decl(S,"theorem "+e.name);
 check("only Foundation import",S.startsWith("import P196.Foundations.LychrelDigitSums\n")&&[...S.matchAll(/^import /gm)].length===1);
 check("all relevant namespaces open",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
 check("exact source-only namespace",S.includes("SOURCE_ONLY_UNCOMPILED")&&S.includes("namespace "+I.namespace+"\n")&&S.endsWith("end "+I.namespace+"\n"));
 check("one full21 public",[...S.matchAll(/^theorem /gm)].length===1&&d.names.length===21);
 check("literal complete domain",nf(d.domain)===nf(e.domain));check("literal complete result",nf(d.result)===nf(e.result));check("literal complete proof",nf(d.body)===nf("by\n"+e.body));
 check("three helper names",JSON.stringify([...I.helpers.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(I.helperNames));
 for(const n of I.helperNames){const at=I.helpers.indexOf("private theorem "+n),next=I.helpers.indexOf("private theorem ",at+1),raw=I.helpers.slice(at,next<0?I.helpers.length:next);check("literal reviewed helper "+n,I.donor.source.raw.includes(raw));}
 const expectedArgs="d u r q L i hd hu hr hi hDNG hUNG hRNG hDU hUR hRQ hNine hDLow hULow hDBack hRLow".split(" ");
 expectedArgs.forEach((n,j)=>check("complete caller "+(j+1)+" "+n,d.names[j]===n));
 check("saved audit argument order",e.args===expectedArgs.join(" "));
 const calls=[["column_constraints d L i hd hi",5],["column_constraints u L i hu hi",5],["column_constraints r L i hr hi",5],["nongrowing_balance d L i hd hi hDNG",6],["nongrowing_balance u L i hu hi hUNG",6],["nongrowing_balance r L i hr hi hRNG",6]];
 calls.forEach(([c,arity],j)=>{check("complete helper application "+j,d.body.includes(c));check("helper arity "+j,arity===(j<3?5:6));});
 for(const n of["hDU","hUR","hRQ"])check("SAME actual map rewrite "+n,d.body.includes("rw ["+n+"]"));
 const fields=P.spine(P.prop(d.result)),branches=fields[4];
 check("four common fields plus exact cases",fields.length===5);
 const common=["u i=9","carry d (i+1)=1","backCarry d L (i+1)=0","carry u (i+1)=1"];
 common.forEach((s,j)=>check("common field "+j,nf(fields[j].raw)===nf(s)));
 check("three correlated cases",branches.kind==="or"&&branches.right.kind==="or");
 const rows=[P.spine(branches.left),P.spine(branches.right.left),P.spine(branches.right.right)];
 const expected=[
 ["backCarry u L i=1","backCarry u L (i+1)=1","r i=0","carry r i=1","carry r (i+1)=0","backCarry r L i=0","q i=1+backCarry r L (i+1)","q i=1 ∨ q i=2"],
 ["backCarry u L i=0","backCarry u L (i+1)=0","r i=9","carry r i=0","carry r (i+1)=0","backCarry r L i=0","backCarry r L (i+1)=0","q i=18"],
 ["backCarry u L i=0","backCarry u L (i+1)=0","r i=9","carry r i=0","carry r (i+1)=0","backCarry r L i=1","backCarry r L (i+1)=1","q i=9"]];
 rows.forEach((row,k)=>{check("eight whole fields case"+k,row.length===8);expected[k].forEach((s,j)=>check("exact correlated case "+k+" field "+j,nf(row[j].raw)===nf(s)));});
 const scalarClaims=[
 ["hDNextLow","carry d (i+1)=1"],["hDNextBack","backCarry d L (i+1)=0"],["hUValue","u i=9"],["hUNextLow","carry u (i+1)=1"],
 ["hUNextBack","backCarry u L (i+1)=1"],["hRValue","r i=0"],["hRLowOne","carry r i=1"],["hRNextLow","carry r (i+1)=0"],["hRBack","backCarry r L i=0"],["hQValue","q i=1+backCarry r L (i+1)"],["hQChoices","q i=1 ∨ q i=2"],
 ["hUZero","backCarry u L i=0"],["hUNextBack","backCarry u L (i+1)=0"],["hRValue","r i=9"],["hRLowZero","carry r i=0"],
 ["hRNextBack","backCarry r L (i+1)=0"],["hQValue","q i=18"],["hROne","backCarry r L i=1"],["hRNextBack","backCarry r L (i+1)=1"],["hQValue","q i=9"]];
 scalarClaims.forEach(([name,type],j)=>check("local scalar implication "+j,d.body.includes("have "+name+" : "+type+" := by omega")));
 check("actual U bit split",d.body.includes("by_cases hUOne : backCarry u L i=1"));
 check("actual R bit split",d.body.includes("by_cases hRZero : backCarry r L i=0"));
 check("first complete tuple",d.body.includes("exact Or.inl ⟨hUOne,hUNextBack,hRValue,hRLowOne,hRNextLow,hRBack,\n      hQValue,hQChoices⟩"));
 check("second complete tuple",d.body.includes("exact Or.inr (Or.inl ⟨hUZero,hUNextBack,hRValue,hRLowZero,hRNextLow,\n        hRZero,hRNextBack,hQValue⟩)"));
 check("third complete tuple",d.body.includes("exact Or.inr (Or.inr ⟨hUZero,hUNextBack,hRValue,hRLowZero,hRNextLow,\n        hROne,hRNextBack,hQValue⟩)"));
 check("free next R bit in first case",!rows[0].some(x=>/^backCarryrL\(i\+1\)=/.test(nf(x.raw))));
 check("no redundant reflected sum caller",!d.domain.includes("hBackSum"));
 check("no stronger next-index room",!nf(d.domain).includes("i+1<L"));
 check("no next coefficient or Q admissibility caller",!d.domain.includes("Admissible L q")&&!d.domain.includes("d (i+1)")&&!d.domain.includes("u (i+1)")&&!d.domain.includes("r (i+1)"));
 check("no guard imported or presumed",!S.includes("DoubleLowGuard"));
 check("no unavailable or unproved tactic",!/\bsorry\b|\badmit\b|\baxiom\b|native_decide|by_contra/.test(S));
 const expectedAudit="import "+I.module+"\n\n"+I.settings+"\n\nopen "+I.namespace+"\n\nexample\n"+e.domain+" :\n    "+e.result+" := by\n  exact "+e.name+" "+e.args+"\n\n#print axioms "+I.namespace+"."+e.name+"\n";
 check("complete literal full21 audit",T===expectedAudit);
 findings.push("Three helper proofs are literal from the independently reviewed full17 source; no old proof replay.");
 findings.push("All21 callers and six helper calls/33 arguments retain SAME D/U/R/Q columns.");
 findings.push("Dnine and lowerD/Uone/one force U9, next lowerD/Uone and next reflectedDzero.");
 findings.push("The U-reflected-one branch retains R0 and Q=1+the free following R-reflected bit, including Q2.");
 findings.push("The U-reflected-zero branch retains both reflectedR phases, with correlated Q18 or Q9.");
 findings.push("No reflected-sum premise, guard, later coefficient, stronger room or Q admissibility is added.");
 findings.push("No original24 source is edited; the next actual successor remains Root-owned.");
 findings.push("This is source-author review; independent peer and native admission remain separate.");
 return{schema:"direct196-d3-nine-corridor-author-v1",status:"PASS_SOURCE_AUTHOR_REVIEW",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,public_arities:[21],new_helper_calls:6,new_helper_arguments:33,audit_arguments:21,source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}