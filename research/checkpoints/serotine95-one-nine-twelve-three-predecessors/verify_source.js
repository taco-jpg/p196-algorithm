function verifyHistorySource(I,L) {
 const source=I.source,audit=I.audit,ns=I.namespace,name=I.endpoint,D=L.declarations(source),P=D.find(d=>!d.private),E=L.auditExamples(audit),params=P.raw_type.slice(0,P.raw_type.indexOf(" :\n")),checks=[];
 const add=(name,pass)=>checks.push({name,pass:!!pass});
 add("one public endpoint plus one private collision lemma",D.length===2&&D.filter(d=>!d.private).length===1);
 add("complete public and audit type equality",E.length===1&&E[0].raw_type===P.raw_type);
 add("seven explicit original inputs",L.explicitArguments(P.raw_type).length===7);
 add("no extra clock or width input",params.includes("(hcanon : Canonical")&&!/\(h(?:k|W)\s*:/.test(params));
 add("strong width and clock conclusion",P.raw_type.includes("11 ≤ k ∧ 9 ≤ W ∧"));
 add("original off-diagonal profile retained",P.raw_type.includes("u+v = 1")&&P.raw_type.includes("(L = 5 → v = 0 ∧ t = u)")&&P.raw_type.includes("(L = 6 → t = v)"));
 add("both unabridged predecessor branch results embedded",P.raw_type.includes(I.branch_A.replace(/\n/g,"\n  "))&&P.raw_type.includes(I.branch_B.replace(/\n/g,"\n  ")));
 add("same selected outer predecessor feeds both suppliers",source.includes("(k-1) L r hr hp0 hp18 hp213")&&source.includes("(k-1) L r hr hp0 hp117 hp24"));
 add("all three actual row times retained",P.raw_type.includes("(k-1)")&&P.raw_type.includes("(k-2)")&&P.raw_type.includes("(k-3)"));
 add("source exact endpoint axiom print",source.split("\n").filter(l=>l.startsWith("#print axioms ")).join("\n")==="#print axioms "+ns+"."+name);
 add("audit exact endpoint axiom print",audit.split("\n").filter(l=>l.startsWith("#print axioms ")).join("\n")==="#print axioms "+ns+"."+name);
 add("no unfinished proof token",!/\b(sorry|admit|axiom|native_decide)\b/.test(source.replace(/#print axioms[^\n]*/g,"")));
 add("only declared imports",JSON.stringify(source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)))===JSON.stringify(I.imports));
 add("fourth column computed through same q to p join",source.includes("(hcolsQ 3 (by decide)).symm.trans he")&&source.includes("rw [hpc4] at hph3"));
 add("width-five obstruction applies to same q",source.includes("((k-1)-2) q hqcanon5 hq05 hq15 hq25"));
 add("explicit time normalization only",source.split("simpa only [htime1,htime2] using hprofile").length===3);
 const B=L.declarations(I.type_revision.before_source);
 add("exact two source and two audit row corrections",I.type_revision.before_source.split("columnSum d L i").length===3&&I.type_revision.before_audit.split("columnSum d L i").length===3&&source===I.type_revision.before_source.split("columnSum d L i").join("columnSum r L i")&&audit===I.type_revision.before_audit.split("columnSum d L i").join("columnSum r L i"));
 add("both complete proof bodies unchanged",B.length===D.length&&B.every((d,i)=>d.body===D[i].body)&&B[0].whole===D[0].whole);
 add("both inherited joins target selected r",P.raw_type.split("columnSum r L i").length===3&&!P.raw_type.includes("columnSum d L i"));
 const WD=L.declarations(I.dependencies.width_five_obstruction.content),WE=L.auditExamples(I.dependencies.width_five_obstruction.audit),WP=WD.filter(d=>!d.private);
 add("complete width-five public and audit interface",WP.length===1&&WE.length===1&&WP[0].raw_type===I.dependencies.width_five_obstruction.raw_type&&WE[0].raw_type===WP[0].raw_type&&L.explicitArguments(WP[0].raw_type).length===6);
 add("width-five direct accepted public theorem reuse",I.dependencies.width_five_obstruction.content.includes("no_palindrome_through_100 k")&&I.dependencies.width_five_obstruction.content.includes("palindrome_value_iff d 5")&&WD.length===1);
 add("complete width-five source remains native pending",I.dependencies.width_five_obstruction.status==="SOURCE_COMPLETE_UNCOMPILED"&&I.dependencies.width_five_obstruction.native_status==="PENDING");
 return {status:"STRUCTURAL_ONLY_UNCOMPILED_DEPENDENCIES_SOURCE_COMPLETE",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}
