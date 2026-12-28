function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,spine,afterArrows,compact,binders};")();
 const checks=[],findings=[];function check(n,b){if(!b)throw Error(n);checks.push({name:n,pass:true});}
 const nf=P.compact,wn=s=>nf(s).replaceAll("U+3+1","U+4"),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
 for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const x of["git_blob","bytes","sha256"])check(k+" "+x,p[x]===v.pin[x]);}
 for(const[k,v]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,genericSource:I.generic.source,genericAudit:I.generic.audit,foundation:I.foundation})){const p=pin(v.raw);for(const x of["git_blob","bytes","sha256"])check(k+" "+x,p[x]===v.pin[x]);}
 const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),d=P.decl(O.source.raw,"theorem "+I.endpoint),ad=P.decl(O.audit.raw,"example");
 check("full24 arity",d.names.length===24);check("literal original24 domain",d.domain===old.domain);check("same24 order",JSON.stringify(d.names)===JSON.stringify(old.names));
 d.groups.forEach((g,j)=>check("unchanged binder group "+j,g.raw===old.groups[j].raw));
 check("source-only namespace",O.source.raw.includes("namespace "+I.module+"\n")&&O.source.raw.includes("SOURCE_ONLY_UNCOMPILED"));
 check("two exact imports",O.source.raw.startsWith(I.imports.map(x=>"import "+x).join("\n")+"\n"));
 check("no private copies",!O.source.raw.includes("private theorem "));
 check("literal source header inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===old.header);
 const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
 const auditInverse=O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal);
 check("whole literal audit inverse",auditInverse===I.parent.audit.raw);
 const sp=P.prop(I.sourceOldPal),sn=P.prop(I.sourceNewPal),ap=P.prop(I.auditOldPal),an=P.prop(I.auditNewPal);
 check("source oldPal whole result retained",nf(sp.right.raw)===nf(sn.right.left.raw));check("audit oldPal whole result retained",nf(ap.right.raw)===nf(an.right.left.raw));
 check("source exact added consequent",nf(sn.right.right.raw)===nf(P.prop(I.extra).raw));check("audit exact added consequent",nf(an.right.right.raw)===nf(P.prop(I.extra).raw));
 check("complete proof body",nf(d.body)===nf(I.proof));
 const sameNames=["j,k,m,w,J,K,N,Q,hj,hk,hm,hw","hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix","matchedStop,hRich,hMid,hAdmF,hPrefixSix","hNine,hRoomF,hSelected"];
 for(const s of sameNames)check("SAME retained tuple "+s,d.body.includes(s));
 check("whole parent conjunction",d.body.includes("refine ⟨hExisting,?_⟩"));check("only original branch introductions",d.body.includes("intro hM11 hGroup hF6")&&d.body.includes("intro hPal"));
 check("no selected-frame or late caller added",!I.extra.includes("FullProfiledRun")&&!I.extra.includes("hLate"));
 const strip=s=>s.replace(/^\s*let [^\n]*\n/gm,"");
 const base=sp.right,proj={};for(const[k,path]of Object.entries(I.paths)){proj[k]=P.project(base,path);check("typed parent projection "+k,proj[k].raw.length>0);}
 check("accepted width27",nf(proj.width27.raw)==="27≤N");
 const branch=[...I.guards,"ss 16=4","ff 18=4"];
 const bound=P.afterArrows(P.prop(strip(proj.nextBound.raw)),[...branch,"dd 19=3"]),bs=P.spine(bound);
 check("D20 lower bound retained",nf(bs[0].raw)==="9≤dd20");check("D20 upper bound retained",nf(bs[1].raw)==="dd20≤17");
 const next=P.afterArrows(bs[2],["dd 20=17"]),nextFields=P.spine(next),expectedNext=[
 "backCarry dd (U+3) 21=0","uu 20=14","carry dd 21=1","carry uu 21=1",
 "backCarry uu (U+3) 20=1","backCarry rr (U+3) 20=0",
 "rr 20=8+backCarry uu (U+3) 21","carry rr 21=backCarry uu (U+3) 21",
 "backCarry uu (U+3) 21+backCarry rr (U+3) 21≤1","8≤rr 20","rr 20≤9"];
 check("all eleven next fields",nextFields.length===11);expectedNext.forEach((s,j)=>check("exact next field "+j,wn(nextFields[j].raw)===wn(s)));
 const inlet=P.afterArrows(P.prop(strip(proj.inlet.raw)),branch),frame=P.spine(inlet.left);
 check("full19 frame retained",frame.length===19);
 for(const[j,s]of[[4,"carry dd (U+3)=0"],[5,"carry uu (U+3)=0"],[10,"Admissible (U+3) dd"],[11,"Admissible (U+3) uu"],[12,"Admissible (U+3) rr"]])check("SAME frame field "+j,wn(frame[j].raw)===wn(s));
 const g=P.decl(I.generic.source.raw,"one_one_zero_back_ne_eight");
 check("generic full17 signature",g.names.length===17);check("generic exact namespace",I.generic.source.raw.includes("namespace Direct196Nongrowth.NongrowingOneOneSmallBackObstruction\n"));
 check("fully qualified actual generic call",d.body.includes("_root_.Direct196Nongrowth.NongrowingOneOneSmallBackObstruction.one_one_zero_back_ne_eight"));
 check("no R-lower caller on generic",!g.domain.includes("carry r i"));
 I.calls[0].actualArguments.forEach((arg,j)=>check("ordered full17 operand "+(j+1),I.calls[0].actualArguments[j]===["dd","uu","rr","(U+3)","21","hDA","hUA","hRA","(by omega)","hDNG","hUNG","rfl","rfl","hDL21","hUL21","hDB21","hBackSum"][j]));
 check("literal full17 application",nf(d.body).includes(nf("one_one_zero_back_ne_eight "+I.calls[0].actualArguments.join(" "))));
 const current=P.afterArrows(P.prop(strip(proj.current.raw)),[...branch,"dd 19=3","dd 20=17"]),cs=P.spine(current),rows=cs.at(-1);
 check("retained current/profile common fields",cs.length===11);
 check("whole three-way parent rows",rows.kind==="or"&&rows.right.kind==="or");
 check("exact eliminated-row D21eight",nf(P.project(rows.left,[2,2,1]).raw)==="dd21=8");
 check("exact surviving two rows",nf(rows.right.raw)===nf(I.parentSurvivingRows));
 const eight=rows.right.left,nine=rows.right.right,ec=P.project(eight,Array(7).fill(2)),nc=P.project(nine,Array(8).fill(2));
 check("A21eight branch choice shape",ec.kind==="or");check("A21nine branch choice shape",nc.kind==="or");
 for(const[n,caseNode,expected]of[["five",ec.left,"ff21=5"],["fourteen",ec.right,"ff21=14"],["six",nc.left,"ff21=6"],["fifteen",nc.right,"ff21=15"]])check("exact F21 "+n+" projection",nf(caseNode.left.raw)===expected);
 const result=P.prop(I.result),rf=P.spine(result);
 check("new D21nine result",nf(rf[0].raw)==="dd21=9");check("new four F21 alternatives",nf(rf[1].raw)==="ff21=5∨ff21=6∨ff21=14∨ff21=15");check("new exact correlated surviving rows",nf(rf[2].raw)===nf(rows.right.raw));
 for(const s of["exact False.elim (hNoEight hSeven.2.2.1)","exact Or.inl hEight","exact Or.inr hNine","exact ⟨hD21Nine,hFChoices,hSurviving⟩"])check("exact row proof "+s,d.body.includes(s));
 check("no guard consumed",!d.body.includes("hAllGuards")&&!d.body.includes("DoubleLowGuard")&&!d.body.includes("hGuard"));
 check("no following reflected assignment",!I.result.includes("backCarry rr")&&!I.result.includes("backCarry uu"));
 check("native or unproved tactics absent",!(/\bsorry\b|\badmit\b|native_decide|by_contra/.test(d.body)));
 check("full24 applied audit",O.audit.raw.includes(newfq+"\n")||O.audit.raw.includes(newfq+" "));
 const auditForall=P.prop(ad.result); check("expanded audit is forall",auditForall.kind==="forall"); const auditBinders=P.binders(auditForall.binders); check("expanded audit24 domain",auditBinders.names.length===24); check("expanded audit same24 order",JSON.stringify(auditBinders.names)===JSON.stringify(d.names));
 findings.push("Full original24 domain, SAME8 canonical witnesses and matched stop remain literal.");
 findings.push("Whole312f source/audit conclusion is retained as the left conjunct; six-row parent proof is not replayed.");
 findings.push("All17 new supplier operands bind exact retained D/U/R rows and lower/reflected fields.");
 findings.push("Only current21 room is needed, internally from admitted width27 and U=N+1.");
 findings.push("No S guard, new caller, selected frame or free reflected bit is added.");
 findings.push("The D21eight branch is contradicted and the exact four correlated D21nine rows are retained.");
 findings.push("Parent348 and supplier76/224 are separate historical author/peer scopes; no transitive native promotion.");
 return{schema:"direct196-d3-not-eight-actual24-author-v1",status:"PASS_SOURCE_AUTHOR_COMPOSITION",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:d.names,new_supplier_arguments:17,new_foundation_arguments:0,new_guard_arguments:0,new_guard_indices:[],source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}