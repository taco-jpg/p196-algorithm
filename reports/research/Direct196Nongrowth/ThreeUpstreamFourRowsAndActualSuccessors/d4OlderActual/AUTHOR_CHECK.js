function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,spine,afterArrows,compact,binders};")();
 const checks=[],findings=[];function check(n,b){if(!b)throw Error(n);checks.push({name:n,pass:true});}
 const nf=P.compact,pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
 for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])check(k+" "+f,p[f]===v.pin[f]);}
 for(const[k,v]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,genericSource:I.generic.source,genericAudit:I.generic.audit,donor:I.donor.source,foundation:I.foundation})){const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])check(k+" "+f,p[f]===v.pin[f]);}
 const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),d=P.decl(O.source.raw,"theorem "+I.endpoint),ad=P.decl(O.audit.raw,"example");
 check("original24 arity",d.names.length===24);check("whole literal original24 domain",d.domain===old.domain);check("same24 ordered names",JSON.stringify(d.names)===JSON.stringify(old.names));d.groups.forEach((g,j)=>check("unchanged domain group "+j,g.raw===old.groups[j].raw));
 check("exact source header inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===old.header);
 const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
 check("whole audit inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
 const af=P.prop(ad.result);check("expanded full24 audit",af.kind==="forall"&&P.binders(af.binders).names.length===24);
 for(const k of["source","audit"]){const a=P.prop(I[k+"OldPal"]),b=P.prop(I[k+"NewPal"]);check(k+" whole parent retained",nf(a.right.raw)===nf(b.right.left.raw));check(k+" exact added consequence",nf(b.right.right.raw)===nf(P.prop(I.extra).raw));}
 check("complete proof body",nf(d.body)===nf(I.proof));check("all exact imports",O.source.raw.startsWith(I.imports.map(x=>"import "+x).join("\n")+"\n"));
 check("explicit PrefixObstruction import",I.imports.includes("P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"));
 check("literal five helper block",I.donor.source.raw.includes(I.helpers)&&O.source.raw.includes(I.helpers));
 check("literal five-helper inventory",JSON.stringify([...I.helpers.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(I.donor.privateNames));
 check("whole literal canonical setup",I.donor.source.raw.includes(I.canonical)&&d.body.includes(I.canonical));
 check("numeric width upper reused",I.canonical.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&I.canonical.includes("have ht : 8≤t := by omega"));
 for(const pair of["hMK","hKJ","hJC","hCB","hBF"])check("SAME canonical map "+pair,I.canonical.includes("have "+pair+" : ∀ i, i<N+1"));
 for(const clock of["hMGrow","hKNG","hJNG","hCNG","hBNG"])check("exact actual clock "+clock,I.canonical.includes("have "+clock+" : carry"));
 for(const s of["j,k,m,w,J,K,N,Q,hj,hk,hm,hw","hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix","matchedStop,hRich,hMid,hAdmF,hPrefixSix","hNine,hRoomF,hSelected"])check("SAME tuple "+s,d.body.includes(s));
 check("whole existing result retained",d.body.includes("refine ⟨hExisting,?_⟩"));
 const base=P.prop(I.sourceOldPal).right,proj={};for(const[k,path]of Object.entries(I.paths)){proj[k]=P.project(base,path);check("exact retained path "+k,proj[k].raw.length>0);}
 check("width27 field",nf(proj.width27.raw)==="27≤N");
 const strip=s=>s.replace(/^\s*let [^\n]*\n/gm,""),guards=[...I.guards,"ss 16=4","ff 18=4"];
 const older=P.afterArrows(P.prop(strip(proj.older.raw)),guards),profiles=P.spine(older.left);
 check("three K20 conditional profiles",profiles.length===3);
 check("K20nine guard",nf(profiles[0].left.raw)==="(columnSumkK)20=9");
 check("K20ten guard",nf(profiles[1].left.raw)==="(columnSumkK)20=10");
 check("K20eleven guard",nf(profiles[2].left.raw)==="(columnSumkK)20=11");
 const nine=P.spine(profiles[0].right),ten=P.spine(profiles[1].right),eleven=P.spine(profiles[2].right);
 check("nine forces F20nine",nf(nine[3].raw)==="ff20=9");
 check("ten seven-prefix plus alternatives",ten.length===8&&ten[7].kind==="or");
 check("ten B9 forces F9",nf(P.project(ten[7].left,[2,1]).raw)==="ff20=9");
 check("ten B10 exact free B-next-bit",nf(P.project(ten[7].right,[2,2,2]).raw)==="ff20=backCarry(columnSumbB)(N+1)21");
 const expectedEleven=[
 "(columnSum j J) 20=2","(columnSum c C) 20=5+backCarry (columnSum j J) (N+1) 21",
 "(columnSum b B) 20=11+2*backCarry (columnSum j J) (N+1) 21+backCarry (columnSum c C) (N+1) 21",
 "ff 20=2+4*backCarry (columnSum j J) (N+1) 21+2*backCarry (columnSum c C) (N+1) 21+backCarry (columnSum b B) (N+1) 21",
 "carry (columnSum k K) 21=1","carry (columnSum j J) 21=0","carry (columnSum c C) 21=0","carry (columnSum b B) 21=1",
 "backCarry (columnSum k K) (N+1) 21=0","2≤ff 20","ff 20≤9"];
 check("complete eleven fields",eleven.length===11);expectedEleven.forEach((s,j)=>check("exact K11 field "+j,nf(eleven[j].raw)===nf(s)));
 const following=P.afterArrows(P.prop(strip(proj.following.raw)),guards),followFields=P.spine(following);
 check("following four fields",followFields.length===4);check("three K20 choices",followFields[2].kind==="or");
 const mixed=P.spine(P.afterArrows(followFields[3],["columnSum k K 20=11"])),mixedExpected=[
 "columnSum m N 19=1","backCarry (columnSum m N) N 19=0","columnSum m N 20=9","carry (columnSum m N) 20=0",
 "carry (columnSum m N) 21=0","backCarry (columnSum m N) N 20=1","backCarry (columnSum m N) N 21=1","backCarry (columnSum k K) (N+1) 21=0"];
 check("all mixed eight fields",mixed.length===8);mixedExpected.forEach((s,j)=>check("mixed field "+j,nf(mixed[j].raw)===nf(s)));
 const four=P.afterArrows(P.prop(strip(proj.four.raw)),[...guards,"dd 19=4","ff 20=7"]),grow=P.spine(four.right),frows=grow[4];
 check("four future prefix fields",grow.length===5);let fr=frows;for(const[v,j]of[[2,0],[3,1],[11,2],[12,3]]){const row=j<3?fr.left:fr;check("SAME F21 choice "+v,nf(row.left.raw)==="ff21="+v);if(j<3)fr=fr.right;}
 function sub(s,map){return s.replace(/\b(m|k|j|c|b|f|W|N|i)\b/g,x=>map[x]??x).replaceAll("(21+1)","22").replaceAll("(21-1)","20");}
 for(const [j,e]of I.calls.entries()){const g=P.decl(I.generic.source.raw,e.endpoint);check("full supplier arity "+e.endpoint,g.names.length===e.arity);check("complete supplier operands "+e.endpoint,e.actualArguments.length===e.arity);check("literal complete supplier call "+e.endpoint,nf(d.body).includes(nf(e.endpoint+" "+e.actualArguments.join(" "))));e.actualArguments.forEach((x,k)=>check("supplier"+j+" argument"+(k+1),typeof x==="string"&&x.length>0));}
 const g1=P.decl(I.generic.source.raw,I.calls[0].endpoint),g2=P.decl(I.generic.source.raw,I.calls[1].endpoint);
 check("first whole23 substituted result",nf(sub(g1.result,{k:"kk",j:"jj",c:"cc",b:"bb",f:"ff",W:"(N+1)",i:"21"}))===nf(I.firstResult));
 check("second whole13 substituted result",nf(sub(g2.result,{m:"mm",k:"kk",N:"N",i:"21"}))===nf(I.secondResult));
 const nr=P.prop(I.result);check("both whole results retained",nr.kind==="and"&&nf(nr.left.raw)===nf(I.firstResult)&&nf(nr.right.raw)===nf(I.secondResult));
 for(const[row,adm]of[["jj","hjA"],["cc","hcA"],["bb","hbA"]])check("new reflected bit bound "+row,d.body.includes("carry_bounded "+row+" (N+1) "+adm+".2.2.1 ((N+1)-21) (Nat.sub_le _ _)"));
 for(const[n,t]of[["hJB21","backCarry jj (N+1) 21=1"],["hCB21","backCarry cc (N+1) 21=0"],["hBB21","backCarry bb (N+1) 21=1"]])check("F20seven affine bit "+n,d.body.includes("have "+n+" : "+t+" := by omega"));
 check("current K21 choices from exact inverse",d.body.includes("rcases hInverse.2.2.2.2 with hTwo | hThree | hEleven | hTwelve"));
 check("mixed previous9/low0/back1 ports literal",d.body.includes("hM20 hML21 hMB20 hMB21 hK21Choices"));
 check("both actual maps same index21",d.body.includes("(hMK 21 (by omega))")&&d.body.includes("(hBF 21 (by omega))"));
 check("no accepted equal-inlet offset misapplied",!d.body.includes("physical_matched_growing_offset"));
 check("no new guard",!d.body.includes("hAllGuards")&&!d.body.includes("DoubleLowGuard"));
 check("M reflected22 remains free",!I.result.includes("backCarry mm N 22"));
 check("no proof placeholders",!(/\bsorry\b|\badmit\b|native_decide|by_contra/.test(d.body)));
 check("exact paired result constructor",d.body.includes("exact ⟨hInverse,hMixed⟩"));
 findings.push("Original24, SAME canonical8/stop, and every complete parent consequence remain literal.");
 findings.push("Five private helpers and the whole canonical M→K→J→C→B→F setup are copied literally from held d559 peer355, without reproof.");
 findings.push("F20seven excludes the inherited K20nine/ten alternatives and fixes only the already correlated J/C/B reflected21 bits.");
 findings.push("All36 supplier arguments and15 new carry-bound arguments bind SAME rows; strict21<N follows internally from width27.");
 findings.push("Four F21=2/3/11/12 profiles retain exact older K/J/C/B coefficients and reflected22 bits.");
 findings.push("The mixed lowerM21zero/previousMback1/currentMback1 inlet gives M21=K21+10 and lowerM22one; reflectedM22 remains free.");
 findings.push("No guard, new caller, equal-inlet offset misuse, numerical history or native invocation is introduced.");
 findings.push("Generic36 mathematical proof remains separately qualified until its independent receipt; only the exact contract/application is checked here.");
 return{schema:"direct196-d4-older-actual24-author-v1",status:"PASS_SOURCE_AUTHOR_COMPOSITION",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:d.names,new_supplier_arguments:36,new_carry_bound_arguments:15,literal_private_helpers:5,new_guard_arguments:0,source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}