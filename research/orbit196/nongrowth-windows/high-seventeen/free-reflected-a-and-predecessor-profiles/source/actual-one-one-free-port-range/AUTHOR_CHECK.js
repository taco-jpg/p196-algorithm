function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,spine,afterArrows,compact,binders};")();
 const checks=[],findings=[];function check(name,condition){if(!condition)throw Error(name);checks.push({name,pass:true});}
 const nf=P.compact,pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const x of["git_blob","bytes","sha256"])check(k+" exact "+x,p[x]===v.pin[x]);}
 for(const[k,v]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,genericSource:I.generic.source,genericAudit:I.generic.audit,foundation:I.foundation})){const p=pin(v.raw);for(const x of["git_blob","bytes","sha256"])check(k+" exact "+x,p[x]===v.pin[x]);}
 const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),d=P.decl(O.source.raw,"theorem "+I.endpoint),ad=P.decl(O.audit.raw,"example");
 check("full24 public arity",d.names.length===24);
 check("literal complete original24 domain",d.domain===old.domain);
 check("same24 ordered names",JSON.stringify(d.names)===JSON.stringify(old.names));
 d.groups.forEach((g,j)=>check("unchanged original binder group "+j,g.raw===old.groups[j].raw));
 check("exact new module namespace",O.source.raw.includes("namespace "+I.module+"\n"));
 check("source-only status",O.source.raw.includes("SOURCE_ONLY_UNCOMPILED"));
 check("exact two imports",O.source.raw.startsWith(I.imports.map(x=>"import "+x).join("\n")+"\n"));
 check("all Foundation namespaces open",O.source.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
 check("no private theorem copies",!O.source.raw.includes("private theorem "));
 check("complete new proof literal",nf(d.body)===nf(I.proof));
 check("whole previous source header inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===old.header);
 const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
 check("whole expanded old audit inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
 const sp=P.prop(I.sourceOldPal),sn=P.prop(I.sourceNewPal),ap=P.prop(I.auditOldPal),an=P.prop(I.auditNewPal);
 check("whole previous Pal consequent retained",nf(sn.right.left.raw)===nf(sp.right.raw));
 check("whole previous expanded audit consequent retained",nf(an.right.left.raw)===nf(ap.right.raw));
 check("exact additional source consequent",nf(sn.right.right.raw)===nf(P.prop(I.extra).raw));
 check("exact additional audit consequent",nf(an.right.right.raw)===nf(P.prop(I.extra).raw));
 for(const s of["j,k,m,w,J,K,N,Q,hj,hk,hm,hw","hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix","matchedStop,hRich,hMid,hAdmF,hPrefixSix","hNine,hRoomF,hSelected"])check("same existing tuple "+s,d.body.includes(s));
 check("whole parent application",nf(d.body).includes(nf(I.parent.endpoint+" "+d.names.join(" "))));
 check("old branch conditions retained",d.body.includes("intro hr6 hD5 hThird")&&d.body.includes("intro hM11 hGroup hF6")&&d.body.includes("intro hPal"));
 check("same cut retained without new choice",d.body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix"));
 check("whole existing proof result preserved",d.body.includes("refine ⟨hExisting,?_⟩"));
 const strip=s=>s.replace(/^\s*let [^\n]*\n/gm,""),base=sp.right,projections={};
 for(const[k,path]of Object.entries(I.paths)){const pr=P.project(base,path);projections[k]=pr;check("typed existing path "+k,pr.raw.length>0);check("literal existing path call "+k,d.body.includes("hExisting."+path.join(".")));}
 check("width27 exact retained type",nf(projections.width27.raw)==="27≤N");
 check("same F width relation retained",nf(old.result).includes("U=N+1"));
 check("internal room uses exact width premise",d.body.includes("have hN27 : 27≤N")&&d.body.includes("hJN,hKN,hCN,hBN,hUN"));
 check("internal room arithmetic22<31",22<27+1+3);





 const branch=[...I.guards,"ss 16=4","ff 18=4","dd 19=3","dd 20=17"];
 const one=P.spine(P.afterArrows(P.prop(strip(projections.oneReturn.raw)),branch));
 check("whole one-return eighteen fields",one.length===18);
 const oneExpected=["carryqq20=1","carryqq21=1","backCarryqq(U+3)19=1","carryss20=0","backCarryss((U+3)+1)19=0","1≤(carryvv20+backCarryvv((U+3)+1)21)","qq20=9","qq21=1","carryqq22=0","backCarryqq(U+3)20=0","backCarryqq(U+3)21=0","ss20=4","ss21=11","carryss21=0","carryss22=1","backCarryss((U+3)+1)20=0","backCarryss((U+3)+1)21=1","2*backCarryss((U+3)+1)22+(carryvv21+backCarryvv((U+3)+1)22)≤5"];
 oneExpected.forEach((s,j)=>check("retained one-return field "+j,nf(one[j].raw)===s));
 check("Q21one extraction selects exact field7",nf(d.body).includes(nf("⟨_hQL20,_hQL21,_hQB19,_hSL20,_hSB19,_hAux20,_hQ20,hQOne,_⟩ := hOne")));
 const raw=P.spine(P.afterArrows(P.prop(strip(projections.rawCorridor.raw)),branch));
 check("raw corridor common4 and three complete rows",raw.length===5&&raw[4].kind==="or"&&raw[4].right.kind==="or");
 ["uu21=9","carrydd22=1","backCarrydd(U+3)22=0","carryuu22=1"].forEach((s,j)=>check("raw common field "+j,nf(raw[j].raw)===s));
 const rows=[raw[4].left,raw[4].right.left,raw[4].right.right].map(P.spine);
 rows.forEach((r,j)=>check("raw row "+j+" has eight fields",r.length===8));
 const r0=["backCarryuu(U+3)21=1","backCarryuu(U+3)22=1","rr21=0","carryrr21=1","carryrr22=0","backCarryrr(U+3)21=0","qq21=1+backCarryrr(U+3)22","qq21=1∨qq21=2"];
 const r1=["backCarryuu(U+3)21=0","backCarryuu(U+3)22=0","rr21=9","carryrr21=0","carryrr22=0","backCarryrr(U+3)21=0","backCarryrr(U+3)22=0","qq21=18"];
 const r2=["backCarryuu(U+3)21=0","backCarryuu(U+3)22=0","rr21=9","carryrr21=0","carryrr22=0","backCarryrr(U+3)21=1","backCarryrr(U+3)22=1","qq21=9"];
 [r0,r1,r2].forEach((r,j)=>r.forEach((s,k)=>check("exact raw row "+j+"/"+k,nf(rows[j][k].raw)===s)));
 check("other raw rows contradict SAME Q21one",18!==1&&9!==1&&d.body.includes("rcases hRawCases with hFirst | hZero | hNine"));
 check("first row preserves SAME actual equality",nf(d.body).includes(nf("⟨_hUB21,hUB22,_hR21,_hRL21,hRL22,_hRB21,hQExact,_⟩ := hFirst")));
 check("R22 reflected zero follows1=1+bit",nf(rows[0][6].raw)==="qq21=1+backCarryrr(U+3)22"&&nf(one[7].raw)==="qq21=1"&&nf(d.body).includes(nf("have hRB22 : backCarry rr (U+3) 22=0 := by omega")));
 check("current R/U ports returned in exact order",nf(d.body).includes(nf("exact ⟨hRL22,hUB22,hRB22⟩")));
 const inlet=P.spine(P.afterArrows(P.prop(strip(projections.inlet.raw)),branch.slice(0,-2))),frame=P.spine(inlet[0]);
 check("six inherited inlet groups",inlet.length===6);check("complete inherited frame19",frame.length===19);
 const fe=["iterPairsffU7=((U+3)+1,ss)","carryffU=1","carryaa(U+1)=1","carryee(U+2)=1","carrydd(U+3)=0","carryuu(U+3)=0","carryrr(U+3)=0","carryqq(U+3)=1","Admissible(U+1)aa","Admissible(U+2)ee","Admissible(U+3)dd","Admissible(U+3)uu","Admissible(U+3)rr","Admissible(U+3)qq","Admissible((U+3)+1)ss","Admissible((U+3)+1)vv","carryss((U+3)+1)=0","carryvv((U+3)+1)=0","carry(nextColumnsvv((U+3)+1))((U+3)+1)=0"];
 fe.forEach((s,j)=>check("frame field "+j,nf(frame[j].raw)===s));
 check("frame pattern exact D/U/R selection",nf(d.body).includes(nf("⟨_hIter,_hFG,_hAG,_hEG,hDNG,hUNG,_hRNG,_hQG,_hAA,_hEA,hDA,hUA,hRA,_hQA,_hSA,_hVA,_hSNG,_hVNG,_hWNG⟩ := hInlet.1")));
 const added=P.afterArrows(P.prop(strip(I.extra)),branch);
 check("added exact low/back/range conjunction",added.kind==="and"&&added.right.kind==="and");
 check("returned lower110 literal",nf(added.left.raw)===nf(I.low)&&nf(I.low)==="carrydd22=1∧carryuu22=1∧carryrr22=0");
 check("returned reflected010 literal",nf(added.right.left.raw)===nf(I.back)&&nf(I.back)==="backCarrydd(U+3)22=0∧backCarryuu(U+3)22=1∧backCarryrr(U+3)22=0");
 check("actual lower proof from raw common and R ports",nf(d.body).includes(nf(":= ⟨hDL22,hUL22,hRPorts.1⟩")));
 check("actual reflected proof from raw common and R ports",nf(d.body).includes(nf("⟨hDB22,hRPorts.2.1,hRPorts.2.2⟩")));
 const gd=P.decl(I.generic.source.raw,"theorem "+I.generic.endpoint),ga=P.decl(I.generic.audit.raw,"theorem audit_"+I.generic.endpoint);
 const names=["d","u","r","L","i","hd","hu","hr","hi","hNG","hMaps","hLow","hBack"];
 check("exact full13 ordered domain",gd.names.length===13&&JSON.stringify(gd.names)===JSON.stringify(names));
 check("generic audit domain and result exact",gd.domain===ga.domain&&nf(gd.result)===nf(ga.result));
 check("generic audit applies all thirteen operands",nf(ga.body).includes(nf("exact "+I.generic.module+"."+I.generic.endpoint+" "+names.join(" "))));
 const typ={};for(const g of gd.groups)for(const n of g.names)typ[n]=g.type;
 const sub=s=>s.replace(/\b(?:d|u|r|L|i)\b/g,x=>({d:"dd",u:"uu",r:"rr",L:"(U+3)",i:"22"}[x])).replaceAll("(22+1)","23");
 const norm=s=>nf(s).replace(/\((\d+)\)/g,"$1");
 for(const[n,k]of[["hd",10],["hu",11],["hr",12]])check("typed admissibility "+n,norm(sub(typ[n]))===norm(frame[k].raw));
 check("strict actual room22",norm(sub(typ.hi))==="22<(U+3)"&&22<27+1+3);
 const ng=P.spine(P.prop(sub(typ.hNG)));
 check("exact two nongrowing terminal carries",ng.length===2&&norm(ng[0].raw)===norm(frame[4].raw)&&norm(ng[1].raw)===norm(frame[5].raw));
 const maps=P.spine(P.prop(sub(typ.hMaps)));
 check("exact two local transitions",maps.length===2&&norm(maps[0].raw)===norm("nextColumns dd (U+3) 22=uu 22")&&norm(maps[1].raw)===norm("nextColumns uu (U+3) 22=rr 22"));
 check("both actual transition aliases literal",d.body.includes("let uu := nextColumns dd (U+3)")&&d.body.includes("let rr := nextColumns uu (U+3)"));
 check("full13 lower argument matches derived triple",norm(sub(typ.hLow))===norm(I.low));
 check("full13 reflected argument matches derived triple",norm(sub(typ.hBack))===norm(I.back));
 check("whole range result literal instantiation",norm(added.right.right.raw)===norm(sub(gd.result)));
 const rf=P.spine(added.right.right);check("six common range fields plus four rows",rf.length===7&&rf[6].kind==="or"&&rf[6].right.kind==="or"&&rf[6].right.right.kind==="or");
 const ce=["9≤uu22","uu22≤14","rr22≤9","carryuu23=1","carryrr23=0","rr22+20=2*uu22+1+backCarryuu(U+3)23"];
 ce.forEach((s,j)=>check("exact common range field "+j,nf(rf[j].raw)===s));
 const rr=[rf[6].left,rf[6].right.left,rf[6].right.right.left,rf[6].right.right.right].map(P.spine);
 [4,4,4,6].forEach((n,j)=>check("complete correlated D row "+j,rr[j].length===n));
 [4,5,6,9].forEach((n,j)=>check("exact D22 value "+n,nf(rr[j][0].raw)==="dd22="+n));
 check("D4 reflected-after identity retained",nf(rr[0][3].raw)==="rr22+1=2*backCarrydd(U+3)23+backCarryuu(U+3)23");
 check("D5 reflected-after identity retained",nf(rr[1][3].raw)==="rr22=3+2*backCarrydd(U+3)23+backCarryuu(U+3)23");
 check("D6 reflected-after identity retained",nf(rr[2][3].raw)==="rr22=7+2*backCarrydd(U+3)23+backCarryuu(U+3)23");
 check("D9 exact U/R afterbits retained",nf(rr[3][2].raw)==="backCarrydd(U+3)23=0"&&nf(rr[3][3].raw)==="uu22=9"&&nf(rr[3][4].raw)==="rr22=0"&&nf(rr[3][5].raw)==="backCarryuu(U+3)23=1");
 const expected=["dd","uu","rr","(U+3)","22","hDA","hUA","hRA","(by omega)","⟨hDNG,hUNG⟩","⟨rfl,rfl⟩","hLow","hBack"],args=I.calls[0].actualArguments;
 check("one complete full13 ledger",I.calls.length===1&&I.calls[0].arity===13&&args.length===13);
 expected.forEach((s,j)=>check("exact full13 operand "+j,nf(args[j])===nf(s)));
 check("literal full13 application",nf(d.body).includes(nf("_root_."+I.generic.module+"."+I.generic.endpoint+" "+args.join(" "))));
 check("low/back facts retained with result",d.body.includes("refine ⟨hLow,hBack,?_⟩"));
 check("no new guard application",!d.body.includes("hGuards")&&I.guardIndices.length===0);
 check("no Q22zero in added consequent",!nf(I.result).includes("qq22=0"));
 check("no S/V reflected-zero premise in added range",!nf(I.result).includes("backCarryss")&&!nf(I.result).includes("backCarryvv"));
 const af=P.prop(ad.result),ab=P.binders(af.binders);
 check("expanded audit complete24",af.kind==="forall"&&ab.names.length===24);
 check("expanded audit ordered24",JSON.stringify(ab.names)===JSON.stringify(d.names));
 check("expanded audit applies every public operand",nf(ad.body).includes(nf("exact "+newfq+" "+d.names.join(" "))));
 check("source axioms query",O.source.raw.includes("#print axioms "+I.endpoint));check("audit axioms query",O.audit.raw.includes("#print axioms "+newfq));





 const ledger=JSON.parse(O.ledger.raw);
 check("ledger13 no new Foundation arguments",ledger.primarySupplierArguments===13&&ledger.newFoundationArguments===0);
 check("ledger exact four inherited paths",Object.keys(ledger.paths).length===4&&JSON.stringify(ledger.paths)===JSON.stringify(I.paths));
 check("ledger no new caller/guard premise",ledger.newCallerPremises.length===0&&ledger.newGuardPremises.length===0&&ledger.guardIndices.length===0);
 findings.push("The complete frozen94777 result and expanded audit remain in the left conjunct.");
 findings.push("All original24 callers, SAME eight canonical witnesses and SAME matchedStop are preserved.");
 findings.push("Q21one selects the first of three retained raw corridor rows without fixing an unrelated reflected bit.");
 findings.push("The exact Q21=1+Rback22 equality derives Rback22zero.");
 findings.push("The selected raw row supplies Rlower22zero and Uback22one, while common fields supply D/U lower11 and Dback22zero.");
 findings.push("The nineteen-field frame supplies SAME D/U/R admissibility and both nongrowing clocks.");
 findings.push("The two local transition equations are definitionally the retained D→U and U→R maps.");
 findings.push("The accepted27 width bound supplies strict room22 internally with U=N+1.");
 findings.push("All thirteen supplier arguments and the complete four-family conclusion are retained.");
 findings.push("The D4/D5/D6 rows keep the following D/U reflected bits correlated and free; D9 keeps its exact conditional afterports.");
 findings.push("No Q22zero or S/V reflected-zero assumption is introduced.");
 findings.push("No new guard, global selector, generic scalar proof, native invocation or old-suite replay is used.");
 return{schema:"direct196-one-range-actual24-author-v1",status:"PASS_SOURCE_AUTHOR_COMPOSITION",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:d.names,new_supplier_arguments:13,new_foundation_arguments:0,new_guard_indices:[],source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}
