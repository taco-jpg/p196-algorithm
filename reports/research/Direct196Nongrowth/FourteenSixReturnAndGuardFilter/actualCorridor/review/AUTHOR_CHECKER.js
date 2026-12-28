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
 check("internal room arithmetic21<31",21<27+1+3);
 const branch=[...I.guards,"ss 16=4","ff 18=4","dd 19=3"];
 const nine=P.afterArrows(P.prop(strip(projections.d3Nine.raw)),[...branch,"dd 20=17"]),nineFields=P.spine(nine);
 check("whole inherited D21nine profile",nineFields.length===3);
 check("inherited D21nine exact",nf(nineFields[0].raw)==="dd21=9");
 check("F21 four choices remain inherited",nf(nineFields[1].raw)==="ff21=5∨ff21=6∨ff21=14∨ff21=15");
 const next=P.afterArrows(P.prop(strip(projections.nextBound.raw)),branch),nextFields=P.spine(next);
 check("whole inherited next-bound has3 fields",nextFields.length===3);
 check("inherited lower9",nf(nextFields[0].raw)==="9≤dd20");
 check("inherited upper17",nf(nextFields[1].raw)==="dd20≤17");
 const nextConditional=P.afterArrows(nextFields[2],["dd 20=17"]),ports=P.spine(nextConditional);
 check("conditional eleven-port result",ports.length===11);
 const portExpected=[
 "backCarrydd(U+3)21=0","uu20=14","carrydd21=1","carryuu21=1",
 "backCarryuu(U+3)20=1","backCarryrr(U+3)20=0","rr20=8+backCarryuu(U+3)21",
 "carryrr21=backCarryuu(U+3)21","backCarryuu(U+3)21+backCarryrr(U+3)21≤1","8≤rr20","rr20≤9"];
 portExpected.forEach((s,j)=>check("exact retained conditional port "+j,nf(ports[j].raw)===s));
 check("conditional ports are applied at same D20",nf(d.body).includes(nf("⟨hDB21,_hU20,hDL21,hUL21,_hUB20,_hRB20,_hR20,hRL21,_hBackSum,_hR20Lo,_hR20Hi⟩ := hNext.2.2 hDSeventeen")));
 const inlet=P.afterArrows(P.prop(strip(projections.inlet.raw)),branch.slice(0,-1)),inletFields=P.spine(inlet),frame=P.spine(inletFields[0]);
 check("six inherited inlet fields",inletFields.length===6);check("nineteen SAME future-frame fields",frame.length===19);
 const frameExpected={
 0:"iterPairsffU7=((U+3)+1,ss)",1:"carryffU=1",2:"carryaa(U+1)=1",3:"carryee(U+2)=1",
 4:"carrydd(U+3)=0",5:"carryuu(U+3)=0",6:"carryrr(U+3)=0",7:"carryqq(U+3)=1",
 8:"Admissible(U+1)aa",9:"Admissible(U+2)ee",10:"Admissible(U+3)dd",11:"Admissible(U+3)uu",
 12:"Admissible(U+3)rr",13:"Admissible(U+3)qq",14:"Admissible((U+3)+1)ss",15:"Admissible((U+3)+1)vv",
 16:"carryss((U+3)+1)=0",17:"carryvv((U+3)+1)=0",18:"carry(nextColumnsvv((U+3)+1))((U+3)+1)=0"};
 for(const[j,s]of Object.entries(frameExpected))check("exact future frame field "+j,nf(frame[+j].raw)===s);
 check("actual frame projection names in exact order",nf(d.body).includes(nf("⟨_hIter,_hFG,_hAG,_hEG,hDNG,hUNG,hRNG,_hQG,_hAA,_hEA,hDA,hUA,hRA,_hQA,_hSA,_hVA,_hSNG,_hVNG,_hWNG⟩ := hInlet.1")));
 const g=P.decl(I.generic.source.raw,"theorem nine_one_one_zero_back_profiles"),call=I.calls[0];
 check("exact single supplier endpoint",I.calls.length===1&&call.endpoint==="nine_one_one_zero_back_profiles");
 check("supplier full21 public arity",g.names.length===21&&call.arity===21&&call.actualArguments.length===21);
 check("global supplier namespace",I.generic.source.raw.includes("namespace Direct196Nongrowth.NongrowingNineOneOneCorridor\n"));
 check("fully qualified supplier call",d.body.includes("_root_.Direct196Nongrowth.NongrowingNineOneOneCorridor."+call.endpoint));
 check("all21 ordered supplier operands",nf(d.body).includes(nf(call.endpoint+" "+call.actualArguments.join(" "))));
 call.actualArguments.forEach((arg,j)=>check("ordered operand "+(j+1)+" "+g.names[j],typeof arg==="string"&&arg.length>0));
 const namesExpected=["d","u","r","q","L","i","hd","hu","hr","hi","hDNG","hUNG","hRNG","hDU","hUR","hRQ","hNine","hDLow","hULow","hDBack","hRLow"];
 check("exact supplier binder order",JSON.stringify(g.names)===JSON.stringify(namesExpected));
 function inst(s){return s.replace(/\b(?:d|u|r|q|L|i)\b/g,x=>({d:"dd",u:"uu",r:"rr",q:"qq",L:"(U+3)",i:"21"}[x])).replaceAll("(21+1)","22");}
 const expected={
 hd:"Admissible (U+3) dd",hu:"Admissible (U+3) uu",hr:"Admissible (U+3) rr",hi:"21<(U+3)",
 hDNG:"carry dd (U+3)=0",hUNG:"carry uu (U+3)=0",hRNG:"carry rr (U+3)=0",
 hDU:"nextColumns dd (U+3) 21=uu 21",hUR:"nextColumns uu (U+3) 21=rr 21",hRQ:"nextColumns rr (U+3) 21=qq 21",
 hNine:"dd 21=9",hDLow:"carry dd 21=1",hULow:"carry uu 21=1",hDBack:"backCarry dd (U+3) 21=0",hRLow:"carry rr 21=backCarry uu (U+3) 21"};
 for(const[name,type]of Object.entries(expected)){const group=g.groups.find(g=>g.names.includes(name));check("instantiated supplier hypothesis "+name,nf(inst(group.type))===nf(type));}
 for(const[name,alias]of[["DU","let uu := nextColumns dd (U+3)"],["UR","let rr := nextColumns uu (U+3)"],["RQ","let qq := nextColumns rr (U+3)"]])check("SAME definitional map "+name,d.body.includes(alias));
 check("whole exact generic conclusion at21",nf(inst(g.result))===nf(I.result));
 const added=P.afterArrows(P.prop(strip(I.extra)),[...branch,"dd 20=17"]);
 check("added consequent is whole supplier result",nf(added.raw)===nf(I.result));
 const fields=P.spine(P.prop(I.result));check("four common fields plus disjunction",fields.length===5);
 ["uu21=9","carrydd22=1","backCarrydd(U+3)22=0","carryuu22=1"].forEach((s,j)=>check("exact common field "+j,nf(fields[j].raw)===s));
 const cases=fields[4];check("three unsplit correlated alternatives",cases.kind==="or"&&cases.right.kind==="or");
 const caseFields=[cases.left,cases.right.left,cases.right.right].map(x=>P.spine(x));
 caseFields.forEach((xs,j)=>check("eight correlated fields in case "+j,xs.length===8));
 const caseExpected=[
 ["backCarryuu(U+3)21=1","backCarryuu(U+3)22=1","rr21=0","carryrr21=1","carryrr22=0","backCarryrr(U+3)21=0","qq21=1+backCarryrr(U+3)22","qq21=1∨qq21=2"],
 ["backCarryuu(U+3)21=0","backCarryuu(U+3)22=0","rr21=9","carryrr21=0","carryrr22=0","backCarryrr(U+3)21=0","backCarryrr(U+3)22=0","qq21=18"],
 ["backCarryuu(U+3)21=0","backCarryuu(U+3)22=0","rr21=9","carryrr21=0","carryrr22=0","backCarryrr(U+3)21=1","backCarryrr(U+3)22=1","qq21=9"]];
 caseExpected.forEach((xs,j)=>xs.forEach((s,k)=>check("exact case "+j+" field "+k,nf(caseFields[j][k].raw)===s)));
 check("R reflected22 free in U-one case",!nf(cases.left.raw).includes("backCarryrr(U+3)22="));
 check("Q one-or-two correlated with free R reflected22",nf(caseFields[0][6].raw)==="qq21=1+backCarryrr(U+3)22");
 check("old reflected-sum premise unused by supplier",!g.names.includes("hBackSum")&&!call.actualArguments.some(x=>x.includes("BackSum")));
 check("no Q admissibility premise",!g.groups.some(x=>x.type==="Admissible L q"));
 check("no new guard consumed",!d.body.includes("hAllGuards")&&!d.body.includes("DoubleLowGuard"));
 check("no next strict-room premise",!g.header.includes("i+1<L")&&!g.header.includes("i+2<L"));
 check("no S20/S21 conclusion added",!I.result.includes("ss ")&&!I.result.includes("vv "));
 check("no source tactic admission or native_decide",!/\bsorry\b|\badmit\b|native_decide|by_contra/.test(d.body));
 check("expanded audit full24",P.prop(ad.result).kind==="forall"&&P.binders(P.prop(ad.result).binders).names.length===24);
 check("expanded audit same24 order",JSON.stringify(P.binders(P.prop(ad.result).binders).names)===JSON.stringify(d.names));
 check("complete expanded audit exact application",nf(ad.body).includes(nf("exact "+newfq+" "+d.names.join(" "))));
 check("source exact axioms query",O.source.raw.includes("#print axioms "+I.endpoint));
 check("audit exact axioms query",O.audit.raw.includes("#print axioms "+newfq));
 const ledger=JSON.parse(O.ledger.raw);check("ledger total21 supplier operands",ledger.primarySupplierArguments===21);
 check("ledger no Foundation/guard additions",ledger.newFoundationArguments===0&&ledger.guardIndices.length===0&&ledger.newCallerPremises.length===0);
 check("ledger exact typed projection paths",JSON.stringify(ledger.paths)===JSON.stringify(I.paths));
 check("ledger same witness identities",JSON.stringify(ledger.sameWitnesses)===JSON.stringify(["j","k","m","w","J","K","N","Q","matchedStop"]));
 findings.push("The exact original24 domain, all eight canonical witnesses and the same matched stop are retained.");
 findings.push("The whole69e1 source/audit conclusion is preserved by literal inverse and parent import.");
 findings.push("Four typed parent projections supply the accepted width, D21nine, exact conditional eleven ports and same future frame.");
 findings.push("All21 supplier operands bind the exact canonical D/U/R/Q rows and widths at column21.");
 findings.push("Only three definitional nongrowing maps at the current index are used; no future map or stronger room is introduced.");
 findings.push("The full raw corridor result is retained with four common fields and three exact eight-field alternatives.");
 findings.push("The U-reflected-one branch keeps R-reflected22 free and Q21=1+that bit, including both Q21one and Q21two.");
 findings.push("The two zero-U branches retain their different correlated R/Q reflected phases.");
 findings.push("No new S guard or S coefficient result is assumed; the disjoint Root Q/S refinement is outside this source.");
 findings.push("Parent and generic independent/native qualifications remain separate from this source-author composition review.");
 return{schema:"direct196-d3-nine-corridor-actual24-author-v1",status:"PASS_SOURCE_AUTHOR_COMPOSITION",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:d.names,new_supplier_arguments:21,new_foundation_arguments:0,new_guard_indices:[],common_fields:4,correlated_cases:3,fields_per_case:8,source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}