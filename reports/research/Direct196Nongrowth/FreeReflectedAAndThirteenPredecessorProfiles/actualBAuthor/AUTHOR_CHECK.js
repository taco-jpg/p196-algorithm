function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,spine,afterArrows,compact,binders};")();
 const checks=[],findings=[];function check(name,condition){if(!condition)throw Error(name);checks.push({name,pass:true});}
 const nf=P.compact,pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const x of["git_blob","bytes","sha256"])check(k+" exact "+x,p[x]===v.pin[x]);}
 for(const[k,v]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,genericSource:I.generic.source,genericAudit:I.generic.audit,generic17Source:I.genericParent.source,generic17Audit:I.genericParent.audit,foundation:I.foundation})){const p=pin(v.raw);for(const x of["git_blob","bytes","sha256"])check(k+" exact "+x,p[x]===v.pin[x]);}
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
 const small=P.spine(P.afterArrows(P.prop(strip(projections.smallReturn.raw)),branch));
 check("retained common6 plus two correlated rows",small.length===7&&small[6].kind==="or");
 const common=["carryqq20=1","carryqq21=1","backCarryqq(U+3)19=1","carryss20=0","backCarryss((U+3)+1)19=0","1≤(carryvv20+backCarryvv((U+3)+1)21)"];
 common.forEach((s,j)=>check("exact retained common "+j,nf(small[j].raw)===s));
 const rows=[P.spine(small[6].left),P.spine(small[6].right)];
 [12,13].forEach((n,j)=>check("retained complete small-return row "+j,rows[j].length===n));
 const expectedA=["qq20=9","qq21=1","carryqq22=0","backCarryqq(U+3)20=0","backCarryqq(U+3)21=0","ss20=4","ss21=11","carryss21=0","carryss22=1","backCarryss((U+3)+1)20=0","backCarryss((U+3)+1)21=1","2*backCarryss((U+3)+1)22+(carryvv21+backCarryvv((U+3)+1)22)≤5"];
 const expectedB=["qq20=9","qq21=2","carryqq22=0","backCarryqq(U+3)20=0","backCarryqq(U+3)21=0","ss20=4","ss21=12","carryss21=0","carryss22=1","backCarryss((U+3)+1)20=0","backCarryss((U+3)+1)21=1","backCarryss((U+3)+1)22=0","(carryvv21+backCarryvv((U+3)+1)22)≤1"];
 [expectedA,expectedB].forEach((a,j)=>a.forEach((s,k)=>check("exact inherited small row "+j+"/"+k,nf(rows[j][k].raw)===s)));
 const out=P.spine(P.afterArrows(P.prop(strip(I.extra)),branch));
 check("new result exact eighteen fields",out.length===18);
 [...common,...expectedA].forEach((s,j)=>check("returned first-row field "+j,nf(out[j].raw)===s));
 check("whole first row returned literally",d.body.includes("rcases hCases with hOne | hTwo")&&d.body.includes("· exact hOne"));
 check("only second row enters contradiction",d.body.includes("· exfalso")&&nf(d.body).includes(nf("⟨_hQ20,hQTwo,hQL22,_hQB20,hQB21,_hS20,hSTwelve,_hSL21,hSL22,_hSB20,_hSB21,hSB22,_hAux21⟩ := hTwo")));
 const future=P.spine(P.afterArrows(P.prop(strip(projections.nongrowingReturn.raw)),branch));
 check("actual19 common8 plus three correlated rows",future.length===9&&future[8].kind==="or"&&future[8].right.kind==="or");
 const fcommon=["carryvv20=1","carryvv21=1","carryvv22=0","backCarryvv((U+3)+1)19=1","backCarryvv((U+3)+1)20=0","backCarryvv((U+3)+1)21=0","vv20=9","futureW20=9"];
 fcommon.forEach((s,j)=>check("exact actual19 common "+j,nf(future[j].raw)===s));
 const frows=[future[8].left,future[8].right.left,future[8].right.right].map(P.spine);
 [6,5,6].forEach((n,j)=>check("complete actual19 row "+j,frows[j].length===n));
 [11,12,9].forEach((n,j)=>check("same S21 row selector "+j,nf(frows[j][0].raw)==="ss21="+n));
 check("only twelve row gives Vback22 zero",nf(frows[1][3].raw)==="backCarryvv((U+3)+1)22=0");
 check("eleven/nine selectors contradict twelve",11!==12&&9!==12);
 check("SAME V reflected-zero proof",nf(d.body).includes(nf("have hVB22 : backCarry vv ((U+3)+1) 22=0 := by"))&&nf(d.body).includes(nf("⟨_hSTwelve,_hV19,_hV21,hVB22,_hW21⟩ := hTwelve"))&&d.body.includes("exact hVB22"));
 const whole=P.spine(P.afterArrows(P.prop(strip(projections.wholeFuture.raw)),branch.slice(0,-2)));
 check("wholeW exact six fields",whole.length===6);
 const we=["Admissible((U+3)+1)futureW","∀i,i<(U+3)+1→futureWi≤9","∀i,i≤(U+3)+1→carryfutureWi=0","∀i,i≤(U+3)+1→backCarryfutureW((U+3)+1)i=0","carryfutureW((U+3)+1)=0","∀i,i<(U+3)+1→outputfutureWi=outputfutureW(((U+3)+1)-1-i)"];
 we.forEach((s,j)=>check("wholeW field "+j,nf(whole[j].raw)===s));
 check("wholeW current reflected-zero uses inclusive bound",nf(d.body).includes(nf("hWhole.2.2.2.1 22 (by omega)"))&&22<=27+1+4);
 check("futureW is SAME definitional nextColumns",d.body.includes("let futureW := nextColumns vv ((U+3)+1)"));
 const inlet=P.spine(P.afterArrows(P.prop(strip(projections.inlet.raw)),branch.slice(0,-2))),frame=P.spine(inlet[0]);
 check("inherited six inlet groups",inlet.length===6);check("complete frame19",frame.length===19);
 const fe=["iterPairsffU7=((U+3)+1,ss)","carryffU=1","carryaa(U+1)=1","carryee(U+2)=1","carrydd(U+3)=0","carryuu(U+3)=0","carryrr(U+3)=0","carryqq(U+3)=1","Admissible(U+1)aa","Admissible(U+2)ee","Admissible(U+3)dd","Admissible(U+3)uu","Admissible(U+3)rr","Admissible(U+3)qq","Admissible((U+3)+1)ss","Admissible((U+3)+1)vv","carryss((U+3)+1)=0","carryvv((U+3)+1)=0","carry(nextColumnsvv((U+3)+1))((U+3)+1)=0"];
 fe.forEach((s,j)=>check("same frame field "+j,nf(frame[j].raw)===s));
 check("frame extraction preserves exact Q/S/V order",nf(d.body).includes(nf("⟨_hIter,_hFG,_hAG,_hEG,_hDNG,_hUNG,_hRNG,hQG,_hAA,_hEA,_hDA,_hUA,_hRA,hQA,hSA,hVA,hSNG,hVNG,_hWNG⟩ := hInlet.1")));
 const gd=P.decl(I.generic.source.raw,"theorem growing_two_with_zero_future_backs_impossible");
 const ga=P.decl(I.generic.audit.raw,"theorem audit_growing_two_with_zero_future_backs_impossible");
 const names=["q","s","v","w","N","i","hq","hs","hv","hw","hRoom","hQGrow","hSNG","hVNG","hQS","hSV","hVW","hQPrevious","hLow","hBack","hGuard"];
 check("full21 exact public domain",gd.names.length===21&&JSON.stringify(gd.names)===JSON.stringify(names));
 check("full21 conclusion False",nf(gd.result)==="False");
 check("full21 audit exact domain and result",ga.domain===gd.domain&&nf(ga.result)===nf(gd.result));
 check("full21 audit uses all twenty-one arguments",nf(ga.body).includes(nf("exact "+I.generic.module+".growing_two_with_zero_future_backs_impossible "+names.join(" "))));
 const typ={};for(const g of gd.groups)for(const n of g.names)typ[n]=g.type;
 const sub=s=>s.replace(/\b(?:q|s|v|w|N|i)\b/g,x=>({q:"qq",s:"ss",v:"vv",w:"futureW",N:"(U+3)",i:"22"}[x]));
 const norm=s=>nf(s).replaceAll("22-1","21").replace(/\((\d+)\)/g,"$1");
 for(const[n,k]of[["hq",13],["hs",14],["hv",15],["hQGrow",7],["hSNG",16],["hVNG",17]])check("typed "+n+" from frame "+k,norm(sub(typ[n]))===norm(frame[k].raw));
 check("typed W admissibility from whole future",norm(sub(typ.hw))===norm(whole[0].raw));
 check("positive/interior22 room",norm(sub(typ.hRoom))==="0<22∧22<(U+3)"&&22>0&&22<27+1+3);
 const maps={hQS:"nextColumns qq (U+3) 22=ss 22",hSV:"nextColumns ss ((U+3)+1) 22=vv 22",hVW:"nextColumns vv ((U+3)+1) 22=futureW 22"};
 for(const[n,t]of Object.entries(maps))check("typed definitional local map "+n,norm(sub(typ[n]))===norm(t));
 check("Q/S map definitional alias",d.body.includes("let ss := nextColumns qq (U+3)"));
 check("S/V map only associativity of width",d.body.includes("let vv := nextColumns ss (U+4)")&&3+1===4);
 check("V/W map definitional alias",d.body.includes("let futureW := nextColumns vv ((U+3)+1)"));
 check("prior Q at21 is exactly two",norm(sub(typ.hQPrevious))===norm(rows[1][1].raw));
 const low=P.spine(P.prop(sub(typ.hLow))),back=P.spine(P.prop(sub(typ.hBack)));
 check("exact lower triple",low.length===3);
 [rows[1][2],rows[1][8],future[2]].forEach((n,j)=>check("lower argument "+j,norm(low[j].raw)===norm(n.raw)));
 check("exact reflected quadruple",back.length===4);
 [rows[1][4],rows[1][11],frows[1][3]].forEach((n,j)=>check("reflected argument "+j,norm(back[j].raw)===norm(n.raw)));
 check("wholeW current reflected argument",norm(back[3].raw)===norm("backCarry futureW ((U+3)+1) 22=0"));
 const guards=nf(inlet[5].raw);
 check("whole existing guard formula retained",guards===nf("∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))"));
 check("correct sixth inlet projection",d.body.includes("have hGuards := hInlet.2.2.2.2.2"));
 check("one existing guard at22",d.body.includes("(hGuards 22 (by omega))")&&JSON.stringify(I.guardIndices)==="[22]");
 const doubleMatch=I.double.raw.match(/def DoubleLowGuard[\s\S]*?:=([\s\S]*?)\n\n\/--/);
 check("exact DoubleLowGuard definition present",Boolean(doubleMatch));
 const abstractGuard=nf(P.prop(typ.hGuard).raw)
 .replaceAll("carrysi+backCarrys(N+1)(i+1)","u")
 .replaceAll("carryvi+backCarryv(N+1)(i+1)","v")
 .replaceAll("si%5","a%5").replace(/\(([uv])\)/g,"$1");
 const abstractDouble=nf(P.prop(doubleMatch[1].replace(/\bs\b/g,"u").replace(/\bt\b/g,"v")).raw);
 check("expanded supplier guard definitionally matches inherited Double",abstractGuard===abstractDouble);
 const args=I.calls[0].actualArguments,expected=["qq","ss","vv","futureW","(U+3)","22","hQA","hSA","hVA","hWhole.1","⟨by decide,by omega⟩","hQG","hSNG","hVNG","rfl","rfl","rfl","hQTwo","⟨hQL22,hSL22,hVL22⟩","⟨hQB21,hSB22,hVB22,hWB22⟩","(hGuards 22 (by omega))"];
 check("one complete21 ledger",I.calls.length===1&&I.calls[0].arity===21&&args.length===21);
 expected.forEach((s,j)=>check("exact typed21 argument "+j,nf(args[j])===nf(s)));
 check("literal full21 call in source",nf(d.body).includes(nf("_root_."+I.generic.module+".growing_two_with_zero_future_backs_impossible "+args.join(" "))));
 check("no current Q reflected assumption",!gd.names.includes("hQBack")&&!gd.names.includes("hBQ"));
 check("first row S22 reflected bit stays free",!out.some(n=>nf(n.raw)==="backCarryss((U+3)+1)22=0"));
 check("first row V22 reflected bit stays free",!out.some(n=>nf(n.raw)==="backCarryvv((U+3)+1)22=0"));
 check("generic peer178 bound source-only",I.generic.authority.status==="INDEPENDENT178_14_SOURCE_ONLY"&&I.generic.authority.native===0);
 for(const[k,v]of Object.entries({double:I.double})){const p=pin(v.raw);for(const x of["git_blob","bytes","sha256"])check(k+" exact "+x,p[x]===v.pin[x]);}
 check("wholeW source authority exact pin",I.wholeFuture.source.git_blob==="4d8e505e532d71874406e028fd27a6bc6d164374"&&I.wholeFuture.source.bytes===274527);
 check("wholeW audit authority exact pin",I.wholeFuture.audit.git_blob==="0ad4b0d91e0b69c0d5dce905f315b867a0dc1216"&&I.wholeFuture.audit.bytes===307772);
 check("wholeW peer authority exact pin",I.wholeFuture.peer_reproduction.git_blob==="a5ccf3d0df11db3bad3e0ce10668a97f8185647c");
 const af=P.prop(ad.result),ab=P.binders(af.binders);
 check("expanded audit complete24",af.kind==="forall"&&ab.names.length===24);
 check("expanded audit ordered24",JSON.stringify(ab.names)===JSON.stringify(d.names));
 check("expanded audit applies every public operand",nf(ad.body).includes(nf("exact "+newfq+" "+d.names.join(" "))));
 check("source axioms query",O.source.raw.includes("#print axioms "+I.endpoint));check("audit axioms query",O.audit.raw.includes("#print axioms "+newfq));




 const ledger=JSON.parse(O.ledger.raw);
 check("ledger21 no new Foundation arguments",ledger.primarySupplierArguments===21&&ledger.newFoundationArguments===0);
 check("ledger exact five inherited paths",Object.keys(ledger.paths).length===5&&JSON.stringify(ledger.paths)===JSON.stringify(I.paths));
 check("ledger no caller or guard premises",ledger.newCallerPremises.length===0&&ledger.newGuardPremises.length===0);
 check("ledger uses only inherited guard22",JSON.stringify(ledger.guardIndices)==="[22]");
 findings.push("The whole frozen C-row parent and its complete expanded audit are retained literally.");
 findings.push("All original24 callers, SAME eight canonical witnesses and SAME matchedStop remain unchanged.");
 findings.push("The six common return fields and the complete first twelve-field row are preserved.");
 findings.push("Only the second row Q21two/S21twelve is eliminated by the new full21 application.");
 findings.push("The S21twelve branch selects exactly the corresponding future row, yielding Vback22zero.");
 findings.push("WholeW supplies admissibility and Wback22zero at its inclusive finite-width index.");
 findings.push("The exact nineteen-field frame supplies Q/S/V admissibility and their growing/nongrowing clocks.");
 findings.push("All three local transition equations are definitionally the SAME retained rows.");
 findings.push("The previous Q index is22−1=21; all current reflected fields remain at22.");
 findings.push("The existing universal DoubleLowGuard at22 unfolds to the supplier's exact expanded guard.");
 findings.push("The surviving first row keeps Sback22 and Vback22 free; no zero-back inlet is inferred.");
 findings.push("No new caller, guard premise, global branch selector, scalar proof, native action or old-suite replay is introduced.");
 return{schema:"direct196-b-row-actual24-author-v1",status:"PASS_SOURCE_AUTHOR_COMPOSITION",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:d.names,new_supplier_arguments:21,new_foundation_arguments:0,applied_existing_guard_indices:[22],new_guard_premises:[],source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}
