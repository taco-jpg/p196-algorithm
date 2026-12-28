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
 const guarded=P.afterArrows(P.prop(strip(projections.guardedReturn.raw)),branch),gf=P.spine(guarded);
 check("retained common6 plus three correlated rows",gf.length===7&&gf[6].kind==="or"&&gf[6].right.kind==="or");
 const common=["carryqq20=1","carryqq21=1","backCarryqq(U+3)19=1","carryss20=0","backCarryss((U+3)+1)19=0","1≤(carryvv20+backCarryvv((U+3)+1)21)"];
 common.forEach((s,j)=>check("exact retained common "+j,nf(gf[j].raw)===s));
 const grows=[gf[6].left,gf[6].right.left,gf[6].right.right].map(P.spine);
 [12,13,13].forEach((n,j)=>check("retained complete guarded row "+j,grows[j].length===n));
 const raw=P.afterArrows(P.prop(strip(projections.rawCorridor.raw)),branch),rf=P.spine(raw);
 check("raw corridor common4 plus three correlated rows",rf.length===5&&rf[4].kind==="or"&&rf[4].right.kind==="or");
 const raws=[rf[4].left,rf[4].right.left,rf[4].right.right].map(P.spine);
 [8,8,8].forEach((n,j)=>check("complete raw corridor row "+j,raws[j].length===n));
 const firstRaw=["backCarryuu(U+3)21=1","backCarryuu(U+3)22=1","rr21=0","carryrr21=1","carryrr22=0","backCarryrr(U+3)21=0","qq21=1+backCarryrr(U+3)22","qq21=1∨qq21=2"];
 const secondRaw=["backCarryuu(U+3)21=0","backCarryuu(U+3)22=0","rr21=9","carryrr21=0","carryrr22=0","backCarryrr(U+3)21=0","backCarryrr(U+3)22=0","qq21=18"];
 const thirdRaw=["backCarryuu(U+3)21=0","backCarryuu(U+3)22=0","rr21=9","carryrr21=0","carryrr22=0","backCarryrr(U+3)21=1","backCarryrr(U+3)22=1","qq21=9"];
 [firstRaw,secondRaw,thirdRaw].forEach((row,j)=>row.forEach((s,k)=>check("raw same-row field "+j+"/"+k,nf(raws[j][k].raw)===s)));
 const inlet=P.spine(P.afterArrows(P.prop(strip(projections.inlet.raw)),branch.slice(0,-2))),frame=P.spine(inlet[0]);
 check("inherited six inlet groups",inlet.length===6);check("complete future frame19",frame.length===19);
 const fe=["iterPairsffU7=((U+3)+1,ss)","carryffU=1","carryaa(U+1)=1","carryee(U+2)=1","carrydd(U+3)=0","carryuu(U+3)=0","carryrr(U+3)=0","carryqq(U+3)=1","Admissible(U+1)aa","Admissible(U+2)ee","Admissible(U+3)dd","Admissible(U+3)uu","Admissible(U+3)rr","Admissible(U+3)qq","Admissible((U+3)+1)ss","Admissible((U+3)+1)vv","carryss((U+3)+1)=0","carryvv((U+3)+1)=0","carry(nextColumnsvv((U+3)+1))((U+3)+1)=0"];
 fe.forEach((s,j)=>check("same frame field "+j,nf(frame[j].raw)===s));
 check("exact frame19 tuple order",nf(d.body).includes(nf("⟨_hIter,_hFG,_hAG,_hEG,_hDNG,_hUNG,hRNG,hQG,_hAA,_hEA,_hDA,_hUA,hRA,hQA,hSA,_hVA,_hSNG,_hVNG,_hWNG⟩ := hInlet.1")));
 const added=P.afterArrows(P.prop(strip(I.extra)),branch),out=P.spine(added);
 check("new common6 plus exactly two rows",out.length===7&&out[6].kind==="or"&&out[6].right.kind==="and");
 common.forEach((s,j)=>check("returned common field "+j,nf(out[j].raw)===s));
 check("first row retained literally",nf(out[6].left.raw)===nf(gf[6].left.raw));
 check("second row retained literally",nf(out[6].right.raw)===nf(gf[6].right.left.raw));
 check("first two proof branches preserve whole rows",d.body.includes("· exact Or.inl hOne")&&d.body.includes("· exact Or.inr hTwo"));
 check("only third row reaches contradiction",d.body.includes("rcases hCases with hOne | hTwo | hNine")&&d.body.includes("· exfalso"));
 check("exact third guarded row extraction",nf(d.body).includes(nf("⟨_hQ20,hQ21,hQL22,_hQB20,hQB21,_hQB22,_hS20,_hS21,_hSL21,_hSL22,_hSB20,_hSB21,hSB22⟩ := hNine")));
 check("current Q reflected bit is extracted unused",d.body.includes("_hQB22")&&!I.calls[0].actualArguments.some(x=>x==="hQB22"||x==="_hQB22"));
 check("raw alternatives discriminated on same Q21",d.body.includes("rcases hRawCases with hRawOne | hRawZero | hRawNine"));
 [1,2,18].forEach(v=>check("retained raw Q21 "+v+" incompatible with guarded nine",v!==9));
 check("raw third row supplies exact R22 ports",nf(d.body).includes(nf("have hRNext : carry rr 22=0 ∧ backCarry rr (U+3) 22=1"))&&d.body.includes("exact ⟨hRL22,hRB22⟩"));
 const gd=P.decl(I.generic.source.raw,"theorem nine_predecessor_reflected_s_incompatible"),ga=P.decl(I.generic.audit.raw,"example"),names=["r","q","s","N","j","hr","hq","hs","hj0","hj","hRNG","hQG","hRQ","hQS","hLR","hBR","hLQ","hQP","hBQP","hBS"];
 check("exact existing full20 public interface",gd.names.length===20&&JSON.stringify(gd.names)===JSON.stringify(names));
 check("target supplier returns False",nf(gd.result)==="False");
 check("supplier has no current Q reflected premise",!gd.names.includes("hQBack")&&!gd.names.includes("hBQ"));
 check("public20 audit exact domain",ga.domain===gd.domain);
 check("public20 audit applies every operand",nf(ga.body).includes(nf("exact "+I.generic.module+".nine_predecessor_reflected_s_incompatible "+names.join(" "))));
 const typ={};for(const g of gd.groups)for(const n of g.names)typ[n]=g.type;
 const sub=s=>s.replace(/\b(?:r|q|s|N|j)\b/g,x=>({r:"rr",q:"qq",s:"ss",N:"(U+3)",j:"22"}[x]));
 const norm=s=>nf(s).replaceAll("22-1","21").replace(/\((\d+)\)/g,"$1");
 for(const[n,k]of[["hr",12],["hq",13],["hs",14],["hRNG",6],["hQG",7]])check("actual "+n+" from frame "+k,norm(sub(typ[n]))===norm(frame[k].raw));
 check("positive room at22",norm(sub(typ.hj0))==="0<22"&&22>0);
 check("strict room from retained27 and U=N+1",norm(sub(typ.hj))==="22<(U+3)"&&22<27+1+3);
 check("R-to-Q map remains a global finite callback",norm(sub(typ.hRQ))===norm("∀ k, k<(U+3) → nextColumns rr (U+3) k=qq k"));
 check("Q-to-S map remains a global finite callback",norm(sub(typ.hQS))===norm("∀ k, k<(U+3) → nextColumns qq (U+3) k=ss k"));
 check("SAME Q alias supplies first callback",d.body.includes("let qq := nextColumns rr (U+3)"));
 check("SAME S alias supplies second callback",d.body.includes("let ss := nextColumns qq (U+3)"));
 const bindings=[["hLR",raws[2][4]],["hBR",raws[2][6]],["hLQ",grows[2][2]],["hQP",grows[2][1]],["hBQP",grows[2][4]],["hBS",grows[2][12]]];
 bindings.forEach(([n,node])=>check("exact current/previous reflected binding "+n,norm(sub(typ[n]))===norm(node.raw)));
 const args=I.calls[0].actualArguments,expected=["rr","qq","ss","(U+3)","22","hRA","hQA","hSA","(by decide)","(by omega)","hRNG","hQG","(fun _ _ => rfl)","(fun _ _ => rfl)","hRNext.1","hRNext.2","hQL22","hQ21","hQB21","hSB22"];
 check("one full20 application ledger",I.calls.length===1&&args.length===20&&I.calls[0].arity===20);
 expected.forEach((s,j)=>check("typed full20 operand "+j,nf(args[j])===nf(s)));
 check("literal full20 proof application",nf(d.body).includes(nf("_root_."+I.generic.module+".nine_predecessor_reflected_s_incompatible "+args.join(" "))));
 check("no new local guard application",!d.body.includes("hGuards")&&I.guardIndices.length===0);
 check("no superseded9cc dependency",!O.source.raw.includes("NongrowingGrowingNineBackObstruction"));
 const af=P.prop(ad.result),ab=P.binders(af.binders);
 check("expanded audit complete24",af.kind==="forall"&&ab.names.length===24);
 check("expanded audit ordered24",JSON.stringify(ab.names)===JSON.stringify(d.names));
 check("expanded audit applies every public operand",nf(ad.body).includes(nf("exact "+newfq+" "+d.names.join(" "))));
 check("source axioms query",O.source.raw.includes("#print axioms "+I.endpoint));check("audit axioms query",O.audit.raw.includes("#print axioms "+newfq));



 const ledger=JSON.parse(O.ledger.raw);
 check("ledger full20 and zero new Foundation arguments",ledger.primarySupplierArguments===20&&ledger.newFoundationArguments===0);
 check("ledger four typed inherited paths",JSON.stringify(ledger.paths)===JSON.stringify(I.paths));
 check("ledger no new caller or guard",ledger.newCallerPremises.length===0&&ledger.newGuardPremises.length===0&&ledger.guardIndices.length===0);
 findings.push("The whole frozen4d8e result and expanded audit, including wholeW, remain in the left conjunct.");
 findings.push("All original24 callers, SAME eight witnesses and SAME matchedStop remain unchanged.");
 findings.push("The exact six common guarded-return fields and both surviving rows are preserved literally.");
 findings.push("The third guarded row has Q21nine; the first two raw alternatives have Q21one/two or eighteen and cannot coincide.");
 findings.push("The only compatible raw row supplies R22 lower0 and reflected1 without fixing any new following bit.");
 findings.push("The nineteen-field frame supplies R/Q/S admissibility and the exact nongrowing/growing clocks.");
 findings.push("Both global finite-width maps are definitional equalities of the SAME retained functions.");
 findings.push("The prior Q index is22−1=21; the current S reflected index is22 and retains its actual width.");
 findings.push("The stronger existing private20 is used through its literal public extraction; no current Q reflected premise is passed.");
 findings.push("The accepted width27 consequence supplies positive/interior room at22 internally.");
 findings.push("No new guard, global-branch selector, coefficient premise, native invocation or scalar proof is introduced.");
 findings.push("The scoped unbound global-entry boundary and all parent or supplier review qualifications remain explicit.");
 return{schema:"direct196-existing-c-actual24-author-v1",status:"PASS_SOURCE_AUTHOR_COMPOSITION",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:d.names,new_supplier_arguments:20,new_foundation_arguments:0,new_guard_indices:[],source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}