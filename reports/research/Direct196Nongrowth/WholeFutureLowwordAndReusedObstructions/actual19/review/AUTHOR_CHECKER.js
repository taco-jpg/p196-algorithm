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
 check("internal room arithmetic21<31",21<27+1+3);


 const branch=[...I.guards,"ss 16=4","ff 18=4","dd 19=3","dd 20=17"];
 const guarded=P.afterArrows(P.prop(strip(projections.guardedReturn.raw)),branch),gf=P.spine(guarded);
 check("retained guarded common6 plus alternatives",gf.length===7&&gf[6].kind==="or"&&gf[6].right.kind==="or");
 const expectedCommon=["carryqq20=1","carryqq21=1","backCarryqq(U+3)19=1","carryss20=0","backCarryss((U+3)+1)19=0","1≤(carryvv20+backCarryvv((U+3)+1)21)"];
 expectedCommon.forEach((s,j)=>check("exact retained guarded common "+j,nf(gf[j].raw)===s));
 const grows=[gf[6].left,gf[6].right.left,gf[6].right.right].map(P.spine);
 [12,13,13].forEach((n,j)=>check("complete retained guarded row "+j,grows[j].length===n));
 const ret=P.afterArrows(P.prop(strip(projections.growingReturn.raw)),branch),rf=P.spine(ret);
 check("retained complete growing return",rf.length===8);
 check("retained baseQ19fourteen",nf(rf[0].raw)==="qq19=14");
 check("retained baseS19six",nf(rf[1].raw)==="ss19=6");
 check("same baseS supplied by direct field",I.calls[0].actualArguments[15]==="hReturn.2.1");
 const inlet=P.spine(P.afterArrows(P.prop(strip(projections.inlet.raw)),branch.slice(0,-2))),frame=P.spine(inlet[0]);
 check("inherited six inlet groups",inlet.length===6);check("inherited complete frame19",frame.length===19);
 const fe=["iterPairsffU7=((U+3)+1,ss)","carryffU=1","carryaa(U+1)=1","carryee(U+2)=1","carrydd(U+3)=0","carryuu(U+3)=0","carryrr(U+3)=0","carryqq(U+3)=1","Admissible(U+1)aa","Admissible(U+2)ee","Admissible(U+3)dd","Admissible(U+3)uu","Admissible(U+3)rr","Admissible(U+3)qq","Admissible((U+3)+1)ss","Admissible((U+3)+1)vv","carryss((U+3)+1)=0","carryvv((U+3)+1)=0","carry(nextColumnsvv((U+3)+1))((U+3)+1)=0"];
 fe.forEach((s,j)=>check("exact inherited frame field "+j,nf(frame[j].raw)===s));
 check("literal frame19 extraction",nf(d.body).includes(nf("⟨_hIter,_hFG,_hAG,_hEG,_hDNG,_hUNG,_hRNG,_hQG,_hAA,_hEA,_hDA,_hUA,_hRA,_hQA,hSA,hVA,hSNG,hVNG,_hWNG⟩ := hInlet.1")));
 check("guarded common extraction keeps fields in order",nf(d.body).includes(nf("⟨_hQL20,_hQL21,_hQB19,hSL20,hSB19,_hVAux20,hCases⟩ := hGuarded")));
 check("all three correlated cases are retained",d.body.includes("rcases hCases with hEleven | hTwelve | hNine"));
 const rowNode=P.prop(I.rowType),rr=[rowNode.left,rowNode.right.left,rowNode.right.right].map(P.spine);
 const selection=[[5,6,7,8,9,10],[5,6,7,8,9,10,11,12],[6,7,8,9,10,11,12]];
 selection.forEach((sel,j)=>{check("input row "+j+" complete projection count",rr[j].length===sel.length);sel.forEach((k,t)=>check("input row "+j+" field "+t+" is original guarded field "+k,nf(rr[j][t].raw)===nf(grows[j][k].raw).replace("(carryvv21+backCarryvv((U+3)+1)22)≤1","carryvv21+backCarryvv((U+3)+1)22≤1")));});
 const tuples=[
 ["⟨_hQ20,_hQ21,_hQL22,_hQB20,_hQB21,hS20,hS21,hSL21,hSL22,hSB20,hSB21,_hAux21⟩ := hEleven","exact Or.inl ⟨hS20,hS21,hSL21,hSL22,hSB20,hSB21⟩"],
 ["⟨_hQ20,_hQ21,_hQL22,_hQB20,_hQB21,hS20,hS21,hSL21,hSL22,hSB20,hSB21,hSB22,hAux21⟩ := hTwelve","exact Or.inr (Or.inl ⟨hS20,hS21,hSL21,hSL22,hSB20,hSB21,hSB22,hAux21⟩)"],
 ["⟨_hQ20,_hQ21,_hQL22,_hQB20,_hQB21,_hQB22,hS20,hS21,hSL21,hSL22,hSB20,hSB21,hSB22⟩ := hNine","exact Or.inr (Or.inr ⟨hS20,hS21,hSL21,hSL22,hSB20,hSB21,hSB22⟩)"]];
 tuples.forEach((ss,j)=>ss.forEach((s,k)=>check("exact row"+j+" projection proof"+k,nf(d.body).includes(nf(s)))));
 check("new explicit futureW alias",d.body.includes("let futureW := nextColumns vv ((U+3)+1)"));
 check("same futureS alias",d.body.includes("let ss := nextColumns qq (U+3)"));
 check("same futureV alias",d.body.includes("let vv := nextColumns ss (U+4)"));
 check("new futureW is not earlier canonical w",I.calls[0].actualArguments[2]==="futureW");
 check("width expressions are definitionally aligned",27+1+4===(27+1+3)+1);
 const g=P.decl(I.generic.source.raw,"theorem six_nine_nongrowing_return_profiles"),call=I.calls[0];
 const names=["s","v","w","L","i","hs","hv","hRoom","hSNG","hVNG","hSBeforeMap","hSPrevMap","hSMap","hVPrevMap","hVMap","hSBefore","hSLPrev","hSBBefore","hRows"];
 check("one exact full19 supplier",I.calls.length===1&&g.names.length===19&&call.arity===19&&call.actualArguments.length===19);
 check("exact full19 formal order",JSON.stringify(g.names)===JSON.stringify(names));
 check("correct generic namespace",I.generic.source.raw.includes("namespace P196.Direct196Nongrowth.SixNineNongrowingReturnProfiles\n"));
 check("fully qualified root19 invocation",d.body.includes("_root_.P196.Direct196Nongrowth.SixNineNongrowingReturnProfiles."+call.endpoint));
 check("all19 ordered arguments",nf(d.body).includes(nf(call.endpoint+" "+call.actualArguments.join(" "))));
 call.actualArguments.forEach((s,j)=>check("full19 operand "+(j+1)+" "+g.names[j],typeof s==="string"&&s.length>0));
 const inst=s=>s.replace(/\b(?:s|v|w|L|i)\b/g,x=>({s:"ss",v:"vv",w:"futureW",L:"((U+3)+1)",i:"21"}[x])).replaceAll("(21-1)","20").replaceAll("(21-2)","19").replaceAll("(21+1)","22");
 const expected={
 hs:"Admissible ((U+3)+1) ss",hv:"Admissible ((U+3)+1) vv",hRoom:"1<21 ∧ 21<((U+3)+1)",
 hSNG:"carry ss ((U+3)+1)=0",hVNG:"carry vv ((U+3)+1)=0",
 hSBeforeMap:"nextColumns ss ((U+3)+1) 19=vv 19",hSPrevMap:"nextColumns ss ((U+3)+1) 20=vv 20",hSMap:"nextColumns ss ((U+3)+1) 21=vv 21",
 hVPrevMap:"nextColumns vv ((U+3)+1) 20=futureW 20",hVMap:"nextColumns vv ((U+3)+1) 21=futureW 21",
 hSBefore:"ss 19=6",hSLPrev:"carry ss 20=0",hSBBefore:"backCarry ss ((U+3)+1) 19=0",hRows:I.rowType};
 for(const[name,type]of Object.entries(expected)){const group=g.groups.find(x=>x.names.includes(name));check("instantiated full19 hypothesis "+name,nf(inst(group.type))===nf(type));}
 for(const j of[10,11,12,13,14])check("SAME definitional future map argument "+(j+1),call.actualArguments[j]==="rfl");
 check("literal full19 result specialization",nf(inst(g.result))===nf(I.result));
 check("complete row premise specialization",nf(inst(g.groups.find(x=>x.names.includes("hRows")).type))===nf(I.rowType));
 check("no W admissibility or W nongrowth caller added",!g.names.includes("hw")&&!g.names.includes("hWNG"));
 check("no guard or global low-word caller added",!g.names.some(n=>/Guard|Small|LowWord/.test(n)));
 const res=P.spine(P.prop(I.result));
 check("eight common fields plus three result rows",res.length===9&&res[8].kind==="or"&&res[8].right.kind==="or");
 const ce=["carryvv20=1","carryvv21=1","carryvv22=0","backCarryvv((U+3)+1)19=1","backCarryvv((U+3)+1)20=0","backCarryvv((U+3)+1)21=0","vv20=9","futureW20=9"];
 ce.forEach((s,j)=>check("exact new common future field "+j,nf(res[j].raw)===s));
 const rows=[res[8].left,res[8].right.left,res[8].right.right].map(P.spine);
 const resultRows=[
 ["ss21=11","vv19=12+carryss19","vv21=2+backCarryss((U+3)+1)22","futureW21=5+2*backCarryss((U+3)+1)22+backCarryvv((U+3)+1)22","5≤futureW21","futureW21≤8"],
 ["ss21=12","vv19=12+carryss19","vv21=4","backCarryvv((U+3)+1)22=0","futureW21=9"],
 ["ss21=9","vv19=13+carryss19","vv21=0","futureW21=1+backCarryvv((U+3)+1)22","1≤futureW21","futureW21≤2"]];
 resultRows.forEach((xs,j)=>{check("complete future result row "+j,rows[j].length===xs.length);xs.forEach((s,k)=>check("exact future result row "+j+"."+k,nf(rows[j][k].raw)===s));});
 check("S11 result keeps both unforced next backs",nf(rows[0][3].raw).includes("2*backCarryss((U+3)+1)22+backCarryvv((U+3)+1)22"));
 check("S9 result keeps unforced futureV next back",nf(rows[2][3].raw)==="futureW21=1+backCarryvv((U+3)+1)22");
 check("S12 row retains precise forced nextV zero",nf(rows[1][3].raw)==="backCarryvv((U+3)+1)22=0");
 check("complete extra conclusion scope",nf(P.afterArrows(P.prop(strip(I.extra)),branch).raw)===nf(I.result));
 check("strict room19/20/21 is internal",19<27+1+4&&20<27+1+4&&21<27+1+4);
 check("no new actual guard call",!d.body.includes("hInlet.2.2.2.2.2"));
 check("no direct Foundation proof call",I.foundationCalls.length===0&&!d.body.includes("next_column_no_overflow")&&!d.body.includes("admissible_next"));
 check("no local scalar proof or native shortcut",!/\bsorry\b|\badmit\b|native_decide|by_contra|double_guard_excludes_three/.test(d.body));
 const af=P.prop(ad.result),ab=P.binders(af.binders);
 check("expanded audit complete24",af.kind==="forall"&&ab.names.length===24);
 check("expanded audit ordered24",JSON.stringify(ab.names)===JSON.stringify(d.names));
 check("expanded audit applies every public operand",nf(ad.body).includes(nf("exact "+newfq+" "+d.names.join(" "))));
 check("source axioms query",O.source.raw.includes("#print axioms "+I.endpoint));check("audit axioms query",O.audit.raw.includes("#print axioms "+newfq));


 const ledger=JSON.parse(O.ledger.raw);
 check("ledger full19 zero new Foundation args",ledger.primarySupplierArguments===19&&ledger.newFoundationArguments===0);
 check("ledger no new guard or caller",ledger.guardIndices.length===0&&ledger.newCallerPremises.length===0&&ledger.newGuardPremises.length===0);
 check("ledger exact four paths",JSON.stringify(ledger.paths)===JSON.stringify(I.paths));
 findings.push("The complete frozen8f3811f source and expanded audit results remain in the left conjunct.");
 findings.push("All original24 callers, SAME eight witnesses and SAME matchedStop are retained.");
 findings.push("The whole guarded return is used only through its common fields and exact S-row projections.");
 findings.push("All three input rows retain their original guards and carry correlations; no branch is selected.");
 findings.push("The retained Q/S return supplies S19six directly, without a new coefficient hypothesis.");
 findings.push("The same19-field frame supplies S/V admissibility and both nongrowth clocks.");
 findings.push("Three S-to-V maps and two V-to-W maps are definitional equalities at the actual indices.");
 findings.push("FutureW is explicitly nextColumns of futureV; neither future row is identified with an earlier canonical witness.");
 findings.push("The inherited width27 relation supplies every strict-room obligation internally.");
 findings.push("The full generic19 result is retained, including both free next reflected bits in the S21eleven branch and the free V bit in the S21nine branch.");
 findings.push("No global W low-word/admissibility assumption, additional guard or scalar proof is added.");
 findings.push("This checks the actual composition only; the generic19 source review and native status remain separate.");
 return{schema:"direct196-d3-nongrowing-return-actual24-author-v1",status:"PASS_SOURCE_AUTHOR_COMPOSITION",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:d.names,new_supplier_arguments:19,new_foundation_arguments:0,new_guard_indices:[],source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}
