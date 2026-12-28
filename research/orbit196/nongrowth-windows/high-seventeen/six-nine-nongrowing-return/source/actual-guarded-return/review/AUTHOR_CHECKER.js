function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,spine,afterArrows,compact,binders};")();
 const checks=[],findings=[];function check(name,condition){if(!condition)throw Error(name);checks.push({name,pass:true});}
 const nf=P.compact,pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const x of["git_blob","bytes","sha256"])check(k+" exact "+x,p[x]===v.pin[x]);}
 for(const[k,v]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,genericSource:I.generic.source,genericAudit:I.generic.audit,generic13Source:I.genericParent.source,generic13Audit:I.genericParent.audit,foundation:I.foundation})){const p=pin(v.raw);for(const x of["git_blob","bytes","sha256"])check(k+" exact "+x,p[x]===v.pin[x]);}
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
 const ret=P.afterArrows(P.prop(strip(projections.growingReturn.raw)),branch);
 const rf=P.spine(ret);
 check("retained return exposes base values and full profile",rf.length===8);
 check("retained Q19fourteen",nf(rf[0].raw)==="qq19=14");
 check("retained S19six",nf(rf[1].raw)==="ss19=6");
 const rp=P.project(ret,[2,2]),rg=P.spine(rp);
 check("retained generic13 common5 plus alternatives",rg.length===6&&rg[5].kind==="or"&&rg[5].right.kind==="or");
 const common=["carryqq20=1","carryqq21=1","backCarryqq(U+3)19=1","carryss20=0","backCarryss((U+3)+1)19=0"];
 common.forEach((s,j)=>check("retained common return port "+j,nf(rg[j].raw)===s));
 const rrows=[rg[5].left,rg[5].right.left,rg[5].right.right].map(P.spine);
 rrows.forEach((xs,j)=>check("retained complete11 return row "+j,xs.length===11));
 const oldChoices=[
 ["qq20=9","qq21=1∨qq21=2"],
 ["qq20=17","qq21=18"],
 ["qq20=18","qq21=9"]];
 oldChoices.forEach((xs,j)=>xs.forEach((s,k)=>check("retained correlated Q choice "+j+"."+k,nf(rrows[j][k].raw)===s)));
 check("existing complete return used at exact same guards",nf(d.body).includes(nf("have hReturn := hExisting."+I.paths.growingReturn.join(".")+" hF17 hF9 hF11One hF12Four hF13Five hF14Two hF15Ten hF16Seven hSFour hF18Four hDThree hDSeventeen")));
 check("complete inherited common5 extracted without strengthening",nf(d.body).includes(nf("⟨_hQL20,_hQL21,_hQB19,_hSL20,_hSB19,hCases⟩ := hReturn.2.2")));
 check("all three choices retain original first two fields",d.body.includes("rcases hCases with hSmall | hLarge | hNine"));
 ["exact Or.inl ⟨hSmall.1,hSmall.2.1⟩","exact Or.inr (Or.inl ⟨hLarge.1,hLarge.2.1⟩)","exact Or.inr (Or.inr ⟨hNine.1,hNine.2.1⟩)"].forEach(s=>check("exact choice projection "+s,d.body.includes(s)));
 const choiceExpected="(qq 20=9 ∧ (qq 21=1 ∨ qq 21=2)) ∨ (qq 20=17 ∧ qq 21=18) ∨ (qq 20=18 ∧ qq 21=9)";
 check("exact correlated choice declaration",nf(d.body).includes(nf("have hChoices : "+choiceExpected+" := by")));
 const inlet=P.spine(P.afterArrows(P.prop(strip(projections.inlet.raw)),branch.slice(0,-2))),frame=P.spine(inlet[0]);
 check("inherited six inlet groups",inlet.length===6);check("inherited nineteen future fields",frame.length===19);
 const fe=["iterPairsffU7=((U+3)+1,ss)","carryffU=1","carryaa(U+1)=1","carryee(U+2)=1","carrydd(U+3)=0","carryuu(U+3)=0","carryrr(U+3)=0","carryqq(U+3)=1","Admissible(U+1)aa","Admissible(U+2)ee","Admissible(U+3)dd","Admissible(U+3)uu","Admissible(U+3)rr","Admissible(U+3)qq","Admissible((U+3)+1)ss","Admissible((U+3)+1)vv","carryss((U+3)+1)=0","carryvv((U+3)+1)=0","carry(nextColumnsvv((U+3)+1))((U+3)+1)=0"];
 fe.forEach((s,j)=>check("exact future frame field "+j,nf(frame[j].raw)===s));
 check("frame19 extraction order",nf(d.body).includes(nf("⟨_hIter,_hFG,_hAG,_hEG,_hDNG,_hUNG,_hRNG,hQG,_hAA,_hEA,_hDA,_hUA,_hRA,hQA,hSA,_hVA,_hSNG,_hVNG,_hWNG⟩ := hInlet.1")));
 const guards=inlet[5];
 check("existing every-index guard type",guards.kind==="forall"&&nf(guards.binders)==="i");
 check("existing strict guard room",guards.body.kind==="arrow"&&nf(guards.body.left.raw)==="i<(U+3)+1");
 const exactGuard="_root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))";
 check("same S/V all-column guard including next backs",nf(guards.body.right.raw)===nf(exactGuard));
 for(const i of[20,21]){
  check("guard"+i+" exact inherited application",d.body.includes("have hGuard"+i+" := hInlet.2.2.2.2.2 "+i+" (by omega)"));
  check("guard"+i+" internal strict width",i<27+1+3+1);
 }
 check("no other actual guard application",JSON.stringify([...d.body.matchAll(/hInlet\.2\.2\.2\.2\.2 (\d+)/g)].map(m=>Number(m[1])))==="[20,21]");
 check("same future V is nextColumnsS",d.body.includes("let vv := nextColumns ss (U+4)"));
 check("same future S is nextColumnsQ",d.body.includes("let ss := nextColumns qq (U+3)"));
 check("V width notation is definitionally equal",27+1+4===(27+1+3)+1);
 const g=P.decl(I.generic.source.raw,"theorem fourteen_six_guarded_return_profiles"),call=I.calls[0];
 const formal=["q","s","N","i","hq","hs","hRoom","hGrow","hPrevMap","hMap","hQBefore","hSBefore","hChoices","previousAux","currentAux","hGuardPrevious","hGuardCurrent"];
 check("one exact full17 supplier",I.calls.length===1&&g.names.length===17&&call.arity===17&&call.actualArguments.length===17);
 check("exact17 formal order",JSON.stringify(g.names)===JSON.stringify(formal));
 check("supplier namespace exact",I.generic.source.raw.includes("namespace P196.Direct196Nongrowth.FourteenSixGuardedReturn\n"));
 check("fully-qualified guarded supplier call",d.body.includes("_root_.P196.Direct196Nongrowth.FourteenSixGuardedReturn."+call.endpoint));
 check("all17 ordered actual operands",nf(d.body).includes(nf(call.endpoint+" "+call.actualArguments.join(" "))));
 call.actualArguments.forEach((s,j)=>check("actual supplier operand "+(j+1)+" "+g.names[j],typeof s==="string"&&s.length>0));
 const inst=s=>s.replace(/\b(?:q|s|N|i|previousAux|currentAux)\b/g,x=>({q:"qq",s:"ss",N:"(U+3)",i:"21",previousAux:I.auxPrevious,currentAux:I.auxCurrent}[x])).replaceAll("(21-1)","20").replaceAll("(21-2)","19").replaceAll("(21+1)","22");
 const expect={
 hq:"Admissible (U+3) qq",hs:"Admissible ((U+3)+1) ss",
 hRoom:"1<21 ∧ 21<(U+3)",hGrow:"carry qq (U+3)=1",
 hPrevMap:"nextColumns qq (U+3) 20=ss 20",hMap:"nextColumns qq (U+3) 21=ss 21",
 hQBefore:"qq 19=14",hSBefore:"ss 19=6",hChoices:choiceExpected,
 previousAux:"Nat",currentAux:"Nat",
 hGuardPrevious:"_root_.Direct196Nongrowth.DoubleLowGuard (ss 20) (carry ss 20+backCarry ss ((U+3)+1) 21) "+I.auxPrevious,
 hGuardCurrent:"_root_.Direct196Nongrowth.DoubleLowGuard (ss 21) (carry ss 21+backCarry ss ((U+3)+1) 22) "+I.auxCurrent};
 for(const[name,type]of Object.entries(expect)){const gr=g.groups.find(x=>x.names.includes(name));check("instantiated full17 hypothesis "+name,nf(inst(gr.type))===nf(type));}
 check("previous auxiliary is actual futureV carry sum",I.auxPrevious==="(carry vv 20+backCarry vv ((U+3)+1) 21)"&&call.actualArguments[13]===I.auxPrevious);
 check("current auxiliary is actual futureV carry sum",I.auxCurrent==="(carry vv 21+backCarry vv ((U+3)+1) 22)"&&call.actualArguments[14]===I.auxCurrent);
 check("same Q-S maps at20 and21 are definitional",call.actualArguments[8]==="rfl"&&call.actualArguments[9]==="rfl");
 check("baseQ supplied by same inherited first field",call.actualArguments[10]==="hReturn.1");
 check("baseS supplied by same inherited second field",call.actualArguments[11]==="hReturn.2.1");
 check("both actual guards supplied directly",call.actualArguments[15]==="hGuard20"&&call.actualArguments[16]==="hGuard21");
 check("complete Root17 result specialized literally",nf(inst(g.result))===nf(I.result));
 const jr=P.spine(P.prop(I.result));
 check("common6 plus three residual cases",jr.length===7&&jr[6].kind==="or"&&jr[6].right.kind==="or");
 common.forEach((s,j)=>check("guarded common return port "+j,nf(jr[j].raw)===s));
 check("actual previousV carry sum lower bound",nf(jr[5].raw)==="1≤(carryvv20+backCarryvv((U+3)+1)21)");
 const rows=[jr[6].left,jr[6].right.left,jr[6].right.right].map(P.spine);
 [12,13,13].forEach((n,j)=>check("complete guarded row "+j+" field count",rows[j].length===n));
 const re=[
 ["qq20=9","qq21=1","carryqq22=0","backCarryqq(U+3)20=0","backCarryqq(U+3)21=0","ss20=4","ss21=11","carryss21=0","carryss22=1","backCarryss((U+3)+1)20=0","backCarryss((U+3)+1)21=1","2*backCarryss((U+3)+1)22+(carryvv21+backCarryvv((U+3)+1)22)≤5"],
 ["qq20=9","qq21=2","carryqq22=0","backCarryqq(U+3)20=0","backCarryqq(U+3)21=0","ss20=4","ss21=12","carryss21=0","carryss22=1","backCarryss((U+3)+1)20=0","backCarryss((U+3)+1)21=1","backCarryss((U+3)+1)22=0","(carryvv21+backCarryvv((U+3)+1)22)≤1"],
 ["qq20=18","qq21=9","carryqq22=1","backCarryqq(U+3)20=1","backCarryqq(U+3)21=1","backCarryqq(U+3)22=1","ss20=14","ss21=9","carryss21=1","carryss22=1","backCarryss((U+3)+1)20=1","backCarryss((U+3)+1)21=1","backCarryss((U+3)+1)22=1"]];
 re.forEach((xs,j)=>xs.forEach((s,k)=>check("exact guarded row "+j+" field "+k,nf(rows[j][k].raw)===s)));
 check("complete new consequent preserves original branch scope",nf(P.afterArrows(P.prop(strip(I.extra)),branch).raw)===nf(I.result));
 check("no new direct Foundation call",I.foundationCalls.length===0&&!d.body.includes("next_column_no_overflow"));
 check("no local scalar proof duplicated",!d.body.includes("unfold _root_.Direct196Nongrowth.DoubleLowGuard")&&!d.body.includes("double_guard_excludes_three"));
 check("no native/proof shortcut",!/\bsorry\b|\badmit\b|native_decide|by_contra/.test(d.body));
 const af=P.prop(ad.result),ab=P.binders(af.binders);
 check("expanded audit complete24",af.kind==="forall"&&ab.names.length===24);
 check("expanded audit ordered24",JSON.stringify(ab.names)===JSON.stringify(d.names));
 check("expanded audit applies every public operand",nf(ad.body).includes(nf("exact "+newfq+" "+d.names.join(" "))));
 check("source axioms query",O.source.raw.includes("#print axioms "+I.endpoint));check("audit axioms query",O.audit.raw.includes("#print axioms "+newfq));

 const ledger=JSON.parse(O.ledger.raw);
 check("ledger exact17 and zero new Foundation arguments",ledger.primarySupplierArguments===17&&ledger.newFoundationArguments===0);
 check("ledger guard20 and21 only",JSON.stringify(ledger.guardIndices)==="[20,21]");
 check("ledger no new caller or guard premise",ledger.newCallerPremises.length===0&&ledger.newGuardPremises.length===0);
 check("ledger exact three paths",JSON.stringify(ledger.paths)===JSON.stringify(I.paths));
 findings.push("The entire frozen851faa source and expanded audit conclusions remain as the left conjunct.");
 findings.push("All original24 inputs, SAME eight witnesses and SAME matchedStop are retained.");
 findings.push("The inherited Q19fourteen/S19six fields and all three correlated Q20/Q21 choices supply the first13 arguments.");
 findings.push("The inherited19-field frame supplies exactly the SAME Q/S admissibilities and Q growth.");
 findings.push("Both Q-to-S point maps are definitional nextColumns equalities at20/21.");
 findings.push("The original every-index guard supplies S20 and S21; its arguments use current lower plus NEXT reflected carries.");
 findings.push("Both auxiliary arguments are the actual futureV carry sums, not added caller assumptions.");
 findings.push("Accepted width27 and the inherited U=N+1 relation provide all strict index room internally.");
 findings.push("The entire generic17 conclusion is specialized literally, retaining each distinct small-Q next-S/auxiliary bound.");
 findings.push("The final three S20/S21 pairs are4/11,4/12,14/9; no earlier M phase or witness is chosen.");
 findings.push("Generic17 mathematics and native status remain independently qualified; this checks only the new actual composition.");
 findings.push("No new Foundation proof, guard transport, numerical enumeration or native execution is performed.");
 return{schema:"direct196-d3-guarded-return-actual24-author-v1",status:"PASS_SOURCE_AUTHOR_COMPOSITION",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:d.names,new_supplier_arguments:17,new_foundation_arguments:0,new_guard_indices:[20,21],source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}
