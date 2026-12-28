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
 const general=P.afterArrows(P.prop(strip(projections.general.raw)),branch),gf=P.spine(general),profile=P.spine(gf[0]);
 check("general D3 three grouped fields",gf.length===3);check("complete general23 fields",profile.length===23);
 const ge=["uu18=2","uu19=8","rr18=4","rr19=16+backCarryuu(U+3)20","qq18=10","qq19=12+2*backCarryuu(U+3)20+backCarryrr(U+3)20","ss19=4+2*backCarryuu(U+3)20+backCarryrr(U+3)20","4≤ss19","ss19≤7","backCarryuu(U+3)20≤1","backCarryrr(U+3)20≤1","carrydd19=1","carrydd20=0","backCarrydd(U+3)19=0","carryuu19=0","carryuu20=0","backCarryuu(U+3)19=0","carryrr19=0","carryrr20=1","backCarryrr(U+3)19=1","carryqq19=1","carryqq20=1","backCarryqq(U+3)19=1"];
 ge.forEach((s,j)=>check("exact general D3 field "+j,nf(profile[j].raw)===s));
 check("general full23 extraction order",nf(d.body).includes(nf("⟨_hU18,_hU19,_hR18,_hR19,_hQ18,hQ19Eq,hS19Eq,_hS19Lo,_hS19Hi,_hUB20Bound,_hRB20Bound,_hDL19,_hDL20,_hDB19,_hUL19,_hUL20,_hUB19,_hRL19,hRL20,_hRB19,_hQL19,_hQL20,_hQB19⟩ := hGeneral.1")));
 const next=P.spine(P.afterArrows(P.prop(strip(projections.nextBound.raw)),branch));
 check("inherited nextBound grouped3",next.length===3);
 const ports=P.spine(P.afterArrows(next[2],["dd 20=17"]));
 const pe=["backCarrydd(U+3)21=0","uu20=14","carrydd21=1","carryuu21=1","backCarryuu(U+3)20=1","backCarryrr(U+3)20=0","rr20=8+backCarryuu(U+3)21","carryrr21=backCarryuu(U+3)21","backCarryuu(U+3)21+backCarryrr(U+3)21≤1","8≤rr20","rr20≤9"];
 check("exact next eleven-port count",ports.length===11);pe.forEach((s,j)=>check("exact D20seventeen port "+j,nf(ports[j].raw)===s));
 check("conditional11 extraction order",nf(d.body).includes(nf("⟨_hDB21,_hU20,_hDL21,_hUL21,hUB20,hRB20,hR20,hRL21,_hBackSum,_hR20Lo,_hR20Hi⟩ := hNext.2.2 hDSeventeen")));
 const inlet=P.spine(P.afterArrows(P.prop(strip(projections.inlet.raw)),branch.slice(0,-1))),frame=P.spine(inlet[0]);
 check("inherited six inlet groups",inlet.length===6);check("inherited nineteen future fields",frame.length===19);
 const fe=["iterPairsffU7=((U+3)+1,ss)","carryffU=1","carryaa(U+1)=1","carryee(U+2)=1","carrydd(U+3)=0","carryuu(U+3)=0","carryrr(U+3)=0","carryqq(U+3)=1","Admissible(U+1)aa","Admissible(U+2)ee","Admissible(U+3)dd","Admissible(U+3)uu","Admissible(U+3)rr","Admissible(U+3)qq","Admissible((U+3)+1)ss","Admissible((U+3)+1)vv","carryss((U+3)+1)=0","carryvv((U+3)+1)=0","carry(nextColumnsvv((U+3)+1))((U+3)+1)=0"];
 fe.forEach((s,j)=>check("exact future field "+j,nf(frame[j].raw)===s));
 check("frame names in actual order",nf(d.body).includes(nf("⟨_hIter,_hFG,_hAG,_hEG,_hDNG,_hUNG,hRNG,hQG,_hAA,_hEA,_hDA,_hUA,hRA,hQA,hSA,_hVA,_hSNG,_hVNG,_hWNG⟩ := hInlet.1")));
 check("same all-column guard retained",nf(inlet[5].raw).includes("∀i,i<(U+3)+1→"));
 check("guard retains NEXT reflectedS",nf(inlet[5].raw).includes("carryssi+backCarryss((U+3)+1)(i+1)"));
 check("guard retains NEXT reflectedV",nf(inlet[5].raw).includes("carryvvi+backCarryvv((U+3)+1)(i+1)"));
 const corridor=P.afterArrows(P.prop(strip(projections.corridor.raw)),[...branch,"dd 20=17"]),cf=P.spine(corridor);
 check("raw corridor grouped5",cf.length===5);check("raw corridor disjunction3",cf[4].kind==="or"&&cf[4].right.kind==="or");
 const crows=[cf[4].left,cf[4].right.left,cf[4].right.right].map(P.spine);
 crows.forEach((xs,j)=>check("raw corridor eight ports "+j,xs.length===8));
 const ce=[
 ["backCarryuu(U+3)21=1","backCarryuu(U+3)22=1","rr21=0","carryrr21=1","carryrr22=0","backCarryrr(U+3)21=0","qq21=1+backCarryrr(U+3)22","qq21=1∨qq21=2"],
 ["backCarryuu(U+3)21=0","backCarryuu(U+3)22=0","rr21=9","carryrr21=0","carryrr22=0","backCarryrr(U+3)21=0","backCarryrr(U+3)22=0","qq21=18"],
 ["backCarryuu(U+3)21=0","backCarryuu(U+3)22=0","rr21=9","carryrr21=0","carryrr22=0","backCarryrr(U+3)21=1","backCarryrr(U+3)22=1","qq21=9"]];
 ce.forEach((xs,j)=>xs.forEach((s,k)=>check("raw corridor case "+j+" field "+k,nf(crows[j][k].raw)===s)));
 check("all three raw rows consumed separately",d.body.includes("rcases hCases with hOne | hZero | hNine"));
 check("free raw R-next bit is not fixed",!d.body.includes("backCarry rr (U+3) 22="));
 const fg=P.decl(I.foundation.raw,"theorem next_column_no_overflow"),fc=I.foundationCalls[0];
 check("Foundation exact6 signature",fg.names.length===6&&fc.arity===6&&fc.actualArguments.length===6);
 check("all6 Foundation operands",nf(d.body).includes(nf(fc.endpoint+" "+fc.actualArguments.join(" "))));
 fc.actualArguments.forEach((s,j)=>check("Foundation operand "+(j+1)+" "+fg.names[j],typeof s==="string"&&s.length>0));
 check("Foundation original non-overflow formula",nf(fg.result)==="nextColumnsqLi+10*(carryq(i+1)+carryq(L-i))=2*qi+carryqi+carryq(L-1-i)");
 check("literal backCarry definition",I.foundation.raw.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"));
 check("exact Nat reflected-index normalization",d.body.includes("have hRIndex : U+3-1-20=U+3-(20+1) := by omega")&&d.body.includes("rw [hRIndex] at hREq"));
 check("exact normalized SAME R20 equation",nf(d.body).includes(nf("change qq 20 + 10*(carry rr 21+backCarry rr (U+3) 20) = 2*rr 20+carry rr 20+backCarry rr (U+3) 21 at hREq")));
 check("map Q20 is definitionally SAME R output",d.body.includes("let qq := nextColumns rr (U+3)"));
 check("exact derived affineQ20 equation",nf(d.body).includes(nf("have hQ20Eq : qq 20+10*backCarry uu (U+3) 21 = 17+2*backCarry uu (U+3) 21+backCarry rr (U+3) 21 := by omega")));
 const norms=o=>Object.fromEntries(Object.entries(o).filter(([k,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
 function affine(label,terms,target){const a={};for(const[c,row]of terms)for(const[k,v]of Object.entries(row))a[k]=(a[k]??0)+c*v;check("unbounded affine "+label,JSON.stringify(norms(a))===JSON.stringify(norms(target)));}
 affine("Q19fourteen",[[1,{p:1,u:-2,v:-1,c:-12}],[2,{u:1,c:-1}],[1,{v:1}]],{p:1,c:-14});
 affine("S19six",[[1,{p:1,u:-2,v:-1,c:-4}],[2,{u:1,c:-1}],[1,{v:1}]],{p:1,c:-6});
 const balance={q:1,l:10,b:10,r:-2,a:-1,t:-1},rvalue={r:1,u:-1,c:-8},rnextlow={l:1,u:-1},rback={b:1},rlow={a:1,c:-1},qaff={q:1,u:8,t:-1,c:-17};
 affine("R20 balance to Q20 affine",[[1,balance],[2,rvalue],[-10,rnextlow],[-10,rback],[1,rlow]],qaff);
 affine("Uone Rbackzero gives Q20nine",[[1,qaff],[-8,{u:1,c:-1}],[1,{t:1}]],{q:1,c:-9});
 affine("Uzero Rbackzero gives Q20seventeen",[[1,qaff],[-8,{u:1}],[1,{t:1}]],{q:1,c:-17});
 affine("Uzero Rbackone gives Q20eighteen",[[1,qaff],[-8,{u:1}],[1,{t:1,c:-1}]],{q:1,c:-18});
 check("new Q19 equation proved from retained inputs",d.body.includes("have hQ19 : qq 19=14 := by omega"));
 check("new S19 equation proved from retained inputs",d.body.includes("have hS19 : ss 19=6 := by omega"));
 check("new exact correlated choices type",nf(d.body).includes(nf("(qq 20=9 ∧ (qq 21=1 ∨ qq 21=2)) ∨ (qq 20=17 ∧ qq 21=18) ∨ (qq 20=18 ∧ qq 21=9)")));
 for(const line of["exact Or.inl ⟨by omega,hQ21⟩","exact Or.inr (Or.inl ⟨by omega,hQ21⟩)","exact Or.inr (Or.inr ⟨by omega,hQ21⟩)"])check("correlated choice construction "+line,d.body.includes(line));
 const g=P.decl(I.generic.source.raw,"theorem fourteen_six_growing_return_profiles"),call=I.calls[0];
 check("one exact full13 supplier",I.calls.length===1&&g.names.length===13&&call.arity===13&&call.actualArguments.length===13);
 check("supplier namespace exact",I.generic.source.raw.includes("namespace P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles\n"));
 check("fully qualified root13 call",d.body.includes("_root_.P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles."+call.endpoint));
 check("all13 ordered supplier operands",nf(d.body).includes(nf(call.endpoint+" "+call.actualArguments.join(" "))));
 call.actualArguments.forEach((s,j)=>check("supplier operand "+(j+1)+" "+g.names[j],typeof s==="string"&&s.length>0));
 const expectedNames=["q","s","N","i","hq","hs","hRoom","hGrow","hPrevMap","hMap","hQBefore","hSBefore","hChoices"];
 check("exact13 formal order",JSON.stringify(g.names)===JSON.stringify(expectedNames));
 const inst=s=>s.replace(/\b(?:q|s|N|i)\b/g,x=>({q:"qq",s:"ss",N:"(U+3)",i:"21"}[x])).replaceAll("(21-1)","20").replaceAll("(21-2)","19").replaceAll("(21+1)","22");
 const expected={
 hq:"Admissible (U+3) qq",hs:"Admissible ((U+3)+1) ss",hRoom:"1<21 ∧ 21<(U+3)",hGrow:"carry qq (U+3)=1",
 hPrevMap:"nextColumns qq (U+3) 20=ss 20",hMap:"nextColumns qq (U+3) 21=ss 21",
 hQBefore:"qq 19=14",hSBefore:"ss 19=6",
 hChoices:"(qq 20=9 ∧ (qq 21=1 ∨ qq 21=2)) ∨ (qq 20=17 ∧ qq 21=18) ∨ (qq 20=18 ∧ qq 21=9)"};
 for(const[name,type]of Object.entries(expected)){const group=g.groups.find(x=>x.names.includes(name));check("instantiated full13 hypothesis "+name,nf(inst(group.type))===nf(type));}
 check("same Q-to-S map at20 and21",d.body.includes("let ss := nextColumns qq (U+3)")&&call.actualArguments[8]==="rfl"&&call.actualArguments[9]==="rfl");
 check("no imported carry hypothesis added",g.names.length===13&&!g.names.includes("hQLow")&&!g.names.includes("hQBack"));
 check("strict internal room at21",21<27+1+3&&1<21);
 check("whole generic13 result specialized literally",nf(inst(g.result))===nf(I.supplierResult));
 const result=P.spine(P.prop(I.result));
 check("two inlet equalities plus complete five-common/cases result",result.length===8);
 check("new Q19fourteen exposed",nf(result[0].raw)==="qq19=14");check("new S19six exposed",nf(result[1].raw)==="ss19=6");
 check("whole supplier result is the exact right conjunct",nf(P.project(P.prop(I.result),[2,2]).raw)===nf(I.supplierResult));
 const gr=P.spine(P.prop(I.supplierResult));
 check("generic common5 plus three-case result",gr.length===6&&gr[5].kind==="or"&&gr[5].right.kind==="or");
 ["carryqq20=1","carryqq21=1","backCarryqq(U+3)19=1","carryss20=0","backCarryss((U+3)+1)19=0"].forEach((s,j)=>check("exact common growing port "+j,nf(gr[j].raw)===s));
 const rows=[gr[5].left,gr[5].right.left,gr[5].right.right].map(P.spine);
 rows.forEach((xs,j)=>check("complete eleven-field growing row "+j,xs.length===11));
 const rowExpected=[
 ["qq20=9","qq21=1∨qq21=2","carryqq22=0","backCarryqq(U+3)20=0","backCarryqq(U+3)21=0","ss20=4","ss21=qq21+10","carryss21=0","carryss22=1","backCarryss((U+3)+1)20=0","backCarryss((U+3)+1)21=1"],
 ["qq20=17","qq21=18","carryqq22=1","backCarryqq(U+3)20=1","backCarryqq(U+3)21=1","ss20=13","ss21=17","carryss21=1","carryss22=1","backCarryss((U+3)+1)20=1","backCarryss((U+3)+1)21=1"],
 ["qq20=18","qq21=9","carryqq22=1","backCarryqq(U+3)20=1","backCarryqq(U+3)21=backCarryqq(U+3)22","ss20=14","ss21=8+backCarryqq(U+3)21","carryss21=1","carryss22=backCarryqq(U+3)21","backCarryss((U+3)+1)20=1"]];
 rowExpected.forEach((xs,j)=>xs.forEach((s,k)=>check("exact growing row "+j+" field "+k,nf(rows[j][k].raw)===s)));
 const nested=rows[2][10];check("last row keeps both reflected alternatives",nested.kind==="or");
 const nr=[P.spine(nested.left),P.spine(nested.right)];nr.forEach((xs,j)=>check("complete five-field last subrow "+j,xs.length===5));
 check("zero reflected phase yields S21eight",nf(nr[0][0].raw)==="backCarryqq(U+3)21=0"&&nf(nr[0][2].raw)==="ss21=8");
 check("one reflected phase yields S21nine",nf(nr[1][0].raw)==="backCarryqq(U+3)21=1"&&nf(nr[1][2].raw)==="ss21=9");
 check("one reflected phase retains free final S port",nf(nr[1][4].raw)==="backCarryss((U+3)+1)21=backCarryss((U+3)+1)22");
 check("complete added implication result",nf(P.afterArrows(P.prop(strip(I.extra)),[...branch,"dd 20=17"]).raw)===nf(I.result));
 check("no new guard consumed",!d.body.includes("hAllGuards")&&!d.body.includes("DoubleLowGuard"));
 check("no guard filter folded into this source",!I.result.includes("% 5")&&!I.result.includes("ss 20≠13")&&!I.result.includes("ss 21≠8"));
 check("exact two inlet equalities supplied before full13",d.body.includes("refine ⟨hQ19,hS19,?_⟩"));
 check("no private proof or native shortcuts",!/\bsorry\b|\badmit\b|native_decide|by_contra/.test(d.body));
 const af=P.prop(ad.result),ab=P.binders(af.binders);
 check("expanded audit complete24",af.kind==="forall"&&ab.names.length===24);
 check("expanded audit ordered24",JSON.stringify(ab.names)===JSON.stringify(d.names));
 check("expanded audit applies every public operand",nf(ad.body).includes(nf("exact "+newfq+" "+d.names.join(" "))));
 check("source axioms query",O.source.raw.includes("#print axioms "+I.endpoint));check("audit axioms query",O.audit.raw.includes("#print axioms "+newfq));
 const ledger=JSON.parse(O.ledger.raw);
 check("ledger exact13 plus6 counts",ledger.primarySupplierArguments===13&&ledger.newFoundationArguments===6);
 check("ledger no new guard or caller",ledger.guardIndices.length===0&&ledger.newCallerPremises.length===0&&ledger.newGuardPremises.length===0);
 check("ledger exact five paths",JSON.stringify(ledger.paths)===JSON.stringify(I.paths));
 findings.push("The complete original24 domain and SAME witnesses/stop are retained from frozen8d03.");
 findings.push("Whole parent source and expanded audit conclusions pass exact inverses.");
 findings.push("General D3full23 and D20seventeen full11 supply Q19fourteen/S19six internally.");
 findings.push("One exact Foundation non-overflow call at R20 supplies the same Q20 balance; all six operands are checked.");
 findings.push("Six unbounded affine identities verify both base values and all three Q20 correlations.");
 findings.push("All raw corridor alternatives remain; Uback21one retains both Q21one/two and the free Rback22 dependence.");
 findings.push("The complete Root13 contract is applied to SAME Q/S, maps20/21, original growth and internal room.");
 findings.push("The entire growing-return result, including both last reflected alternatives, is appended without pruning.");
 findings.push("No guard is consumed; the pending Root17 filter is a separate source.");
 findings.push("Inherited S/V/W clocks and every-index guard retain their exact widths and NEXT reflected carries.");
 findings.push("The auxiliary future V is the actual nextColumns of S; it is not identified with any earlier M witness.");
 findings.push("Root13 source author194 and its pending independent/native status remain separately qualified.");
 return{schema:"direct196-d3-growing-return-actual24-author-v1",status:"PASS_SOURCE_AUTHOR_COMPOSITION",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:d.names,new_supplier_arguments:13,new_foundation_arguments:6,new_guard_indices:[],new_unbounded_affine_identities:6,source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}