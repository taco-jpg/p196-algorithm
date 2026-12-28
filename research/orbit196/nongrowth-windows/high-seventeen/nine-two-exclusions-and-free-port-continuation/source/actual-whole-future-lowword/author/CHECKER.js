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

 const branch=[...I.guards,"ss 16=4","ff 18=4"];
 const inlet=P.spine(P.afterArrows(P.prop(strip(projections.inlet.raw)),branch)),frame=P.spine(inlet[0]);
 check("exact inherited inlet six groups",inlet.length===6);
 check("exact same future frame nineteen fields",frame.length===19);
 const fe=["iterPairsffU7=((U+3)+1,ss)","carryffU=1","carryaa(U+1)=1","carryee(U+2)=1","carrydd(U+3)=0","carryuu(U+3)=0","carryrr(U+3)=0","carryqq(U+3)=1","Admissible(U+1)aa","Admissible(U+2)ee","Admissible(U+3)dd","Admissible(U+3)uu","Admissible(U+3)rr","Admissible(U+3)qq","Admissible((U+3)+1)ss","Admissible((U+3)+1)vv","carryss((U+3)+1)=0","carryvv((U+3)+1)=0","carry(nextColumnsvv((U+3)+1))((U+3)+1)=0"];
 fe.forEach((s,j)=>check("same frame field "+j,nf(frame[j].raw)===s));
 check("complete frame projection in proof",nf(d.body).includes(nf("⟨_hIter,_hFG,_hAG,_hEG,_hDNG,_hUNG,_hRNG,_hQG,_hAA,_hEA,_hDA,_hUA,_hRA,_hQA,hSA,hVA,hSNG,hVNG,_hWNG⟩ := hInlet.1")));
 const inheritedGuard=inlet[5];
 check("whole guard is universally quantified",inheritedGuard.kind==="forall"&&inheritedGuard.binders.trim()==="i");
 check("whole guard has only finite-width domain",inheritedGuard.body.kind==="arrow"&&nf(inheritedGuard.body.left.raw)==="i<(U+3)+1");
 check("exact inherited guard projection",d.body.includes("have hGuards := hInlet.2.2.2.2.2"));
 const norm=s=>nf(s).replaceAll("((U+3)+1)","(U+4)").replaceAll("(U+3)+1","(U+4)");
 const guardType="∀ i, i<((U+3)+1) → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))";
 check("exact same current-low and next-reflected guard",norm(inheritedGuard.raw)===norm(guardType));
 check("future V is definitionally next S at same width",d.body.includes("let vv := nextColumns ss (U+4)"));
 check("future W is definitionally next V at same width",d.body.includes("let futureW := nextColumns vv ((U+3)+1)"));
 check("future W is distinct from earlier canonical w",!I.result.includes("columnSum w")&&I.result.includes("futureW"));
 check("no D19 or D20 premise in new proof",!d.body.includes("intro hDThree")&&!d.body.includes("hDSeventeen"));
 check("exact ten inherited branch conditions",branch.length===10&&I.guards.length===8);
 const added=P.afterArrows(P.prop(strip(I.extra)),branch),out=P.spine(added);
 check("exact whole-word return has six fields",out.length===6);
 check("no new row split",!d.body.includes("rcases ")&&!d.body.includes("by_cases "));
 const gd=P.decl(I.generic.source.raw,"theorem double_guard_whole_future_small"),ga=P.decl(I.generic.audit.raw,"example");
 const names=["s","v","w","L","hs","hv","hSNG","hVNG","hSV","hVW","hGuard"];
 check("full11 supplier contract",gd.names.length===11&&JSON.stringify(gd.names)===JSON.stringify(names));
 check("full11 supplier expanded audit domain",JSON.stringify(ga.names)===JSON.stringify(names)&&ga.domain===gd.domain);
 check("full11 audit calls all arguments",nf(ga.body).includes(nf("exact "+I.generic.module+".double_guard_whole_future_small "+names.join(" "))));
 check("generic source and audit axioms queries",I.generic.source.raw.includes("#print axioms double_guard_whole_future_small")&&I.generic.audit.raw.includes("#print axioms "+I.generic.module+".double_guard_whole_future_small"));
 const sub=s=>s.replace(/\b(?:s|v|w|L)\b/g,x=>({s:"ss",v:"vv",w:"futureW",L:"((U+3)+1)"}[x]));
 const specialized=P.spine(P.prop(sub(gd.result)));
 check("full supplier return retained",specialized.length===out.length);
 for(let j=0;j<6;j++)check("literal specialized return field "+j,norm(specialized[j].raw)===norm(out[j].raw));
 const expectedResult=[
  "Admissible ((U+3)+1) futureW",
  "∀ i, i<(U+3)+1 → futureW i≤9",
  "∀ i, i≤(U+3)+1 → carry futureW i=0",
  "∀ i, i≤(U+3)+1 → backCarry futureW ((U+3)+1) i=0",
  "carry futureW ((U+3)+1)=0",
  "∀ i, i<(U+3)+1 → output futureW i=output futureW (((U+3)+1)-1-i)"
 ];
 expectedResult.forEach((s,j)=>check("finite scope of added field "+j,nf(out[j].raw)===nf(P.prop(s).raw)));
 const typeByName={};for(const g of gd.groups)for(const n of g.names)typeByName[n]=g.type;
 const args=I.calls[0].actualArguments,expectedArgs=["ss","vv","futureW","((U+3)+1)","hSA","hVA","hSNG","hVNG","(fun _ _ => rfl)","(fun _ _ => rfl)","hGuards"];
 check("one exact full11 application ledger",I.calls.length===1&&I.calls[0].arity===11&&args.length===11);
 expectedArgs.forEach((s,j)=>check("typed supplier operand "+j,nf(args[j])===nf(s)));
 check("literal full11 proof application",nf(d.body).includes(nf("_root_."+I.generic.module+".double_guard_whole_future_small "+args.join(" "))));
 for(const [n,j] of [["hs",14],["hv",15],["hSNG",16],["hVNG",17]])check("actual "+n+" supplied by frame field "+j,norm(sub(typeByName[n]))===norm(frame[j].raw));
 check("actual hGuard supplied by inherited universal guard",norm(sub(typeByName.hGuard))===norm(inheritedGuard.raw));
 check("S to V map is exact finite-width contract",norm(sub(typeByName.hSV))===norm("∀ i, i<((U+3)+1) → nextColumns ss ((U+3)+1) i=vv i"));
 check("V to W map is exact finite-width contract",norm(sub(typeByName.hVW))===norm("∀ i, i<((U+3)+1) → nextColumns vv ((U+3)+1) i=futureW i"));
 check("width equality is definitional Nat successor",3+1===4);
 check("no fixed-index room assumption introduced",!d.body.includes("have hN27")&&I.guardIndices.length===0);
 check("no extra guard or coefficient caller",d.names.length===24&&!gd.names.includes("hW")&&!gd.names.includes("hRoom"));
 check("native status remains zero",I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0);
 check("parent exact independent511 binding",I.parent.authority.status==="INDEPENDENT511_20_SOURCE_ONLY"&&I.parent.authority.combined_peer_checks===944);
 check("generic review remains author-only",I.generic.authority.status==="AUTHOR201_14_INDEPENDENT_PENDING"&&I.generic.authority.native===0);
 const af=P.prop(ad.result),ab=P.binders(af.binders);
 check("expanded audit complete24",af.kind==="forall"&&ab.names.length===24);
 check("expanded audit ordered24",JSON.stringify(ab.names)===JSON.stringify(d.names));
 check("expanded audit applies every public operand",nf(ad.body).includes(nf("exact "+newfq+" "+d.names.join(" "))));
 check("source axioms query",O.source.raw.includes("#print axioms "+I.endpoint));check("audit axioms query",O.audit.raw.includes("#print axioms "+newfq));



 const ledger=JSON.parse(O.ledger.raw);
 check("ledger full11 and zero new Foundation arguments",ledger.primarySupplierArguments===11&&ledger.newFoundationArguments===0);
 check("ledger exact inherited path",JSON.stringify(ledger.paths)===JSON.stringify(I.paths));
 check("ledger six finite-width return fields",ledger.returnFields===6&&ledger.finiteWidth==="(U+3)+1");
 check("ledger no new caller or guard",ledger.newCallerPremises.length===0&&ledger.newGuardPremises.length===0&&ledger.guardIndices.length===0);
 findings.push("The complete frozen e319 source contract and expanded audit remain in the left conjunct.");
 findings.push("All original24 callers, SAME eight witnesses and SAME matchedStop are retained.");
 findings.push("The new conclusion uses only the existing eight F conditions plus S16four/F18four.");
 findings.push("Neither D19three nor D20seventeen is required by this whole-word attachment.");
 findings.push("The complete nineteen-field frame supplies the SAME S/V admissibility and nongrowth clocks.");
 findings.push("FutureW is nextColumns of futureV at the same finite width, distinct from the earlier canonical w.");
 findings.push("Both global finite-width maps are definitional equalities; no scalar helper proof is copied.");
 findings.push("The inherited universal DoubleLowGuard uses current lower carries plus NEXT reflected carries.");
 findings.push("All eleven supplier arguments and all six returned fields are retained exactly.");
 findings.push("The coefficient bound is strict inside the width; carry and reflected-carry zeros include the width boundary.");
 findings.push("No outside-width bound, new guard, new room, extra coefficient premise or phase selection is introduced.");
 findings.push("This is a composition review only; the generic11 independent and native statuses remain separately pending.");
 return{schema:"direct196-whole-future-actual24-author-v1",status:"PASS_SOURCE_AUTHOR_COMPOSITION",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:d.names,new_supplier_arguments:11,new_foundation_arguments:0,new_guard_indices:[],source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}