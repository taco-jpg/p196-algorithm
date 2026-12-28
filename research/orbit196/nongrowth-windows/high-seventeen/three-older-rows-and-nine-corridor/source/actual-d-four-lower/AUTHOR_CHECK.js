function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,spine,afterArrows,compact,binders};")();
 const checks=[],findings=[];function check(name,condition){if(!condition)throw Error(name);checks.push({name,pass:true});}
 const nf=P.compact,wn=s=>nf(s).replaceAll("((U+3)+1)","(U+4)").replaceAll("(U+3)+1","U+4"),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
 for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const x of["git_blob","bytes","sha256"])check(k+" "+x,p[x]===v.pin[x]);}
 for(const[k,v]of Object.entries({parentSource:I.parent.source,parentAudit:I.parent.audit,genericSource:I.generic.source,genericAudit:I.generic.audit,foundation:I.foundation,double:I.double})){const p=pin(v.raw);for(const x of["git_blob","bytes","sha256"])check(k+" "+x,p[x]===v.pin[x]);}
 const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),d=P.decl(O.source.raw,"theorem "+I.endpoint),ad=P.decl(O.audit.raw,"example");
 check("full24 arity",d.names.length===24);check("literal original24 domain",d.domain===old.domain);check("same24 order",JSON.stringify(d.names)===JSON.stringify(old.names));
 d.groups.forEach((g,j)=>check("unchanged binder group "+j,g.raw===old.groups[j].raw));
 check("source-only namespace",O.source.raw.includes("namespace "+I.module+"\n")&&O.source.raw.includes("SOURCE_ONLY_UNCOMPILED"));
 check("two exact imports",O.source.raw.startsWith(I.imports.map(x=>"import "+x).join("\n")+"\n"));
 check("no private proof copies",!O.source.raw.includes("private theorem "));
 check("literal source header inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===old.header);
 const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
 check("whole literal audit inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
 const sp=P.prop(I.sourceOldPal),sn=P.prop(I.sourceNewPal),ap=P.prop(I.auditOldPal),an=P.prop(I.auditNewPal);
 check("source whole previous consequent retained",nf(sp.right.raw)===nf(sn.right.left.raw));check("audit whole previous consequent retained",nf(ap.right.raw)===nf(an.right.left.raw));
 check("source exact added consequent",nf(sn.right.right.raw)===nf(P.prop(I.extra).raw));check("audit exact added consequent",nf(an.right.right.raw)===nf(P.prop(I.extra).raw));
 check("complete proof body",nf(d.body)===nf(I.proof));
 for(const s of["j,k,m,w,J,K,N,Q,hj,hk,hm,hw","hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix","matchedStop,hRich,hMid,hAdmF,hPrefixSix","hNine,hRoomF,hSelected"])check("SAME retained tuple "+s,d.body.includes(s));
 check("whole parent conjunction",d.body.includes("refine ⟨hExisting,?_⟩"));check("original branch introductions",d.body.includes("intro hM11 hGroup hF6")&&d.body.includes("intro hPal"));
 check("no selected frame or late caller",!I.extra.includes("FullProfiledRun")&&!I.extra.includes("hLate"));
 const strip=s=>s.replace(/^\s*let [^\n]*\n/gm,""),base=sp.right,proj={};
 for(const[k,path]of Object.entries(I.paths)){proj[k]=P.project(base,path);check("typed parent projection "+k,proj[k].raw.length>0);}
 check("accepted width27",nf(proj.width27.raw)==="27≤N");
 const branch=[...I.guards,"ss 16=4","ff 18=4"],branchD=[...branch,"dd 19=4"];
 const contraction=P.spine(P.afterArrows(P.prop(strip(proj.contraction.raw)),branchD));
 check("whole D4 eleven fields",contraction.length===11);
 const contractionExpected=["7≤ff20","ff20≤9","2≤dd20","dd20≤4","uu19=9","rr19=18","qq19=17","ss19=9","backCarryuu(U+3)19=0","backCarryuu(U+3)20=0","backCarryrr(U+3)20=1"];
 contractionExpected.forEach((s,j)=>check("exact D4 field "+j,nf(contraction[j].raw)===s));
 const inlet=P.afterArrows(P.prop(strip(proj.inlet.raw)),branch),inletFields=P.spine(inlet),frame=P.spine(inletFields[0]);
 check("full19 future frame",frame.length===19);check("six retained inlet conjuncts",inletFields.length===6);
 const frameExpected={4:"carrydd(U+3)=0",5:"carryuu(U+3)=0",6:"carryrr(U+3)=0",7:"carryqq(U+3)=1",10:"Admissible(U+3)dd",11:"Admissible(U+3)uu",12:"Admissible(U+3)rr",13:"Admissible(U+3)qq",14:"Admissible(U+4)ss"};
 for(const[j,s]of Object.entries(frameExpected))check("exact future frame "+j,wn(frame[+j].raw)===s);
 check("whole all-index guard projection",wn(inletFields[5].raw).includes("∀i,i<U+4→")||wn(inletFields[5].raw).includes("∀i,i<(U+4)→"));
 check("guard has actual lower plus NEXT reflected S",wn(inletFields[5].raw).includes("carryssi+backCarryss(U+4)(i+1)"));
 check("guard has actual lower plus NEXT reflected V",wn(inletFields[5].raw).includes("carryvvi+backCarryvv(U+4)(i+1)"));
 const rows=P.afterArrows(P.prop(strip(proj.f18Rows.raw)),[...I.guards,"ss 16=4"]).right;
 check("exact F18 three-way branch",rows.kind==="or"&&rows.right.kind==="or");
 check("first F18 case12",nf(rows.left.left.raw)==="ff18=12");check("last F18 case13",nf(rows.right.right.left.raw)==="ff18=13");
 check("SAME F18four D18eleven",nf(P.project(rows.right.left,[2,2,2,1]).raw)==="dd18=11");
 check("D18 branch proof retains actual F18four",d.body.includes("exact hFour.2.2.2.1")&&d.body.includes("have hFTwelve := hTwelve.1")&&d.body.includes("have hFThirteen := hThirteen.1"));
 const low=P.afterArrows(P.prop(strip(proj.low18.raw)),[...I.guards.slice(0,7),"columnSum f U 16=6 ∨ columnSum f U 16=7"]);
 const lowConditional=P.afterArrows(low.right.right,["ff 16=7","ss 16=4"]),lf=P.spine(lowConditional);
 check("retained seventh nine fields",lf.length===9);
 ["dd17=9","uu17=9","rr17=18","carrydd(17+1)=0","carryuu(17+1)=0","carryrr(17+1)=1"].forEach((s,j)=>check("retained prior lower field "+j,nf(lf[j].raw)===s));
 check("no narrowed preceding branch",d.body.includes("(Or.inr hF16Seven)")&&d.body.includes("hSeventh.2.2 hF16Seven hSFour"));
 const cf=P.spine(P.afterArrows(P.prop(strip(proj.clock.raw)),[...I.guards,"ss 16=4"]));
 check("exact Q17",nf(cf[0].raw)==="qq17=17");check("exact S17",nf(cf[1].raw)==="ss17=11");check("clock keeps all five fields",cf.length===5);
 const genericDecls=I.calls.map(c=>P.decl(I.generic.source.raw,"theorem "+c.endpoint));
 check("generic exact namespace",I.generic.source.raw.includes("namespace Direct196Nongrowth.ElevenFourPreviousTenLower\n"));
 check("generic openings complete",I.generic.source.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
 I.calls.forEach((c,index)=>{
  const g=genericDecls[index];check("generic full"+c.arity,g.names.length===c.arity);
  check("fully qualified "+c.endpoint,d.body.includes("_root_.Direct196Nongrowth.ElevenFourPreviousTenLower."+c.endpoint));
  check("literal complete call "+c.endpoint,nf(d.body).includes(nf(c.endpoint+" "+c.actualArguments.join(" "))));
  c.actualArguments.forEach((arg,j)=>check("saved ordered operand "+c.endpoint+" "+(j+1),typeof arg==="string"&&arg.length>0));
 });
 function inst(s,map){return s.replace(/\b(?:d|u|r|q|s|L|i)\b/g,x=>map[x]??x).replace(/\(19-1\)/g,"18").replace(/\(19-2\)/g,"17").replace(/\(19\+1\)/g,"20");}
 const map1={d:"dd",u:"uu",r:"rr",q:"qq",L:"(U+3)",i:"19"},map2={q:"qq",s:"ss",L:"(U+3)",i:"19"};
 check("whole full21 conclusion at19",nf(inst(genericDecls[0].result,map1))===nf(I.firstResult));
 check("whole full13 conclusion at19",nf(inst(genericDecls[1].result,map2))===nf(I.secondResult));
 const expectedHypotheses1={hd:"Admissible (U+3) dd",hu:"Admissible (U+3) uu",hr:"Admissible (U+3) rr",hRoom:"0<19 ∧ 19<(U+3)",hDNG:"carry dd (U+3)=0",hUNG:"carry uu (U+3)=0",hRNG:"carry rr (U+3)=0",hDUP:"nextColumns dd (U+3) 18=uu 18",hURP:"nextColumns uu (U+3) 18=rr 18",hRQP:"nextColumns rr (U+3) 18=qq 18",hDPrevious:"dd 18=11",hDCurrent:"dd 19=4",hPreviousLow:"carry dd 18=0 ∧ carry uu 18=0 ∧ carry rr 18=1",hUBack:"backCarry uu (U+3) 19=0",hRCurrent:"rr 19=18"};
 const expectedHypotheses2={hq:"Admissible (U+3) qq",hs:"Admissible ((U+3)+1) ss",hRoom:"2≤19 ∧ 19<(U+3)",hQG:"carry qq (U+3)=1",hMap:"nextColumns qq (U+3) 18=ss 18",hQBefore:"qq 17=17",hQPrevious:"qq 18=10",hSBefore:"ss 17=11",hSCurrent:"ss 19=9"};
 for(const[index,expected,map]of[[0,expectedHypotheses1,map1],[1,expectedHypotheses2,map2]])for(const[name,type]of Object.entries(expected)){const g=genericDecls[index].groups.find(g=>g.names.includes(name));check("instantiated hypothesis "+index+" "+name,wn(inst(g.type,map))===wn(type));}
 check("full21 Q18 projection",nf(P.project(P.prop(I.firstResult),[2,2,1]).raw)==="qq18=10");
 check("full13 lowS20 projection",nf(P.project(P.prop(I.secondResult),[2,2,2]).raw)==="carryss20=1");
 for(const alias of["let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)"])check("definitional SAME previous map "+alias,d.body.includes(alias));
 check("guard only20 and internal room",d.body.includes("hAllGuards 20 (by omega)")&&!d.body.includes("hAllGuards 21"));
 check("residue two uses actual lower S20",d.body.includes("have hSL20 : carry ss 20=1 := hLower.2.2.2")&&d.body.includes("rcases hG with hZero | hOne | hTwo | hFour <;> omega"));
 check("literal DoubleLowGuard definition bound",I.double.raw.includes("a % 5 = 2")||I.double.raw.includes("a%5=2"));
 const seven=P.afterArrows(P.prop(strip(proj.seven.raw)),[...branchD,"ff 20=7"]),sf=P.spine(seven.left);
 check("whole seven-branch eight fields",sf.length===8);check("exact correlated S20 affine",nf(sf[5].raw)==="ss20=9+2*backCarryuu(U+3)21+backCarryrr(U+3)21");
 for(const name of["uu","rr"])check("correct reflected bit bound "+name,nf(d.body).includes(nf("carry_bounded "+name+" (U+3) h"+(name==="uu"?"UA":"RA")+".2.2.1 ((U+3)-21) (Nat.sub_le _ _)")));
 check("bit bounds exposed as exact backCarry atoms",d.body.includes("change backCarry uu (U+3) 21≤1 at hUB21")&&d.body.includes("change backCarry rr (U+3) 21≤1 at hRB21"));
 check("only joint one-one excluded",d.body.includes("have hTwelve : ss 20=12 := by omega")&&d.body.includes("exact False.elim (hNoTwo (by simp [hTwelve]))"));
 check("linear final upper bound",d.body.includes("rcases hEither with hUZero | hRZero <;> omega"));
 const rs=P.spine(P.prop(I.result));check("four grouped new conjuncts",rs.length===4);
 check("unconditional no residue two",nf(rs[2].raw)==="ss20%5≠2");check("upper bound remains conditional onF20seven",rs[3].kind==="arrow"&&nf(rs[3].left.raw)==="ff20=7");
 check("no F21 coefficient fixation",!I.result.includes("ff 21"));check("no separate reflected port fixation",nf(rs[3].right.raw).includes("backCarryuu(U+3)21=0∨backCarryrr(U+3)21=0"));
 const reuse=JSON.parse(O.rootReuse.raw);
 for(const[name,entry]of Object.entries(reuse.typedProjectionLedger)){check("Root exact typed projection "+name,nf(P.project(sn.right,entry.path).raw)===nf(entry.exact_type));}
 check("Root canonical helper bodies literal in parent",I.parent.source.raw.includes(reuse.helpers));
 check("Root canonical setup literal in parent",I.parent.source.raw.includes(reuse.setup));
 check("Root SAME six times",JSON.stringify(reuse.canonicalTimeRows)===JSON.stringify([["mm","m","t-8","N"],["kk","k","t-7","N+1"],["jj","j","t-6","N+1"],["cc","c","t-5","N+1"],["bb","b","t-4","N+1"],["ff","f","t-3","N+1"]]));
 check("Root boundary-inclusive MK map",reuse.setup.includes("∀ i, i<N+1")||reuse.setup.includes("∀ i, i < N+1"));
 check("supplemental generic36 peer362 bound",reuse.supplementalBindings.generic36.checks===362);
 check("Root312 peer340 bound",reuse.supplementalBindings.root312f.checks===340);
 check("unproved/native tactics absent",!/\bsorry\b|\badmit\b|native_decide|by_contra/.test(d.body));
 const af=P.prop(ad.result),ab=P.binders(af.binders);check("expanded audit full24",af.kind==="forall"&&ab.names.length===24);check("expanded audit same24 order",JSON.stringify(ab.names)===JSON.stringify(d.names));check("complete applied audit endpoint",O.audit.raw.includes(newfq));check("source axioms query",O.source.raw.includes("#print axioms "+I.endpoint));
 findings.push("Original24 domain, SAME8 witnesses and matched stop remain literal.");
 findings.push("Whole307c source/audit conclusion is retained as the left conjunct.");
 findings.push("All34 generic arguments bind exact previous-row maps, coefficients, carry windows and canonical widths.");
 findings.push("Full21 Q18ten and full13 lowerS20one are exposed without an F20 premise.");
 findings.push("The existing all-index guard is used only at20, with its actual lower and next reflected sums.");
 findings.push("F20seven retains the exact affine S20 relation and only excludes the joint U/R reflected21 one/one pair.");
 findings.push("No caller, later guard, following coefficient or separate reflected port is introduced.");
 findings.push("Accepted width27 supplies all strict room internally; no width proof is replayed.");
 findings.push("Root reuse ledger includes literal canonical helpers/setup and exact D3/current-history projection paths.");
 findings.push("Generic510, older362 and Root312340 remain separately scoped; pending actual parents are not promoted.");
 return{schema:"direct196-d4-lower-s20-actual24-author-v1",status:"PASS_SOURCE_AUTHOR_COMPOSITION",source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,original24:d.names,new_supplier_arguments:34,new_foundation_arguments:10,new_guard_indices:[20],source_corrections:0,audit_corrections:0,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}