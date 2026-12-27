
return function reviewFourNongrowingActual(input){
 const H=new Function(input.hash_program+";return{utf8,sha256,gitBlob};")(),pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const P=new Function(input.parser_program+";return{decl,compact,prop,project,spine,afterArrows,outer,trimComments};")(),base=P.decl;
 P.decl=function(s,marker){const start=s.indexOf(marker);if(start<0)throw Error("absent "+marker);const after=start+marker.length,next=s.slice(after).search(/\n(?=(?:private )?(?:theorem|def|abbrev|instance)\s|#print\b|end\s)/);return base(next<0?s:s.slice(0,after+next),marker);};
 const C=P.compact,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function ok(label,pass,detail){checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error("CHECK FAILED: "+label);}
 function same(label,a,b){ok(label,eq(a,b),{actual:a,expected:b});}
 function sameText(label,a,b){ok(label,a===b,{actual:pin(a),expected:pin(b)});}
 function checkPin(label,s,p){const q=pin(s);ok(label,["bytes","sha256","git_blob"].every(k=>p[k]===undefined||p[k]===q[k]),q);return q;}
 function exactDecl(s,name){const m=new RegExp("^(?:private )?(?:theorem|def|abbrev) "+name+"\\b","m").exec(s);if(!m)throw Error(name);const after=m.index+m[0].length,n=s.slice(after).search(/\n(?=(?:private )?(?:theorem|def|abbrev|instance)\s|#print\b|end\s)/);return s.slice(m.index,n<0?s.length:after+n).trimEnd()+"\n";}
 function listDefinition(s,name){const d=exactDecl(s,name);return d.slice(d.indexOf(":=")+2).trim();}
 const f=input.files,packet=JSON.parse(input.packet_text),ai=JSON.parse(f["AUTHOR_INPUTS.json"]);
 checkPin("genuine compact source packet",input.packet_text,{git_blob:input.expected.packet_git,bytes:4281});
 same("current source-only status",packet.status,"SOURCE_ONLY_UNCOMPILED");
 same("exact file count",packet.files.length,11);
 for(const p of packet.files)checkPin("whole member "+p.path,f[p.path],p);
 const source=f["ActualElevenOlderThirdFourNongrowingHistory.lean.txt"],audit=f["ImportedAudit.lean.txt"],parent=ai.build_inputs.parent_source,parentAudit=ai.build_inputs.parent_audit,dual=ai.contexts.dual_source;
 checkPin("exact whole W parent source",parent,{git_blob:input.expected.parent_source_git});
 checkPin("exact whole W parent audit",parentAudit,{git_blob:input.expected.parent_audit_git});
 checkPin("exact dual-cut source",dual,{git_blob:input.expected.dual_source_git});
 checkPin("exact dual-cut full audit",ai.contexts.dual_audit,{git_blob:input.expected.dual_audit_git});
 checkPin("exact independent W parent report",input.W_parent_review_text,{git_blob:input.expected.parent_review_git});
 checkPin("exact independent Root dual-cut report",input.dual_peer_review_text,{git_blob:input.expected.dual_peer_git});
 checkPin("actual wordPrefix definition source",input.actual_prefix_source,{git_blob:input.expected.actual_prefix_git});
 const peer=JSON.parse(input.W_parent_review_text),dualPeer=JSON.parse(input.dual_peer_review_text);
 same("retained independent W checks",peer.passed,1048);same("retained independent W findings",peer.findings_count,19);
 same("retained Root dual checks",dualPeer.passed,1937);same("retained Root dual findings",dualPeer.findings.length,19);
 same("W peer verdict native pending",peer.status,"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING");
 const name="actual196_older_third_four_nongrowing_history",module="P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory";
 const d=P.decl(source,"theorem "+name),a=P.decl(audit,"example"),pd=P.decl(parent,"theorem actual196_older_third_nongrowing_predecessor"),pa=P.decl(parentAudit,"example"),g=P.decl(dual,"theorem numeric_after_eleven_excludes");
 const md=JSON.parse(f["ENDPOINTS.json"]);
 same("one public endpoint",Array.from(source.matchAll(/^theorem /gm)).length,1);
 same("complete argument count",d.names.length,24);
 same("unchanged ordered argument names",d.names,pd.names);
 same("all original public types unchanged",d.groups.map(x=>({names:x.names,type:C(x.type)})),pd.groups.map(x=>({names:x.names,type:C(x.type)})));
 same("all audit public types unchanged",a.groups.map(x=>({names:x.names,type:C(x.type)})),pa.groups.map(x=>({names:x.names,type:C(x.type)})));
 same("source and audit domain exact",C(d.domain),C(a.domain));
 const imports=Array.from(source.matchAll(/^import (.+)$/gm)).map(m=>m[1]);
 same("literal imports",imports,["P196.Direct196Nongrowth.ActualElevenOlderThirdNongrowingPredecessor","P196.Direct196Nongrowth.OlderThirdFourNongrowthHistoryCuts"]);
 same("audit import",Array.from(audit.matchAll(/^import (.+)$/gm)).map(m=>m[1]),[module]);
 ok("actual lexical backCarry scope",[source,audit].every(s=>s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")));
 ok("whole original fixed options",[source,audit].every(s=>["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x))));
 ok("no source holes/custom axioms/native evaluation",!/\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|partial)\b|^#eval\b/m.test(P.trimComments(source)));
 same("one source axiom query",Array.from(source.matchAll(/^#print axioms (.+)$/gm)).map(x=>x[1]),[name]);
 same("one full audit axiom query",Array.from(audit.matchAll(/^#print axioms (.+)$/gm)).map(x=>x[1]),[module+"."+name]);
 same("exact full audit application",C(a.body),C("by exact "+name+" "+d.names.join(" ")));
 const rr=P.prop(d.result),pr=P.prop(pd.result),ar=P.prop(a.result),par=P.prop(pa.result);
 same("source outer conjunction",rr.kind,"and");same("audit outer conjunction",ar.kind,"and");
 same("whole parent source retained",C(rr.left.raw),C(P.outer(pd.result)));
 same("whole parent expanded audit retained",C(ar.left.raw),C(P.outer(pa.result)));
 const sixRoots=JSON.parse(listDefinition(dual,"sixCutRoots")),fiveRoots=JSON.parse(listDefinition(dual,"fiveCutRoots"));
 same("dual-cut root counts",[sixRoots.length,fiveRoots.length],[55,4]);
 same("dual supplier full8 domain",g.names,["n","t","hn","ht","d","L","hd","hL"]);
 same("dual supplier exact conclusion",C(g.result),"wordPrefix(columnSumdL)6∉sixCutRoots∧wordPrefix(columnSumdL)5∉fiveCutRoots");
 same("dual supplier time guard",C(g.groups.find(x=>x.names.includes("ht")).type),"11≤t");
 same("dual supplier room guard",C(g.groups.find(x=>x.names.includes("hL")).type),"6≤L");
 const inverse=new Function(input.inverse_program+";return exactPrefixPredecessors;")(),key=w=>w.join(","),sort=ws=>ws.map(x=>JSON.stringify(x)).sort();
 const root6=new Set(sixRoots.map(key)),root5=new Set(fiveRoots.map(key));
 const pairText=listDefinition(source,"remainingPairs"),pairs=JSON.parse(pairText.replace(/\(/g,"[").replace(/\)/g,"]"));
 const quadText=listDefinition(parent,"fiveQuadruples"),quads=JSON.parse(quadText.replace(/\(/g,"[").replace(/\)/g,"]"));
 same("full remaining pair count",pairs.length,28);
 same("distinct X word count",new Set(pairs.map(p=>key(p[1]))).size,25);
 same("all28 distinct correlated pairs",new Set(pairs.map(p=>JSON.stringify(p))).size,28);
 const actualRows=[];
 let total=0;
 for(let i=0;i<quads.length;i++){
  const q=quads[i],rawPred=inverse(q[3]),p=Array.from(new Map(rawPred.map(w=>[key(w),w])).values());
  if(q[0][1]!==11){ok("M1=2 parent arm is retained outside added implication",q[0][1]===2);continue;}
  const out=p.filter(x=>!root6.has(key(x))&&!root5.has(key(x.slice(0,5))));
  total+=p.length;const at=ai.build_inputs.rows.find(r=>eq(r.W,q[3]));
  ok("root data retains correlated M/S/V/W "+i,!!at&&eq([at.M,at.S,at.V,at.W],q));
  same("complete fixed W inverse "+key(q[3]),sort(p),sort(at.complete_X_predecessors.map(x=>x.word)));
  same("fixed post-six survivors "+key(q[3]),sort(p.filter(x=>!root6.has(key(x)))),sort(at.six_rank_unresolved));
  same("fixed post-dual survivors "+key(q[3]),sort(out),sort(at.remaining_after_both));
  same("all surviving SAME W/X pairs "+key(q[3]),out.map(x=>[q[3],x]),pairs.filter(r=>eq(r[0],q[3])));
  for(const x of out)ok("retained X exterior10 "+key(q[3])+" / "+key(x),x[0]===10);
  actualRows.push({M:q[0],S:q[1],V:q[2],W:q[3],complete_X:p,remaining_X:out});
 }
 same("all96 fixed immediate paths",total,96);
 same("four distributions",actualRows.map(r=>r.remaining_X.length),[8,8,9,3]);
 same("new remaining-predecessors declaration",C(P.decl(source,"private theorem remaining_predecessors").result),C("fiveQuadruples.all (fun p => (SevenColumn.prefixPredecessors p.2.2.2).all (fun x => decide (p.1[1]! = 11 → x ∉ OlderThirdFourNongrowthHistoryCuts.sixCutRoots → x.take 5 ∉ OlderThirdFourNongrowthHistoryCuts.fiveCutRoots → (p.2.2.2,x) ∈ remainingPairs))) = true"));
 same("remaining relation uses ordinary decide",P.decl(source,"private theorem remaining_predecessors").body,"by\n  decide");
 same("outer-ten declaration",C(P.decl(source,"private theorem remaining_outer_ten").result),C("remainingPairs.all (fun p => decide (p.2[0]! = 10)) = true"));
 same("outer-ten proof",P.decl(source,"private theorem remaining_outer_ten").body,"by\n  decide");
 const guards=["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"];
 const nc=P.afterArrows(rr.right,guards),oc=P.afterArrows(pr.right,guards),na=P.afterArrows(ar.right,guards),oa=P.afterArrows(par.right,guards);
 const newFields=[
 "Canonical (orbit 196 (t-12)) x T","12 ≤ T",
 "∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i",
 "wordPrefix (columnSum x T) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6)",
 "wordPrefix (columnSum x T) 6 ∉ OlderThirdFourNongrowthHistoryCuts.sixCutRoots",
 "wordPrefix (columnSum x T) 5 ∉ OlderThirdFourNongrowthHistoryCuts.fiveCutRoots",
 "(wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈ remainingPairs",
 "carry (columnSum x T) T = 1","Q = T+1",
 "[carry (columnSum x T) T, carry (columnSum w Q) Q, carry (columnSum v R) R, carry (columnSum s P) P, carry (columnSum m N) N] = [1,0,0,0,1]",
 "N = T+1","L = T+5"
 ];
 let changes=0;const Wrecords=[];
 function retained(old,now,path,isAudit){
  same(path+" kind",now.kind,old.kind);
  if(old.kind==="exists"&&C(old.binders)==="(w:Nat→Nat)(Q:Nat)"){
   same(path+" SAME W binders",C(now.binders),C(old.binders));
   same(path+" W extended body",now.body.kind,"and");
   same(path+" whole W record",C(now.body.left.raw),C(old.body.raw));
   const implication=now.body.right;
   same(path+" new branch implication",implication.kind,"arrow");
   same(path+" M1 guard is conclusion-only",C(implication.left.raw),"columnSummN1=11");
   const ex=implication.right;same(path+" new X existential",ex.kind,"exists");same(path+" X actual binders",C(ex.binders),"(x:Nat→Nat)(T:Nat)");
   const fields=P.spine(ex.body);same(path+" complete X record count",fields.length,12);
   fields.forEach((x,i)=>{let e=newFields[i];if(isAudit)e=e.replaceAll("OlderThirdFourNongrowthHistoryCuts.sixCutRoots",JSON.stringify(sixRoots)).replaceAll("OlderThirdFourNongrowthHistoryCuts.fiveCutRoots",JSON.stringify(fiveRoots)).replaceAll("remainingPairs",pairText);same(path+" X field "+i,C(x.raw),C(e));});
   changes++;Wrecords.push({scope:path,old:pin(old.body.raw),new_retained:pin(now.body.left.raw)});return;
  }
  if(old.kind==="and"||old.kind==="arrow"||old.kind==="or"){retained(old.left,now.left,path+".left",isAudit);retained(old.right,now.right,path+".right",isAudit);}
  else if(old.kind==="exists"||old.kind==="forall"){same(path+" SAME binders",C(now.binders),C(old.binders));retained(old.body,now.body,path+".body",isAudit);}
  else same(path+" complete retained atom",C(now.raw),C(old.raw));
 }
 retained(oc,nc,"source guarded branch",false);retained(oa,na,"audit guarded branch",true);
 same("one W extension in each complete type",changes,2);

 const jk=P.spine(nc)[2],m=P.spine(jk.body)[1],ms=P.spine(m.body),mrow=P.spine(ms[0]),s=ms[5],sr=P.spine(s.body),v=sr[1],vr=P.spine(v.body),w=vr[1];
 same("same nested J/K binders",C(jk.binders),"(jk:Nat→Nat)(JK:Nat)");
 same("same nested M binders",C(m.binders),"(m:Nat→Nat)(N:Nat)");
 same("M record12 fields",mrow.length,12);
 same("hLN third field",C(mrow[2].raw),"L=N+4");
 same("hN13 fourth field",C(mrow[3].raw),"13≤N");
 same("hL17 fifth field",C(mrow[4].raw),"17≤L");
 same("hmG seventh field",C(mrow[6].raw),"carry(columnSummN)N=1");
 const vRecord=P.spine(vr[0]),vclock=vRecord[6];
 same("V record7 fields",vRecord.length,7);
 same("V nongrowth tuple",C(vclock.right.raw),C("columnSum m N 1 = 11 ∧ carry (columnSum v R) R = 0 ∧ P = R ∧ N = R"));
 same("V first clock branch incompatible",C(P.spine(vclock.left)[0].raw),"columnSummN1=2");
 const srecord=sr[0],sclock=P.project(srecord,[2,2]);
 same("S nongrowth tuple",C(sclock.right.raw),C("columnSum m N 1 = 11 ∧ carry (columnSum s P) P = 0 ∧ P = N"));
 same("S first clock branch incompatible",C(P.spine(sclock.left)[0].raw),"columnSummN1=2");
 const wrow=P.spine(w.body.left);
 same("W record5 fields",wrow.length,5);
 same("hQR second field",C(wrow[1].raw),"Q=R");
 same("hWZero fourth field",C(wrow[3].raw),"carry(columnSumwQ)Q=0");
 const body=C(d.body);
 const sites=[
 ["unchanged whole24 parent application","ActualElevenOlderThirdNongrowingPredecessor.actual196_older_third_nongrowing_predecessor t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"],
 ["whole parent retained","refine ⟨hCurrent, ?_⟩"],
 ["same J/K/M/S/V/W extraction","obtain ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord, w, Q, hWRecord⟩ := hCurrent.2 hr6 hD5 hThird"],
 ["same retained records reconstruction","refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord, w, Q, hWRecord, ?_⟩"],
 ["guard remains under returned W","intro hM11"],
 ["N=Q from retained clocks","have hNQ : N = Q := by rcases hVClocks with hGrowing | hNongrowing · have hM2 := hGrowing.1 omega · have hNR := hNongrowing.2.2.2 omega"],
 ["V no growth same case split","have hVZero : carry (columnSum v R) R = 0 := by rcases hVClocks with hGrowing | hNongrowing · have hM2 := hGrowing.1 omega · exact hNongrowing.2.1"],
 ["S no growth exact projection","rcases hSRecord.2.2 with hGrowing | hNongrowing"],
 ["actual age from current canonical width","DecimalWidthGrowth.numeric196_width_bounds t"],
 ["SAME current width matching","(DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d z L D hd hz).1"],
 ["derived age27","have ht27 : 27 ≤ t := by omega"],
 ["new canonical X only","obtain ⟨x, T, hx⟩ := canonical_exists (orbit 196 (t-12)) (orbit_positive 196 (by decide) (t-12))"],
 ["actual time edge","change orbit 196 (t-12+1) = orbit 196 (t-11) rw [show t-12+1 = t-11 by omega]"],
 ["same W canonical step","have hwStep : Canonical (step (orbit 196 (t-12))) w Q := by rw [hstepXW] exact hw"],
 ["exact forward representation","representation_next (orbit 196 (t-12)) x (columnSum x T) T hx (fun _ _ => rfl)"],
 ["canonical XW match","(step (orbit 196 (t-12))) y w (nextWidth (columnSum x T) T) Q hy hwStep"],
 ["derived T room","have hT12 : 12 ≤ T := by unfold nextWidth at hWidth split at hWidth <;> omega"],
 ["correct actual equation direction","(hrep i (by omega)).symm.trans (hcols i (by omega))"],
 ["actual X admissibility","NormalizationBridge.canonical_admissible (orbit 196 (t-12)) x T hx"],
 ["exact inverse6 application","actual_mem_prefixPredecessors (columnSum x T) T 6 hxAdm (by decide) (by omega)"],
 ["exact full8 dual-cut application","OlderThirdFourNongrowthHistoryCuts.numeric_after_eleven_excludes 196 (t-12) (by decide) (by omega) x T hx (by omega)"],
 ["same quadruple to table","(wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6, wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) hQuads"],
 ["same X inverse to table","((List.all_eq_true.mp hRowsAt) (wordPrefix (columnSum x T) 6) hPredXW)"],
 ["five-prefix definitional projection","change wordPrefix (columnSum x T) 5 ∉ OlderThirdFourNongrowthHistoryCuts.fiveCutRoots exact hCuts.2"],
 ["both cuts and same M guard","hPairImp hM11 hCuts.1 hNotFive"],
 ["actual exterior10","change columnSum x T 0 = 10 at hHead"],
 ["accepted exterior-large supplier","OverflowNormalizationNine.outer_large_overflow (columnSum x T) T hxAdm (by omega)"],
 ["actual growth width orientation","have hSize : T+1 = Q := by simpa [nextWidth, hXGrow] using hWidth"],
 ["all new output fields","refine ⟨x, T, hx, hT12, hXW, hPredXW, hCuts.1, hCuts.2, hPairs, hXGrow, hQT, ?_, ?_, ?_⟩"],
 ["exact five clocks","simp only [hXGrow, hWZero, hVZero, hSZero, hmG]"]
 ];
 for(const[l,t]of sites)ok("proof binding "+l,body.includes(C(t)));
 for(let k=0;k<6;k++)ok("actual XW column "+k,body.includes(C("hXW "+k+" (by omega)")));
 const found=ai.contexts.foundation,outer=P.decl(found,"theorem outer_large_overflow");
 checkPin("accepted Foundation context",found,{git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2",bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"});
 checkPin("accepted inverse context",ai.contexts.inverse_source,{git_blob:"c9ba79545ec486297946c418014190f1e6f3a1f0",bytes:10333,sha256:"0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e"});
 same("accepted outer-large exact domain",outer.groups.map(x=>C(x.type)),["Nat→Nat","Nat","AdmissibleLq","10≤q0"]);
 same("accepted outer-large exact output",C(outer.result),"carryqL=1");
 const before=found.slice(0,outer.start),ns=Array.from(before.matchAll(/^namespace ([^\n]+)$/gm)).at(-1)[1];
 same("accepted actual namespace",ns,"OverflowNormalizationNine");
 same("accepted current width full statement",C(P.decl(found,"theorem numeric196_width_bounds").result),"∃eW,Canonical(Lychrel196.orbit196K)eW∧K+11≤4*W∧2*W≤K+7");
 ok("wordPrefix fixed segment definition",input.actual_prefix_source.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
 ok("wordPrefix recursive definitional reduction",input.actual_prefix_source.includes("| n + 1 => q start :: segment q (start + 1) n"));
 same("six-prefix take5 reduces literally",Array.from({length:6},(_,i)=>"q"+i).slice(0,5),Array.from({length:5},(_,i)=>"q"+i));
 same("age lower bound arithmetic",2*17-7,27);same("X age bound",27-12,15);ok("X meets full8 time guard",27-12>=11);
 same("pre-growth T lower bound",13-1,12);same("post-growth current gap",1+4,5);
 ok("both inherited F5 values retained",nc.raw.includes("columnSum f U 5 = 6")&&nc.raw.includes("columnSum f U 5 = 15"));
 ok("no M-back6 assignment",!nc.raw.includes("backCarry (columnSum m N) N 6"));
 ok("current caller no new r6 or D5 or M1 premise",!d.domain.includes("r = 6")&&!d.domain.includes("columnSum d L 5")&&!d.domain.includes("columnSum m"));
 same("endpoint metadata arity",md.public_argument_counts,[24]);
 same("endpoint metadata names",md.endpoints[0].argument_names,d.names);
 same("endpoint metadata complete type",C(md.endpoints[0].complete_public_header),C(d.domain+":"+d.result));same("endpoint metadata declaration name",md.endpoints[0].name,name);
 checkPin("endpoint metadata whole source",source,md.source);checkPin("endpoint metadata whole audit",audit,md.audit);
 const BP=new Function(ai.parser+";return{declaration,firstConj};")();
 const build=new Function(f["BUILDER.js"]+";return buildFourNG;")();
 const rebuilt=build(BP,ai.build_inputs);
 sameText("whole author builder source reproduction",rebuilt.source,source);
 sameText("whole author builder expanded audit reproduction",rebuilt.audit,audit);
 const history=JSON.parse(f["AUTHOR_HISTORY.json"]);
 same("original audit expansion history preserved",history.events[1].kind,"EXPLICIT_AUDIT_EXPANSION");
 same("audit correction did not modify source",history.events[1].source_changed,false);
 checkPin("current full audit matches correction history",audit,history.events[1].new_audit);
 const findings=[
 {id:"F01",finding:"This is a full24 consumer review. The entire W-parent source/audit and independent1048+19 report are bound; Root's1937+19 dual-cut review is separately bound. Supplier reviews are not rerun."},
 {id:"F02",finding:"All24 original argument names and types are retained. The entire old result is the first conjunct,including the M1=2 branch."},
 {id:"F03",finding:"The new consequence remains beneath r=6,D5=14 and the third H-prefix guards. M1=11 is an additional conclusion-side implication after the SAME returned W record."},
 {id:"F04",finding:"J,K,M,S,V,W and every previous record are retained literally in both source and expanded audit. Only canonical X at t-12 is newly obtained."},
 {id:"F05",finding:"M1=11 excludes the growing V/S clock alternatives by their actual M1=2 equalities. The surviving projections yield V and S nongrowth and N=R=Q."},
 {id:"F06",finding:"The existing M record givesN>=13,L=N+4,L>=17. Accepted numeric width bounds give t>=27; X time t-12>=15 satisfies the dual-cut11-time guard."},
 {id:"F07",finding:"Before X growth is established,Q=nextWidth(X,T) and Q=N>=13 implyT>=12. No new room premise or subtraction-boundary assumption is introduced."},
 {id:"F08",finding:"The exact canonical X→W representation gives every pointwise equation for i<Q and complete six-prefix inverse membership for the SAME W."},
 {id:"F09",finding:"The new source calls the complete dual-cut full8 endpoint with actual n=196,time=t-12,digits=x,width=T. Root's independent review is reused without promoting source-only dependencies to native acceptance."},
 {id:"F10",finding:"All96 fixed W→X inverse words were independently regenerated and filtered by the exact55 six-cut roots and4 five-cut roots. The survivors are28 correlated pairs,with per-W counts8,8,9,3 and25 distinct X words."},
 {id:"F11",finding:"The five-prefix argument is the definitional take5 of the explicit six-prefix segment. Both exclusions are retained in the new result."},
 {id:"F12",finding:"Every remaining X prefix begins10. The accepted OverflowNormalizationNine.outer_large_overflow API therefore forces actual X growth; no unrelated scalar census is used."},
 {id:"F13",finding:"The canonical width identity then yieldsQ=T+1; combined with N=Q and L=N+4 it givesN=T+1 andL=T+5."},
 {id:"F14",finding:"The exact five carry outputs are X/W/V/S/M=1,0,0,0,1. Both F5 alternatives remain and M-back6 is unassigned."},
 {id:"F15",finding:"The audit keeps the full expanded old result and literally expands both new root lists and all28 pairs. The earlier abbreviated audit is preserved as author history; source was unchanged by that correction."},
 {id:"F16",finding:"No hidden premise,custom axiom,hole,native_decide,full-word realizability or persistent-cycle claim is introduced. Source/audit are unchanged,source-only and uncompiled in this review."},
 {id:"F17",finding:"No host,native,provider-original,controller,ref or main action is performed. The portable checker validates DATA and source composition only."}
 ];
 return{schema:"p196-independent-four-nongrowing-actual24-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",passed:checks.length,failed:0,findings_count:findings.length,packet:pin(input.packet_text),source:pin(source),audit:pin(audit),full_endpoint_table:[{module,endpoint:name,arguments:24,complete_public_header:d.header}],parent_review:{pin:pin(input.W_parent_review_text),checks:1048,findings:19,reexecuted:false},dual_supplier:{source:pin(dual),audit:pin(ai.contexts.dual_audit),full_arguments:8,source_only:true,author_agent:"direct196_frontier",separate_independent_review:pin(input.dual_peer_review_text),peer_checks:1937,peer_findings:19,reexecuted:false},checks,findings,independent_fixed_pairs:actualRows,retained_W_records:Wrecords,full_actual_clock:[1,0,0,0,1],author_history:history,reviewer_history_artifact:pin(input.reviewer_history_text),reviewer_history:[{kind:"reviewer_only_metadata_header_format",prior_error:"The independent checker initially expected complete_public_header to include the theorem keyword/name. This metadata convention records the complete24-argument type separately from the name.",correction:"Compare every binder and conclusion against the complete type and separately compare the endpoint name.",source_changed:false,audit_changed:false}],qualification:{source_changed:false,audit_changed:false,host:0,native:0,provider_original:0,controller:0,refs:0,main:0,accepted_claim:false,old_parent_proofs_reexecuted:false}};
};
