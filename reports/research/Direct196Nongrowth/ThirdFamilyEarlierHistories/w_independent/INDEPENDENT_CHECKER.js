
return function reviewThirdNongrowing(input){
 const H=new Function(input.hash_program+";return{utf8,sha256,gitBlob};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const P=new Function(input.parser_program+";return{decl,compact,prop,project,spine,afterArrows,outer,trimComments};")();
 const baseDecl=P.decl;
 P.decl=function(s,marker,from=0){
  const start=s.indexOf(marker,from);if(start<0)throw Error("missing "+marker);
  const after=start+marker.length,next=s.slice(after).search(/\n(?=(?:private )?(?:theorem|def|abbrev|instance)\s|#print\b|end\s)/);
  return baseDecl(next<0?s:s.slice(0,after+next),marker,from);
 };
 const C=P.compact,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function ok(label,pass,detail){checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error("CHECK FAILED: "+label);}
 function same(label,a,b){ok(label,eq(a,b),{actual:a,expected:b});}
 function sameText(label,a,b){ok(label,a===b,{actual:pin(a),expected:pin(b)});}
 function checkPin(label,s,p){const q=pin(s);ok(label,["bytes","sha256","git_blob"].every(k=>p[k]===undefined||q[k]===p[k]),q);return q;}
 function exactDecl(s,name){const re=new RegExp("^(?:private )?(?:theorem|def|abbrev) "+name+"\\b","m"),m=re.exec(s);if(!m)throw Error("missing declaration "+name);const after=m.index+m[0].length,next=s.slice(after).search(/\n(?=(?:private )?(?:theorem|def|abbrev|instance)\s|#print\b|end\s)/);return s.slice(m.index,next<0?s.length:after+next).trimEnd()+"\n";}
 function literalBody(s,name){return exactDecl(s,name).split(":=").slice(1).join(":=").trim();}
 const packet=JSON.parse(input.packet_text),transfer=JSON.parse(input.transfer_text),f={};
 checkPin("whole source packet",input.packet_text,input.expected.packet);
 checkPin("whole transfer",input.transfer_text,input.expected.transfer);
 same("packet source-only status",packet.status,"SOURCE_ONLY_UNCOMPILED");
 same("exact member count",Object.keys(packet.files).length,36);
 for(const[path,r]of Object.entries(packet.files)){f[path]=r.content;checkPin("member "+path,r.content,r);}
 const gp="generic/OlderThirdNongrowingPredecessorCut.lean.txt",ap="actual/ActualElevenOlderThirdNongrowingPredecessor.lean.txt";
 const gs=f[gp],as=f[ap],ga=f["generic/ImportedAudit.lean.txt"],aa=f["actual/ImportedAudit.lean.txt"];
 const ps=f["prior/ActualElevenOlderThirdNineTail.lean.txt"],pa=f["prior/ImportedAudit.lean.txt"],ss=f["suppliers/OlderThirdSixPrefixHistoryCuts.lean.txt"];
 checkPin("whole independently reviewed parent source",ps,input.expected.parent_source);
 checkPin("whole independently reviewed parent audit",pa,input.expected.parent_audit);
 checkPin("whole six-rank supplier source",ss,input.expected.rank_source);
 checkPin("retained parent1229+25 report",f["prior/INDEPENDENT_REVIEW_1229_PLUS_25.json"],input.expected.parent_review);
 checkPin("retained rank1766+25 report",f["suppliers/INDEPENDENT_REVIEW_1766_PLUS_25.json"],input.expected.rank_review);
 const peer=JSON.parse(f["prior/INDEPENDENT_REVIEW_1229_PLUS_25.json"]),rankPeer=JSON.parse(f["suppliers/INDEPENDENT_REVIEW_1766_PLUS_25.json"]);
 same("parent review passes",peer.passed,1229);same("parent review findings",peer.findings_count,25);
 same("rank review passes",rankPeer.passed,1766);same("rank review findings",rankPeer.findings_count,25);
 ok("both prior reviews explicitly native pending",[peer,rankPeer].every(r=>r.status==="PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING"));
 const ai=JSON.parse(f["BUILD_INPUTS.json"]),gm=JSON.parse(f["generic/ENDPOINTS.json"]),am=JSON.parse(f["actual/ENDPOINTS.json"]);
 const gd=P.decl(gs,"theorem numeric_after_seven_excludes"),ad=P.decl(as,"theorem actual196_older_third_nongrowing_predecessor");
 const gad=P.decl(ga,"example"),aad=P.decl(aa,"example"),pd=P.decl(ps,"theorem actual196_older_third_nine_tail"),pad=P.decl(pa,"example");
 const imports=s=>Array.from(s.matchAll(/^import (.+)$/gm)).map(m=>m[1]);
 same("generic literal imports",imports(gs),["P196.Direct196Nongrowth.OlderThirdSixPrefixHistoryCuts"]);
 same("actual literal imports",imports(as),["P196.Direct196Nongrowth.ActualElevenOlderThirdNineTail","P196.Direct196Nongrowth.OlderThirdNongrowingPredecessorCut"]);
 for(const [label,s,a,d,au,m,arity]of [["generic",gs,ga,gd,gad,gm,8],["actual",as,aa,ad,aad,am,24]]){
  same(label+" public endpoint count",Array.from(s.matchAll(/^theorem /gm)).length,1);
  same(label+" full argument count",d.names.length,arity);
  sameText(label+" audit exact public domain",d.domain,au.domain);
  same(label+" metadata arguments",m.endpoints[0].argument_names,d.names);
  same(label+" metadata count",m.public_argument_counts,[arity]);
  same(label+" metadata imports",m.literal_imports,imports(s));
  sameText(label+" metadata complete header",m.endpoints[0].complete_public_header.trim(),d.header);
  sameText(label+" metadata whole audit example",m.endpoints[0].definition_expanded_imported_example.trim(),a.slice(a.indexOf("example"),a.indexOf("\n#print")).trim());
  checkPin(label+" source metadata pin",s,m.source);checkPin(label+" audit metadata pin",a,m.audit);
  same(label+" audit complete application",C(au.body),C(m.module+"."+m.endpoints[0].name+" "+d.names.join(" ")));
  same(label+" source axiom query",Array.from(s.matchAll(/^#print axioms (.+)$/gm)).map(x=>x[1]),[m.endpoints[0].name]);
  same(label+" imported axiom query",Array.from(a.matchAll(/^#print axioms (.+)$/gm)).map(x=>x[1]),[m.module+"."+m.endpoints[0].name]);
  const clean=P.trimComments(s);
  ok(label+" has no holes or custom axioms",!/\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|partial)\b/.test(clean));
  ok(label+" fixed original options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)));
 }
 same("generic full8 names",gd.names,["n","t","hn","ht","d","L","hd","hL"]);
 same("generic exact hypothesis vector",gd.groups.map(g=>C(g.type)),["Nat","0<n","7≤t","Nat→Nat","Nat","Canonical(orbitnt)dL","6≤L"]);
 same("generic exact conclusion",C(gd.result),"wordPrefix(columnSumdL)6≠[9,6,5,18,9,3]");
 same("generic audit literal conclusion",C(gad.result),C(gd.result));
 for(const name of ["sixWidthConflict","conflict_width_seven","numeric_six_time_le_rank"]){
  sameText("literal private helper "+name,exactDecl(gs,name),exactDecl(ss,name));
  checkPin("helper provenance "+name,exactDecl(gs,name),ai.copy_provenance[name]);
  ok(name+" remains private",exactDecl(gs,name).startsWith("private "));
 }
 const cert=JSON.parse(f["FINITE_RANK_CERTIFICATE.json"]),rows=cert.rank_nodes;
 const inv=new Function(input.inverse_program+";return exactPrefixPredecessors;")(),key=w=>w.join(","),code=w=>w.reduce((a,x)=>a*19+x,1);
 const sortWords=ws=>ws.map(w=>JSON.stringify(w)).sort(),byWord=new Map(rows.map(r=>[key(r.word),r]));
 same("certificate exact root",cert.root,[9,6,5,18,9,3]);same("certificate node count",rows.length,33);
 same("certificate unique nodes",byWord.size,rows.length);
 same("certificate total edges",rows.reduce((n,r)=>n+r.predecessors.length,0),32);
 same("certificate maximum rank",Math.max(...rows.map(r=>r.rank)),6);
 const computed=[];
 for(const r of rows){
  const k=key(r.word),pred=inv(r.word);
  ok("row valid six digits "+k,r.word.length===6&&r.word.every(x=>Number.isInteger(x)&&0<=x&&x<19)&&r.word[0]>0);
  same("complete inverse row "+k,sortWords(pred),sortWords(r.predecessors));
  ok("row reflection conflict "+k,r.word[0]!==r.word[5]||r.word[1]!==r.word[4]||r.word[2]!==r.word[3]);
  ok("row all predecessors stored "+k,pred.every(w=>byWord.has(key(w))));
  const rr=pred.length?1+Math.max(...pred.map(w=>byWord.get(key(w)).rank)):0;
  same("row exact finite rank "+k,r.rank,rr);
  for(const w of pred)ok("strict rank edge "+k+" -> "+key(w),byWord.get(key(w)).rank<r.rank);
  computed.push({word:r.word,rank:r.rank,predecessors:pred});
 }
 const reached=new Set();function walk(w){const k=key(w);if(reached.has(k))return;reached.add(k);for(const p of byWord.get(k).predecessors)walk(p);}walk(cert.root);
 same("all33 nodes reachable from stated root",reached.size,33);
 const ordered=rows.slice().sort((a,b)=>code(a.word)-code(b.word)),ids=new Map(ordered.map((r,i)=>[key(r.word),i]));
 function tree(a,indent="  "){if(!a.length)return"RankTree.empty";const i=Math.floor(a.length/2),r=a[i];return"(RankTree.node "+code(r.word)+" "+JSON.stringify(r.word)+" "+r.rank+"\n"+indent+tree(a.slice(0,i),indent+"  ")+"\n"+indent+tree(a.slice(i+1),indent+"  ")+")";}
 sameText("entire literal rankTree",literalBody(gs,"rankTree"),tree(ordered));
 function proof(a){if(!a.length)return"True.intro";const i=Math.floor(a.length/2),r=a[i];return"⟨"+proof(a.slice(0,i))+", checked_node_"+ids.get(key(r.word))+", "+proof(a.slice(i+1))+"⟩";}
 same("rank tree valid unique codes",new Set(rows.map(r=>code(r.word))).size,33);
 for(let i=0;i<ordered.length;i++){
  const r=ordered[i],d=P.decl(gs,"private theorem checked_node_"+i);
  same("literal Lean checked row "+i,C(d.result),C("checkRow rankTree SevenColumn.prefixPredecessors "+JSON.stringify(r.word)+" "+r.rank+" = true"));
  same("ordinary decide row "+i,d.body,"by\n  decide");
 }
 const checked=P.decl(gs,"private theorem checked_rows");
 same("full balanced conjunction assembly",C(checked.body),C("by\n unfold CheckedRows rankTree\n exact "+proof(ordered)));
 same("full checked-widths statement",C(P.decl(gs,"private theorem checked_widths").result),"rankTree.All(funw_r=>w.length=6∧sixWidthConflictw=true)");
 same("width decidability proof",P.decl(gs,"private theorem checked_widths").body,"by\n  decide");
 same("root rank6 exact check",C(P.decl(gs,"private theorem checked_initial").result),"checkInitialrankTree6[9,6,5,18,9,3]=true");
 same("initial decidability proof",P.decl(gs,"private theorem checked_initial").body,"by\n  decide");
 same("new generic whole proof",C(gd.body),C("by\n intro hBad\n obtain ⟨r, hRank, hBound⟩ := checkInitial_sound checked_initial\n rw [← hBad] at hRank\n have hTime := numeric_six_time_le_rank rankTree checked_rows checked_widths n hn t d L r hd hL hRank\n omega"));
 const pi=f["accepted_api/P196/Agent104P620Witness/PrefixInverse.lean.txt"];
 for(const t of ["(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p","if 0 < v ∧ v ≤ 10 then","if v ≤ 9 then v + 9 else 9","(List.range 19).flatMap fun a","(List.range 2).flatMap fun z","if (List.range 2).any (fun z => carry a z == y) then [[]] else []"]){
  ok("inverse implementation bound: "+t,pi.includes(t));
 }
 const ci=JSON.parse(f["CORRELATED_PREDECESSORS.json"]),quads=ci.remaining_quadruples,triples=ci.complete_immediate.map(x=>[x.M,x.S,x.V]);
 same("five input triples",triples.length,5);same("five surviving quadruples",quads.length,5);
 const pairLit=qs=>"["+qs.map(q=>"("+q.map(w=>JSON.stringify(w)).join(",")+")").join(",")+"]";
 sameText("parent fiveTriples literal",literalBody(ps,"fiveTriples"),pairLit(triples));
 sameText("current fiveQuadruples literal",literalBody(as,"fiveQuadruples"),pairLit(quads));
 let wholeImmediate=0;
 for(let i=0;i<triples.length;i++){
  const t=triples[i],pred=inv(t[2]);wholeImmediate+=pred.length;
  same("complete next W inverse "+i,sortWords(pred),sortWords(ci.complete_immediate[i].W));
  const remaining=pred.filter(w=>!eq(w,cert.root));
  same("remaining correlated quadruples "+i,remaining.map(w=>[...t,w]),quads.filter(q=>eq(q.slice(0,3),t)));
  for(const w of remaining){
   const large=t[2][0]===18&&w[0]===9,small=w[0]===1;
   ok("nongrowth head alternative "+key(w),large||small,{V0:t[2][0],W0:w[0]});
  }
 }
 same("six total immediate alternatives before rank cut",wholeImmediate,6);
 same("remaining_quadruples whole statement",C(P.decl(as,"private theorem remaining_quadruples").result),C("fiveTriples.all (fun p => (SevenColumn.prefixPredecessors p.2.2).all (fun w => decide (w ≠ [9,6,5,18,9,3] → (p.1,p.2.1,p.2.2,w) ∈ fiveQuadruples))) = true"));
 same("remaining_quadruples proof",P.decl(as,"private theorem remaining_quadruples").body,"by\n  decide");
 same("predecessor_outer_shapes whole statement",C(P.decl(as,"private theorem predecessor_outer_shapes").result),C("fiveQuadruples.all (fun p => decide ((p.2.2.1[0]! = 18 ∧ p.2.2.2[0]! = 9) ∨ p.2.2.2[0]! = 1)) = true"));
 same("predecessor_outer_shapes proof",P.decl(as,"private theorem predecessor_outer_shapes").body,"by\n  decide");
 sameText("whole original24 public domain",ad.domain,pd.domain);
 sameText("whole expanded original24 audit domain",aad.domain,pad.domain);
 const ar=P.prop(ad.result),pr=P.prop(pd.result),aar=P.prop(aad.result),par=P.prop(pad.result);
 same("actual result outer conjunction",ar.kind,"and");same("audit result outer conjunction",aar.kind,"and");
 same("whole source parent retained",C(P.outer(ar.left.raw)),C(P.outer(pd.result)));
 same("whole full-audit parent retained",C(P.outer(aar.left.raw)),C(P.outer(pad.result)));
 const guards=["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"];
 const core=P.afterArrows(ar.right,guards),oldCore=P.afterArrows(pr.right,guards);
 const auditCore=P.afterArrows(aar.right,guards),oldAuditCore=P.afterArrows(par.right,guards);
 let replaced=0;const retained=[];
 function retain(a,b,path,isAudit){
  same(path+" kind",b.kind,a.kind);
  if(a.kind==="exists"&&C(a.binders)==="(v:Nat→Nat)(R:Nat)"){
   same(path+" SAME V binders",C(b.binders),C(a.binders));same(path+" extended V body",b.body.kind,"and");
   same(path+" entire V record",C(b.body.left.raw),C(a.body.raw));
   same(path+" new W existential",b.body.right.kind,"exists");same(path+" new W binders",C(b.body.right.binders),"(w:Nat→Nat)(Q:Nat)");
   const fields=P.spine(b.body.right.body);
   same(path+" W record field count",fields.length,5);
   const wanted=["Canonical (orbit 196 (t-11)) w Q","Q = R","∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i","carry (columnSum w Q) Q = 0","(wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6, wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈ "+(isAudit?pairLit(quads):"fiveQuadruples")];
   fields.forEach((v,i)=>same(path+" W field "+i,C(v.raw),C(wanted[i])));
   replaced++;retained.push({label:path,old:pin(a.body.raw),retained:pin(b.body.left.raw)});return;
  }
  if(a.kind==="and"||a.kind==="arrow"||a.kind==="or"){retain(a.left,b.left,path+".left",isAudit);retain(a.right,b.right,path+".right",isAudit);}
  else if(a.kind==="exists"||a.kind==="forall"){same(path+" SAME binders",C(b.binders),C(a.binders));retain(a.body,b.body,path+".body",isAudit);}
  else same(path+" retained atom",C(b.raw),C(a.raw));
 }
 retain(oldCore,core,"source new guarded record",false);
 retain(oldAuditCore,auditCore,"audit new guarded record",true);
 same("only one V extension in each representation",replaced,2);
 same("all three guards remain conclusion-side",ad.names.length,pd.names.length);
 const fullBody=C(ad.body);
 const exactSites=[
  ["whole parent call","ActualElevenOlderThirdNineTail.actual196_older_third_nine_tail t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"],
  ["whole parent retained first","refine ⟨hCurrent, ?_⟩"],
  ["original guarded witness extraction","obtain ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord⟩ := hCurrent.2 hr6 hD5 hThird"],
  ["SAME old witness reconstruction","refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord, ?_⟩"],
  ["retained M room projection","obtain ⟨_hm, _hKN, _hLN, _hN13, hL17, _hMP, _hmG, _hMK, _hMatch, _hM5, _hMNext, _hMCases⟩ := hM"],
  ["retained V projection","obtain ⟨hv, hR11, _hRP, _hVS, _hSNot9, hTriples, _hClocks⟩ := hVRecord"],
  ["accepted width supplier","DecimalWidthGrowth.numeric196_width_bounds t"],
  ["SAME current width","(DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d z L D hd hz).1"],
  ["derived current age","have ht27 : 27 ≤ t := by omega"],
  ["new actual W canonical","obtain ⟨w, Q, hw⟩ := canonical_exists (orbit 196 (t-11)) (orbit_positive 196 (by decide) (t-11))"],
  ["actual time edge","change orbit 196 (t-11+1) = orbit 196 (t-10) rw [show t-11+1 = t-10 by omega]"],
  ["SAME V canonical edge","have hvStep : Canonical (step (orbit 196 (t-11))) v R := by rw [hstepWV] exact hv"],
  ["canonical forward representation","representation_next (orbit 196 (t-11)) w (columnSum w Q) Q hw (fun _ _ => rfl)"],
  ["exact canonical matching","(step (orbit 196 (t-11))) y v (nextWidth (columnSum w Q) Q) R hy hvStep"],
  ["derived W lower width","have hQ10 : 10 ≤ Q := by unfold nextWidth at hWidth split at hWidth <;> omega"],
  ["actual W V equation direction","(hrep i (by omega)).symm.trans (hcols i (by omega))"],
  ["full actual admissibility","NormalizationBridge.canonical_admissible (orbit 196 (t-11)) w Q hw"],
  ["complete inverse API","actual_mem_prefixPredecessors (columnSum w Q) Q 6 hwAdm (by decide) (by omega)"],
  ["rank exclusion full8","OlderThirdNongrowingPredecessorCut.numeric_after_seven_excludes 196 (t-11) (by decide) (by omega) w Q hw (by omega)"],
  ["correlated source-row application","(wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6, wordPrefix (columnSum v R) 6) hTriples"],
  ["same W membership","((List.all_eq_true.mp hRowsAt) (wordPrefix (columnSum w Q) 6) hPredWV)"],
  ["excluded-word implication","hQuadImp hNoW"],
  ["head relation actual coordinates","change (columnSum v R 0 = 18 ∧ columnSum w Q 0 = 9) ∨ columnSum w Q 0 = 1 at hHeads"],
  ["accepted V18 supplier","ActualElevenFifthIncomingClock0111.numeric_outer_eighteen_predecessor (orbit 196 (t-11)) w v Q R hw hvStep (by omega) hLarge.1"],
  ["accepted V18 carry projection","exact hKnown.2.2.2.1"],
  ["accepted W1 no overflow","NormalizationBridge.outer_small_no_overflow (columnSum w Q) Q hwAdm (by omega)"],
  ["nongrowth fixes exact width","have hQR : Q = R := by simpa [nextWidth, hWZero] using hWidth"],
  ["whole added W record","exact ⟨w, Q, hw, hQR, hWV, hWZero, hQuads⟩"]
 ];
 for(const[l,s]of exactSites)ok("proof binding "+l,fullBody.includes(C(s)));
 for(let i=0;i<6;i++)ok("all six actual successor columns "+i,fullBody.includes(C("hWV "+i+" (by omega)")));
 const newM=P.spine(core)[2].body; // J/K existential body: first hRows then M existential.
 const jk=P.spine(core)[2];same("same J/K existential group",C(jk.binders),"(jk:Nat→Nat)(JK:Nat)");
 const mnode=P.spine(jk.body)[1];same("same M group",C(mnode.binders),"(m:Nat→Nat)(N:Nat)");
 const mFields=P.spine(mnode.body),mRecord=P.spine(mFields[0]);
 same("hM12-field destructuring",mRecord.length,12);
 same("hM fifth field is current L17",C(mRecord[4].raw),"17≤L");
 const snode=mFields[5];same("same S group",C(snode.binders),"(s:Nat→Nat)(P:Nat)");
 const vnode=P.spine(snode.body)[1];same("same V group",C(vnode.binders),"(v:Nat→Nat)(R:Nat)");
 const vRecord=P.spine(vnode.body.left);
 same("V record seven fields",vRecord.length,7);
 same("hv has same canonical time",C(vRecord[0].raw),"Canonical(orbit196(t-10))vR");
 same("hR11 is exact second field",C(vRecord[1].raw),"11≤R");
 ok("hTriples is exact sixth field",C(vRecord[5].raw).endsWith("∈fiveTriples"));
 same("both V/S clocks retained",vRecord[6].kind,"or");
 const found=f["accepted_api/P196/Foundations/LychrelDigitSums.lean.txt"],clk=f["accepted_api/P196/Direct196Nongrowth/ActualElevenFifthIncomingClock0111.lean.txt"];
 const outer=P.decl(clk,"theorem numeric_outer_eighteen_predecessor"),small=P.decl(found,"theorem outer_small_no_overflow");
 same("accepted outer18 input count",outer.names.length,9);
 same("accepted outer18 canonical target",C(outer.groups[4].type),"Canonical(stepn)fU");
 same("accepted outer18 room",C(outer.groups[5].type),"6≤U");
 same("accepted outer18 target exterior",C(outer.groups[6].type),"columnSumfU0=18");
 const outerFields=P.spine(P.prop(outer.result));
 same("accepted outer18 carry projection",C(outerFields[3].raw),"carry(columnSumbX)X=0");
 same("accepted outer-small complete input types",small.groups.map(g=>C(g.type)),["Nat→Nat","Nat","AdmissibleLq","q0≤8"]);
 same("accepted outer-small exact output",C(small.result),"carryqL=0");
 same("accepted width supplier complete statement",C(P.decl(found,"theorem numeric196_width_bounds").result),"∃eW,Canonical(Lychrel196.orbit196K)eW∧K+11≤4*W∧2*W≤K+7");
 const actualApi=f["accepted_api/P196/Agent104P620Witness/ActualPrefix.lean.txt"];
 const acceptedDeclarations=[
  ["complete actual inverse","theorem actual_mem_prefixPredecessors",actualApi],
  ["same canonical uniqueness","theorem canonical_columns_agree",f["accepted_api/P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.lean.txt"]],
  ["rank row soundness","theorem checkedRows_closed",f["accepted_api/P196/Agent104P620Witness/PrefixCertificate.lean.txt"]],
  ["root check soundness","theorem checkInitial_sound",f["accepted_api/P196/Agent104P620Witness/PrefixCertificate.lean.txt"]]
 ];
 const apiTable=[];
 for(const[label,marker,s]of acceptedDeclarations){const raw=exactDecl(s,marker.replace(/^theorem /,"")),cut=raw.indexOf(":=");if(cut<0)throw Error("accepted theorem proof boundary "+marker);const header=raw.slice(0,cut).trimEnd();ok("accepted API present "+label,header.startsWith(marker));apiTable.push({label,header});}
 const numericBounds=[
  {label:"current L>=17 and2L<=t+7 implyt>=27",identity:"2*17-7=27",value:2*17-7,expected:27},
  {label:"actual W age at least16 exceeds rank6",identity:"27-11=16>6",value:27-11,expected:16},
  {label:"R>=11 and R=Q orQ+1 imply Q>=10",identity:"11-1=10",value:11-1,expected:10}
 ];
 for(const r of numericBounds)same(r.label,r.value,r.expected);
 same("time difference identity at minimal age",(27-11)+1,27-10);
 const aClean=P.trimComments(as),gClean=P.trimComments(gs);
 ok("no added M back6 assumption",!ad.domain.includes("backCarry"));
 ok("M back6 remains unspecified in new record",!core.raw.includes("backCarry (columnSum m N) N 6"));
 ok("both F5 alternatives kept",core.raw.includes("columnSum f U 5 = 6")&&core.raw.includes("columnSum f U 5 = 15"));
 ok("DecimalZeroGap open in actual source and audit",[as,aa].every(s=>s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")));
 same("no new executable evaluation declarations",Array.from((aClean+"\n"+gClean).matchAll(/^#eval\b/gm)).length,0);
 const builder=new Function(f["BUILD_SOURCE.js"])(),built=builder(ai);
 for(const[k,path]of [["genericSource",gp],["genericAudit","generic/ImportedAudit.lean.txt"],["actualSource",ap],["actualAudit","actual/ImportedAudit.lean.txt"],["genericMetadataRaw","generic/ENDPOINTS.json"],["actualMetadataRaw","actual/ENDPOINTS.json"]])sameText("current author constructor exact output "+k,built[k],f[path]);
 const findings=[
  {id:"F01",finding:"The review covers only the new full8 rank cut and actual24 W attachment. The completed1229+25 parent review and1766+25 private-transport review are hash-bound and reused without reexecution."},
  {id:"F02",finding:"The certificate has exactly33 reachable six-prefix nodes and32 complete inverse edges. Every independently regenerated predecessor is included; maximum rank is6."},
  {id:"F03",finding:"All33 prefixes conflict with width6 reflection. The literal private boundary proof therefore derives width>=7 before backward induction; it does not assume arbitrarily large width."},
  {id:"F04",finding:"The numeric-six transport body is an exact private copy of the reviewed source. It uses canonical predecessor existence, exact next-width matching and complete actual inverse membership."},
  {id:"F05",finding:"The sole generic endpoint states positive n,7<=t,Canonical(orbit n t),and6<=L. It excludes only[9,6,5,18,9,3],without an actual196 or full-word occurrence claim."},
  {id:"F06",finding:"Every checked_row is ordinary decide. The entire rank tree, all33 row statements and the balanced CheckedRows assembly match the independently bound certificate."},
  {id:"F07",finding:"The actual theorem preserves the entire original24 domain and whole parent as its first conjunct. r=6,D5=14 and the third H prefix remain conclusion-side guards."},
  {id:"F08",finding:"The added branch reuses exactly the selected J,K,M,S,V existential witnesses and every old record. The only new witness is canonical W at t-11."},
  {id:"F09",finding:"Both F5=6 and F5=15 correlations survive. No condition on M-back6 is added or inferred."},
  {id:"F10",finding:"The retained M record givesL>=17. Accepted current numeric width bounds and canonical uniqueness implyt>=27,so the actual W time t-11 is at least16 and satisfies the generic7-time guard."},
  {id:"F11",finding:"SAME V hasR>=11. Before its clock is known,R=nextWidth(W,Q) yieldsQ>=10,which supplies all six-column inverse and canonical transport room."},
  {id:"F12",finding:"The complete immediate inverse calculation has six alternatives across the five parent triples. Removing the rank6 word leaves exactly the five stated quadruples,without a stronger global realizability claim."},
  {id:"F13",finding:"For the first quadruple,V0=18 and W0=9. The accepted numeric_outer_eighteen_predecessor theorem uses the SAME canonical W→V edge and yields W carry0 from its fourth conjunct."},
  {id:"F14",finding:"For each other quadruple,W0=1. Exact admissibility and the accepted outer_small_no_overflow endpoint yield W carry0 without a selected history or additional premise."},
  {id:"F15",finding:"Once W nongrowth is proved,the existing width identity givesQ=R. The output retains the complete pointwise W→V relation overi<R."},
  {id:"F16",finding:"The full generic8 and actual24 imported examples retain every binder and conclusion. The actual audit literally expands the new fiveQuadruples and preserves the prior complete expanded audit."},
  {id:"F17",finding:"Source imports,namespace openings and actual backCarry lexical scope match the embedded pinned context. No holes,custom axioms,native_decide or executable search are introduced."},
  {id:"F18",finding:"The source and audit remain unchanged. Constructor reproduction is supplemental DATA; neither author checks nor this review constitute Lean compilation or theorem admission."},
  {id:"F19",finding:"No host,native,provider-original,controller,ref or main action is performed. Parent/rank supplier native status remains pending."}
 ];
 return{
  schema:"p196-independent-third-nongrowing-predecessor-review-v1",
  status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",
  passed:checks.length,failed:0,findings_count:findings.length,
  packet:pin(input.packet_text),transfer:pin(input.transfer_text),
  prior_reviews:{parent:input.expected.parent_review,parent_checks:1229,parent_findings:25,rank:input.expected.rank_review,rank_checks:1766,rank_findings:25,reexecuted:false},
  full_endpoint_table:[{module:gm.module,endpoint:gm.endpoints[0].name,arguments:8,source:pin(gs),audit:pin(ga),complete_public_header:gd.header},{module:am.module,endpoint:am.endpoints[0].name,arguments:24,source:pin(as),audit:pin(aa),complete_public_header:ad.header}],
  independent_certificate:{root:cert.root,node_count:33,edge_count:32,max_rank:6,all_reachable:true,nodes:computed},
  correlated_rows:{complete_immediate:ci.complete_immediate,remaining_quadruples:quads},
  same_witness_extension:{retained_records:retained,guards,old_domain:pd.domain,new_domain:ad.domain,api_headers:apiTable},
  checks,findings,
  reviewer_history_artifact:pin(input.reviewer_history_text),reviewer_history:[{kind:"reviewer_only_parameter_name_correction",prior_error:"The checker expected the callee width theorem to name its time parameter t; the exact accepted API names it K.",correction:"Compare the complete accepted K-parameter statement, preserving the actual t application check.",authoritative_source_changed:false},{kind:"reviewer_only_implicit_binder_extraction",prior_error:"The generic declaration parser only accepts explicit parentheses and rejected accepted checkedRows_closed implicit curly binders.",correction:"Bind complete accepted API headers directly from their exact assignment boundary, allowing both direct term proofs and by proofs; public target parsing is unchanged.",authoritative_source_changed:false}],
  qualification:{source_changed:false,audit_changed:false,host:0,native:0,provider_original:0,controller:0,refs:0,main:0,no_global_realizability_claim:true,complete_inputs_embedded:true,individual_original_packet_members_read_via_complete_packet:true,new_review_artifact_creates_and_full_readbacks_recorded_separately:true}
 };
};
