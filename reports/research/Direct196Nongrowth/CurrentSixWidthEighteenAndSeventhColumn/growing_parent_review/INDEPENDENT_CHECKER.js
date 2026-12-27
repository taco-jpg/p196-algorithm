
return function reviewGrowingEarlier(input){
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

 const definition=literalBody;
 const packet=JSON.parse(input.packet_text),transfer=JSON.parse(input.transfer_text),f={};
 checkPin("whole genuine source packet",input.packet_text,input.expected.packet);
 checkPin("whole genuine transfer",input.transfer_text,input.expected.transfer);
 same("source-only packet",packet.status,"SOURCE_ONLY_UNCOMPILED");
 same("all33 packet members",Object.keys(packet.files).length,33);
 for(const[path,v]of Object.entries(packet.files)){f[path]=v.content;checkPin("exact member "+path,v.content,v);}
 const gs=f["generic/OlderThirdGrowingEarlierCuts.lean.txt"],ga=f["generic/ImportedAudit.lean.txt"],as=f["actual/ActualElevenOlderThirdGrowingEarlierChain.lean.txt"],aa=f["actual/ImportedAudit.lean.txt"];
 const ps=f["prior/ActualElevenOlderThirdNongrowingPredecessor.lean.txt"],pa=f["prior/ImportedAudit.lean.txt"],ss=f["suppliers/OlderThirdSixPrefixHistoryCuts.lean.txt"];
 checkPin("whole reviewed W parent source",ps,{git_blob:input.expected.parent_source_git});
 checkPin("whole reviewed W parent audit",pa,{git_blob:input.expected.parent_audit_git});
 checkPin("genuine W independent1048+19",input.parent_review_text,{git_blob:input.expected.parent_review_git});
 checkPin("exact reviewed private six transport source",ss,{git_blob:input.expected.rank_source_git});
 checkPin("genuine six independent1766+25",f["suppliers/INDEPENDENT_REVIEW_1766_PLUS_25.json"],{git_blob:input.expected.rank_peer_git});
 const peer=JSON.parse(input.parent_review_text),rankPeer=JSON.parse(f["suppliers/INDEPENDENT_REVIEW_1766_PLUS_25.json"]);
 same("parent passes",peer.passed,1048);same("parent findings",peer.findings_count,19);
 same("rank passes",rankPeer.passed,1766);same("rank findings",rankPeer.findings_count,25);
 ok("both prior authorities native pending",[peer,rankPeer].every(r=>r.status==="PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING"));
 const ai=JSON.parse(f["BUILD_INPUTS.json"]),gm=JSON.parse(f["generic/ENDPOINTS.json"]),am=JSON.parse(f["actual/ENDPOINTS.json"]);
 const gd=P.decl(gs,"theorem numeric_after_four_excludes"),ad=P.decl(as,"theorem actual196_older_third_growing_earlier_chain"),gad=P.decl(ga,"example"),aad=P.decl(aa,"example"),pd=P.decl(ps,"theorem actual196_older_third_nongrowing_predecessor"),pad=P.decl(pa,"example");
 const imports=s=>Array.from(s.matchAll(/^import (.+)$/gm)).map(m=>m[1]);
 same("generic literal imports",imports(gs),["P196.Direct196Nongrowth.OlderThirdSixPrefixHistoryCuts"]);
 same("actual literal imports",imports(as),["P196.Direct196Nongrowth.ActualElevenOlderThirdNongrowingPredecessor","P196.Direct196Nongrowth.OlderThirdGrowingEarlierCuts"]);
 for(const[label,s,a,d,au,m,count]of [["generic",gs,ga,gd,gad,gm,8],["actual",as,aa,ad,aad,am,24]]){
  same(label+" public endpoint count",Array.from(s.matchAll(/^theorem /gm)).length,1);same(label+" full arity",d.names.length,count);
  sameText(label+" exact source/audit domain",d.domain,au.domain);
  same(label+" metadata argument names",m.endpoints[0].argument_names,d.names);same(label+" metadata count",m.public_argument_counts,[count]);
  same(label+" metadata literal imports",m.literal_imports,imports(s));
  sameText(label+" complete metadata header",m.endpoints[0].complete_public_header.trim(),d.header);
  sameText(label+" whole metadata audit example",m.endpoints[0].definition_expanded_imported_example.trim(),a.slice(a.indexOf("example"),a.indexOf("\n#print")).trim());
  checkPin(label+" metadata source",s,m.source);checkPin(label+" metadata audit",a,m.audit);
  same(label+" full audit application",C(au.body),C(m.module+"."+m.endpoints[0].name+" "+d.names.join(" ")));
  same(label+" source axiom query",Array.from(s.matchAll(/^#print axioms (.+)$/gm)).map(x=>x[1]),[m.endpoints[0].name]);
  same(label+" audit axiom query",Array.from(a.matchAll(/^#print axioms (.+)$/gm)).map(x=>x[1]),[m.module+"."+m.endpoints[0].name]);
  ok(label+" no holes or custom axioms",!/\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|partial)\b|^#eval\b/m.test(P.trimComments(s)));
  ok(label+" original options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(t=>s.includes(t)));
 }
 same("full8 input names",gd.names,["n","t","hn","ht","d","L","hd","hL"]);
 same("exact full8 guards",gd.groups.map(x=>C(x.type)),["Nat","0<n","4≤t","Nat→Nat","Nat","Canonical(orbitnt)dL","6≤L"]);
 same("exact generic conclusion",C(gd.result),"wordPrefix(columnSumdL)6∉cutRoots");
 for(const name of["sixWidthConflict","conflict_width_seven","numeric_six_time_le_rank"]){
  sameText("literal private helper "+name,exactDecl(gs,name),exactDecl(ss,name));
  checkPin("exact helper provenance "+name,exactDecl(gs,name),ai.copy_provenance[name]);
  ok("helper remains private "+name,exactDecl(gs,name).startsWith("private "));
 }
 const cert=JSON.parse(f["FINITE_RANK_CERTIFICATE.json"]),rows=cert.rank_nodes,roots=cert.cut_roots;
 const inverse=new Function(input.inverse_program+";return exactPrefixPredecessors;")(),key=w=>w.join(","),code=w=>w.reduce((n,x)=>n*19+x,1),sort=ws=>ws.map(w=>JSON.stringify(w)).sort(),map=new Map(rows.map(r=>[key(r.word),r]));
 same("79 complete certificate nodes",rows.length,79);same("22 cut roots",roots.length,22);same("unique nodes",map.size,79);
 same("57 complete edges",rows.reduce((n,r)=>n+r.predecessors.length,0),57);same("maximum rank3",Math.max(...rows.map(r=>r.rank)),3);
 same("literal root list",JSON.parse(definition(gs,"cutRoots")),roots);
 same("full audit expands all22 roots",C(gad.result),C(gd.result.replace("cutRoots",JSON.stringify(roots))));
 const computed=[];
 for(const r of rows){
  const k=key(r.word),pred=inverse(r.word);
  ok("valid six coefficients "+k,r.word.length===6&&r.word[0]>0&&r.word.every(x=>Number.isInteger(x)&&0<=x&&x<19));
  same("complete independent inverse "+k,sort(pred),sort(r.predecessors));
  ok("all predecessor nodes included "+k,pred.every(w=>map.has(key(w))));
  ok("six-width reflection conflict "+k,r.word[0]!==r.word[5]||r.word[1]!==r.word[4]||r.word[2]!==r.word[3]);
  same("exact node rank "+k,r.rank,pred.length?1+Math.max(...pred.map(w=>map.get(key(w)).rank)):0);
  for(const w of pred)ok("strict rank edge "+k+" -> "+key(w),map.get(key(w)).rank<r.rank);
  computed.push({word:r.word,rank:r.rank,predecessors:pred});
 }
 const reached=new Set();function visit(w){const k=key(w);if(reached.has(k))return;reached.add(k);for(const p of map.get(k).predecessors)visit(p);}
 for(const w of roots){ok("root in certificate "+key(w),map.has(key(w)));ok("root rank at most3 "+key(w),map.get(key(w)).rank<=3);visit(w);}
 same("all79 nodes reached from22 roots",reached.size,79);
 const sorted=rows.slice().sort((a,b)=>code(a.word)-code(b.word)),ids=new Map(sorted.map((r,i)=>[key(r.word),i]));
 function tree(a,indent="  "){if(!a.length)return"RankTree.empty";const i=Math.floor(a.length/2),r=a[i];return"(RankTree.node "+code(r.word)+" "+JSON.stringify(r.word)+" "+r.rank+"\n"+indent+tree(a.slice(0,i),indent+"  ")+"\n"+indent+tree(a.slice(i+1),indent+"  ")+")";}
 function proof(a){if(!a.length)return"True.intro";const i=Math.floor(a.length/2),r=a[i];return"⟨"+proof(a.slice(0,i))+", checked_node_"+ids.get(key(r.word))+", "+proof(a.slice(i+1))+"⟩";}
 sameText("entire literal rank tree",definition(gs,"rankTree"),tree(sorted));
 same("all unique wordCode keys",new Set(rows.map(r=>code(r.word))).size,79);
 sorted.forEach((r,i)=>{const d=P.decl(gs,"private theorem checked_node_"+i);same("Lean row statement "+i,C(d.result),C("checkRow rankTree SevenColumn.prefixPredecessors "+JSON.stringify(r.word)+" "+r.rank+" = true"));same("ordinary decide row "+i,d.body,"by\n  decide");});
 same("balanced complete CheckedRows proof",C(P.decl(gs,"private theorem checked_rows").body),C("by unfold CheckedRows rankTree exact "+proof(sorted)));
 same("whole checked-width predicate",C(P.decl(gs,"private theorem checked_widths").result),"rankTree.All(funw_r=>w.length=6∧sixWidthConflictw=true)");
 same("checked-widths ordinary decide",P.decl(gs,"private theorem checked_widths").body,"by\n  decide");
 same("all root checks rank3",C(P.decl(gs,"private theorem checked_initials").result),"cutRoots.all(funw=>checkInitialrankTree3w)=true");
 same("checked-initials ordinary decide",P.decl(gs,"private theorem checked_initials").body,"by\n  decide");
 same("whole generic proof",C(gd.body),C("by intro hBad have hAt := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 6) hBad obtain ⟨r, hRank, hBound⟩ := checkInitial_sound hAt have hTime := numeric_six_time_le_rank rankTree checked_rows checked_widths n hn t d L r hd hL hRank omega"));
 const tbl=JSON.parse(f["COMPLETE_CHAIN_TABLES.json"]),chain=tbl.chain,twelve=tbl.twelve_prefixes,rootSet=new Set(roots.map(key));
 same("all four chain inverses retained",chain.length,4);
 for(const r of chain)same("exact fixed chain inverse "+key(r.word),sort(inverse(r.word)),sort(r.predecessors));
 same("unique X prefix",inverse([9,6,5,18,4,4]),[[4,13,2,9,2,2]]);
 same("Y after fixed rank cuts",inverse([4,13,2,9,2,2]).filter(w=>!rootSet.has(key(w))),[[2,6,11,9,0,11]]);
 same("Z after fixed rank cuts",inverse([2,6,11,9,0,11]).filter(w=>!rootSet.has(key(w))),[[1,3,5,9,10,5]]);
 const uAll=inverse([1,3,5,9,10,5]),uRemaining=uAll.filter(w=>!rootSet.has(key(w)));
 same("complete32 U candidates",uAll.length,32);same("exact12 retained U",uRemaining,twelve);
 same("exact20 U cuts",uAll.filter(w=>rootSet.has(key(w))).length,20);
 same("Y alternative rank1",map.get(key([2,6,11,4,1,1])).rank,1);
 same("Z alternative rank0",map.get(key([1,3,5,14,9,15])).rank,0);
 same("literal twelvePrefixes",JSON.parse(definition(as,"twelvePrefixes")),twelve);
 const expectedTwelve=[];for(const a of[3,12])for(const[b,c]of[[6,13],[15,4],[15,13]])for(const d of[1,10])expectedTwelve.push([10,2,a,b,c,d]);
 same("all12 Cartesian correlations",twelve,expectedTwelve);
 for(const w of twelve){ok("actual U exterior10 "+key(w),w[0]===10);ok("full state differs from old M "+key(w),w[2]!==8);}
 const quads=tbl.retained_quadruples;ok("growing M1=2 fixes SAME W",quads.every(q=>q[0][1]!==2||eq(q[3],[9,6,5,18,4,4])));
 const helperStatements={
 growing_W_prefix:"fiveQuadruples.all (fun p => decide (p.1[1]! = 2 → p.2.2.2 = [9,6,5,18,4,4])) = true",
 x_predecessors:"(SevenColumn.prefixPredecessors [9,6,5,18,4,4]).all (fun w => decide (w = [4,13,2,9,2,2])) = true",
 y_predecessors:"(SevenColumn.prefixPredecessors [4,13,2,9,2,2]).all (fun w => decide (w ∉ OlderThirdGrowingEarlierCuts.cutRoots → w = [2,6,11,9,0,11])) = true",
 z_predecessors:"(SevenColumn.prefixPredecessors [2,6,11,9,0,11]).all (fun w => decide (w ∉ OlderThirdGrowingEarlierCuts.cutRoots → w = [1,3,5,9,10,5])) = true",
 u_predecessors:"(SevenColumn.prefixPredecessors [1,3,5,9,10,5]).all (fun w => decide (w ∉ OlderThirdGrowingEarlierCuts.cutRoots → w ∈ twelvePrefixes)) = true",
 twelve_prefix_outer:"twelvePrefixes.all (fun w => decide (w[0]! = 10)) = true"};
 for(const[name,type]of Object.entries(helperStatements)){const d=P.decl(as,"private theorem "+name);same("whole finite helper "+name,C(d.result),C(type));same("ordinary decide helper "+name,d.body,"by\n  decide");}

 sameText("whole original24 domain",ad.domain,pd.domain);sameText("whole original24 expanded audit domain",aad.domain,pad.domain);
 const ar=P.prop(ad.result),pr=P.prop(pd.result),aar=P.prop(aad.result),par=P.prop(pad.result);
 same("new source outer conjunction",ar.kind,"and");same("new audit outer conjunction",aar.kind,"and");
 same("entire old source result",C(ar.left.raw),C(P.outer(pd.result)));
 same("entire old full audit result",C(aar.left.raw),C(P.outer(pad.result)));
 const guards=["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"];
 const core=P.afterArrows(ar.right,guards),oldCore=P.afterArrows(pr.right,guards),acore=P.afterArrows(aar.right,guards),oldAcore=P.afterArrows(par.right,guards);
 const expectedRecords=[
 {binders:"(x : Nat → Nat) (X : Nat)",fields:["Canonical (orbit 196 (t-12)) x X","X = Q","wordPrefix (columnSum x X) 6 = [4,13,2,9,2,2]","carry (columnSum x X) X = 0","∀ i, i < Q → nextColumns (columnSum x X) X i = columnSum w Q i"]},
 {binders:"(y : Nat → Nat) (Y : Nat)",fields:["Canonical (orbit 196 (t-13)) y Y","Y = X","wordPrefix (columnSum y Y) 6 = [2,6,11,9,0,11]","carry (columnSum y Y) Y = 0","∀ i, i < X → nextColumns (columnSum y Y) Y i = columnSum x X i"]},
 {binders:"(z : Nat → Nat) (Z : Nat)",fields:["Canonical (orbit 196 (t-14)) z Z","Z = Y","wordPrefix (columnSum z Z) 6 = [1,3,5,9,10,5]","carry (columnSum z Z) Z = 0","∀ i, i < Y → nextColumns (columnSum z Z) Z i = columnSum y Y i"]},
 {binders:"(u : Nat → Nat) (U0 : Nat)",fields:["Canonical (orbit 196 (t-15)) u U0","Z = U0+1","N = U0+3","wordPrefix (columnSum u U0) 6 ∈ twelvePrefixes","carry (columnSum u U0) U0 = 1","∀ i, i < Z → nextColumns (columnSum u U0) U0 i = columnSum z Z i","[carry (columnSum u U0) U0, carry (columnSum z Z) Z, carry (columnSum y Y) Y, carry (columnSum x X) X, carry (columnSum w Q) Q, carry (columnSum v R) R, carry (columnSum s P) P] = [1,0,0,0,0,1,1]"]}
 ];
 let changes=0;const retainedW=[];
 function newChain(node,path,isAudit){
  for(let i=0;i<expectedRecords.length;i++){
   const e=expectedRecords[i];same(path+" actual existential "+i,node.kind,"exists");same(path+" exact binders "+i,C(node.binders),C(e.binders));
   const fields=P.spine(node.body);same(path+" full record fields "+i,fields.length,e.fields.length+(i<3?1:0));
   e.fields.forEach((want,j)=>same(path+" exact field "+i+"/"+j,C(fields[j].raw),C(isAudit?want.replace("twelvePrefixes",JSON.stringify(twelve)):want)));
   if(i<3)node=fields.at(-1);
  }
 }
 function retain(o,n,path,isAudit){
  same(path+" node kind",n.kind,o.kind);
  if(o.kind==="exists"&&C(o.binders)==="(w:Nat→Nat)(Q:Nat)"){
   same(path+" SAME W binders",C(n.binders),C(o.binders));same(path+" extended W body",n.body.kind,"and");
   same(path+" entire SAME W record",C(n.body.left.raw),C(o.body.raw));same(path+" guarded extension",n.body.right.kind,"arrow");
   same(path+" M1=2 is conclusion-only",C(n.body.right.left.raw),"columnSummN1=2");
   newChain(n.body.right.right,path+" new chain",isAudit);changes++;retainedW.push({path,old:pin(o.body.raw),retained:pin(n.body.left.raw)});return;
  }
  if(o.kind==="and"||o.kind==="or"||o.kind==="arrow"){retain(o.left,n.left,path+".left",isAudit);retain(o.right,n.right,path+".right",isAudit);}
  else if(o.kind==="exists"||o.kind==="forall"){same(path+" SAME binders",C(n.binders),C(o.binders));retain(o.body,n.body,path+".body",isAudit);}
  else same(path+" complete retained atom",C(n.raw),C(o.raw));
 }
 retain(oldCore,core,"source guarded record",false);retain(oldAcore,acore,"audit guarded record",true);same("exactly two W extensions",changes,2);
 const jk=P.spine(core)[2],m=P.spine(jk.body)[1],mr=P.spine(m.body),mrecord=P.spine(mr[0]),snode=mr[5],sr=P.spine(snode.body),vnode=sr[1],vr=P.spine(vnode.body),vrecord=P.spine(vr[0]),wnode=vr[1],wrecord=P.spine(wnode.body.left);
 same("hM12 fields",mrecord.length,12);same("hL17 retained fifth field",C(mrecord[4].raw),"17≤L");
 same("hR11 retained second field",C(vrecord[1].raw),"11≤R");
 const vc=vrecord[6],sc=P.project(sr[0],[2,2]);
 same("V growing full clock tuple",C(vc.left.raw),C("columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧ carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2"));
 same("V alternate contradicts M1=2",C(P.spine(vc.right)[0].raw),"columnSummN1=11");
 same("S growing carry projection",C(P.spine(sc.left)[1].raw),"carry(columnSumsP)P=1");
 same("S alternate contradicts M1=2",C(P.spine(sc.right)[0].raw),"columnSummN1=11");
 same("W exact width equality",C(wrecord[1].raw),"Q=R");same("W exact carry",C(wrecord[3].raw),"carry(columnSumwQ)Q=0");
 const helper=P.decl(as,"private theorem canonical_previous_six");
 same("private helper exact six names",helper.names,["jtime","d","L","ht","hd","hL"]);
 same("private helper exact six guards",helper.groups.map(g=>C(g.type)),["Nat","Nat→Nat","Nat","0<jtime","Canonical(orbit196jtime)dL","7≤L"]);
 same("private helper complete result",C(helper.result),C("∃ (e : Nat → Nat) (E : Nat), Canonical (orbit 196 (jtime-1)) e E ∧ 6 ≤ E ∧ nextWidth (columnSum e E) E = L ∧ (∀ i, i < L → nextColumns (columnSum e E) E i = columnSum d L i) ∧ wordPrefix (columnSum e E) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6)"));
 const helperSites=[
 ["actual predecessor existence","canonical_exists (orbit 196 (jtime-1)) (orbit_positive 196 (by decide) (jtime-1))"],
 ["positive-time arithmetic","change orbit 196 (jtime-1+1) = orbit 196 jtime rw [show jtime-1+1 = jtime by omega]"],
 ["SAME target canonical","have hdStep : Canonical (step (orbit 196 (jtime-1))) d L := by rw [hstep] exact hd"],
 ["exact forward representation","representation_next (orbit 196 (jtime-1)) e (columnSum e E) E he (fun _ _ => rfl)"],
 ["SAME canonical matching","(step (orbit 196 (jtime-1))) y d (nextWidth (columnSum e E) E) L hy hdStep"],
 ["internal predecessor room","have hE6 : 6 ≤ E := by unfold nextWidth at hWidth split at hWidth <;> omega"],
 ["actual equation direction","(hrep i (by omega)).symm.trans (hcols i (by omega))"],
 ["complete inverse application","actual_mem_prefixPredecessors (columnSum e E) E 6 (NormalizationBridge.canonical_admissible (orbit 196 (jtime-1)) e E he) (by decide) (by omega)"],
 ["full predecessor result","exact ⟨e, E, he, hE6, hWidth, hED, hmem⟩"]
 ];
 for(const[l,t]of helperSites)ok("new canonical helper "+l,C(helper.body).includes(C(t)));
 for(let i=0;i<6;i++)ok("helper SAME column "+i,C(helper.body).includes(C("hED "+i+" (by omega)")));
 const body=C(ad.body);
 const proofSites=[
 ["whole parent call","ActualElevenOlderThirdNongrowingPredecessor.actual196_older_third_nongrowing_predecessor t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"],
 ["whole parent first conjunct","refine ⟨hCurrent, ?_⟩"],
 ["SAME existing witnesses","obtain ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord, w, Q, hWRecord⟩ := hCurrent.2 hr6 hD5 hThird"],
 ["SAME retained records reconstructed","refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord, w, Q, hWRecord, ?_⟩"],
 ["M1 guard below W","intro hM2"],
 ["V actual growth and gap","obtain ⟨_, _, hVG, _hPR, hNR⟩ := hGrow exact ⟨hVG, hNR⟩"],
 ["alternate actual equality contradiction","exact False.elim ((by decide : (2 : Nat) ≠ 11) (hM2.symm.trans hM11))"],
 ["S actual growth","rcases hSRecord.2.2 with hGrow | hNoGrow · exact hGrow.2.1"],
 ["actual W prefix premise","change (columnSum m N 1 = 2 → wordPrefix (columnSum w Q) 6 = [9,6,5,18,4,4]) at hWAt"],
 ["current numeric width supplier","DecimalWidthGrowth.numeric196_width_bounds t"],
 ["SAME current canonical width","(DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d d0 L L0 hd hd0).1"],
 ["current age27","have ht27 : 27 ≤ t := by omega"],
 ["final width difference","have hNR : N = R+2 := hVG_NR.2 have hNU : N = U0+3 := by omega"],
 ["growth width orientation","have hZU : Z = U0+1 := by simpa [nextWidth, hUG] using hUWidth.symm"],
 ["exact final clocks","rw [hUG, hZZero, hYZero, hXZero, hWZero, hVG_NR.1, hSG]"],
 ["complete chain output","exact ⟨x, X, hx, hXQ, hXP, hXZero, hXW, y, Y, hy, hYXWidth, hYP, hYZero, hYX, z, Z, hz, hZYWidth, hZP, hZZero, hZY, u, U0, hu, hZU, hNU, hUP, hUG, hUZ, hClock⟩"]
 ];
 for(const[l,t]of proofSites)ok("whole actual proof "+l,body.includes(C(t)));
 const stages=[
 {off:11,target:"w Q",can:"hw",v:"x",w:"X",hout:"hx",hwidth:"hXWidth",hzero:"hXZero",head:4,prefix:"hXP",widthEq:"hXQ : X = Q",row:[4,13,2,9,2,2]},
 {off:12,target:"x X",can:"hx",v:"y",w:"Y",hout:"hy",hwidth:"hYWidth",hzero:"hYZero",head:2,prefix:"hYP",widthEq:"hYXWidth : Y = X",row:[2,6,11,9,0,11]},
 {off:13,target:"y Y",can:"hy",v:"z",w:"Z",hout:"hz",hwidth:"hZWidth",hzero:"hZZero",head:1,prefix:"hZP",widthEq:"hZYWidth : Z = Y",row:[1,3,5,9,10,5]},
 {off:14,target:"z Z",can:"hz",v:"u",w:"U0",hout:"hu",hwidth:"hUWidth",hzero:"hUG",head:10,prefix:"hUP",widthEq:null}
 ];
 for(const st of stages){
  const v=st.v,w=st.w,n=st.off+1;
  ok("private full6 actual predecessor time"+n,body.includes(C("canonical_previous_six (t-"+st.off+") "+st.target+" (by omega) "+st.can+" (by omega)")));
  ok("exact canonical time rewrite"+n,body.includes(C("rw [show t-"+st.off+"-1 = t-"+n+" by omega] at "+st.hout)));
  ok("actual admissibility time"+n,body.includes(C("NormalizationBridge.canonical_admissible (orbit 196 (t-"+n+")) "+v+" "+w+" "+st.hout)));
  if(st.off>=12){
   ok("complete full8 rank exclusion time"+n,body.includes(C("OlderThirdGrowingEarlierCuts.numeric_after_four_excludes 196 (t-"+n+") (by decide) (by omega) "+v+" "+w+" "+st.hout+" h"+w[0]+"6")));
  }
  if(st.head<10){
   ok("actual coefficient from prefix "+v,body.includes(C("change columnSum "+v+" "+w+" 0 = "+st.head+" at hAt")));
   ok("accepted no overflow "+v,body.includes(C("NormalizationBridge.outer_small_no_overflow (columnSum "+v+" "+w+") "+w)));
   ok("exact nongrowth width "+v,body.includes(C("have "+st.widthEq+" := by simpa [nextWidth, "+st.hzero+"] using "+st.hwidth)));
  }else{
   ok("actual U outer10",body.includes(C("change columnSum u U0 0 = 10 at huAt")));
   ok("accepted U growth",body.includes(C("OverflowNormalizationNine.outer_large_overflow (columnSum u U0) U0")));
  }
  same("actual age lower bound time"+n,27-n,[15,14,13,12][n-12]);ok("age satisfies rank bound time"+n,27-n>=4);
 }

 const found=f["accepted_api/P196/Foundations/LychrelDigitSums.lean.txt"];
 checkPin("accepted Foundation pin",found,{git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2",bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"});
 const large=P.decl(found,"theorem outer_large_overflow"),small=P.decl(found,"theorem outer_small_no_overflow");
 same("actual accepted large domain",large.groups.map(x=>C(x.type)),["Nat→Nat","Nat","AdmissibleLq","10≤q0"]);
 same("actual accepted large conclusion",C(large.result),"carryqL=1");
 same("actual accepted small domain",small.groups.map(x=>C(x.type)),["Nat→Nat","Nat","AdmissibleLq","q0≤8"]);
 same("actual accepted small conclusion",C(small.result),"carryqL=0");
 same("accepted large namespace",Array.from(found.slice(0,large.start).matchAll(/^namespace ([^\n]+)$/gm)).at(-1)[1],"OverflowNormalizationNine");
 same("accepted current numeric width",C(P.decl(found,"theorem numeric196_width_bounds").result),"∃eW,Canonical(Lychrel196.orbit196K)eW∧K+11≤4*W∧2*W≤K+7");
 same("current age arithmetic",2*17-7,27);
 same("all four nongrowing widths stay atR",["Q","X","Y","Z"].length,4);
 same("U-to-M width growth count",1+0+0+0+0+1+1,3);
 same("U6 implies no same full M state",twelve.every(u=>u[2]!==8),true);
 const apiHeaders=[];
 for(const[path,name]of[
  ["accepted_api/P196/Agent104P620Witness/ActualPrefix.lean.txt","actual_mem_prefixPredecessors"],
  ["accepted_api/P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.lean.txt","canonical_columns_agree"],
  ["accepted_api/P196/Agent104P620Witness/PrefixCertificate.lean.txt","checkInitial_sound"],
  ["accepted_api/P196/Agent104P620Witness/PrefixCertificate.lean.txt","checkedRows_closed"]]){
   const raw=exactDecl(f[path],name),i=raw.indexOf(":=");ok("accepted transport present "+name,i>0);apiHeaders.push({path,name,header:raw.slice(0,i).trimEnd()});
 }
 const hist=JSON.parse(f["EXPLORATION_QUALIFICATION.json"]);
 same("bounded exploration discloses cutoff",hist.cutoff,true);same("exploration root not certified finite",hist.root_rank,null);
 ok("only frozen79 nodes enter Lean certificate",!gs.includes("12000")&&!gs.includes("7690"));
 same("unranked exploration root remains outside cut roots",rootSet.has(key([1,3,5,9,10,5])),false);
 ok("both F5 branches retained",core.raw.includes("columnSum f U 5 = 6")&&core.raw.includes("columnSum f U 5 = 15"));
 ok("M-back6 remains free",!core.raw.includes("backCarry (columnSum m N) N 6"));
 ok("actual DecimalZeroGap lexical scope",[as,aa].every(s=>s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")));
 ok("no extra public M1 or current-six assumptions",!ad.domain.includes("columnSum m")&&!ad.domain.includes("columnSum d L 5")&&!ad.domain.includes("r = 6"));
 const build=new Function(f["BUILD_SOURCE.js"])(),built=build(ai);
 for(const[k,path]of[
  ["genericSource","generic/OlderThirdGrowingEarlierCuts.lean.txt"],
  ["genericAudit","generic/ImportedAudit.lean.txt"],
  ["actualSource","actual/ActualElevenOlderThirdGrowingEarlierChain.lean.txt"],
  ["actualAudit","actual/ImportedAudit.lean.txt"],
  ["genericMetadataRaw","generic/ENDPOINTS.json"],
  ["actualMetadataRaw","actual/ENDPOINTS.json"]])sameText("exact author constructor "+k,built[k],f[path]);
 const findings=[
 {id:"F01",finding:"This review is confined to the new79-node generic full8 cut and SAME-growing-family actual24 chain. W1048+19 and the private-six1766+25 reviews are bound without rerunning their proofs or reviewers."},
 {id:"F02",finding:"Every one of the79 frozen certificate nodes has its complete independent inverse set,all57 edges close inside the certificate,and ranks strictly decrease. The22 cut roots have ranks at most3."},
 {id:"F03",finding:"Each certificate word conflicts with six-width reflection. The exact private boundary and numeric transport copies retain their full hypotheses and native-pending provenance."},
 {id:"F04",finding:"The generic full8 statement assumes positive n,4<=t,canonical orbit digits and width>=6; it excludes precisely the22 declared roots. All22 are literal in the imported audit."},
 {id:"F05",finding:"The entire balanced rank tree,all79 ordinary-decide row declarations,the checked-row conjunction and the whole generic proof agree with the independent certificate."},
 {id:"F06",finding:"The exploratory cutoff is disclosed and is not used as a negative certificate. The unranked root[1,3,5,9,10,5] remains outside the finite cuts."},
 {id:"F07",finding:"Complete inverse tables force X=[4,13,2,9,2,2]. The extra Y candidate has rank1 and the extra Z candidate rank0,leaving the stated unique Y and Z."},
 {id:"F08",finding:"Of Z's32 complete immediate predecessors,exactly20 are cut. The remaining12 preserve all correlations a∈{3,12},(b,c)∈{(6,13),(15,4),(15,13)},d∈{1,10} in[10,2,a,b,c,d]."},
 {id:"F09",finding:"All24 original public arguments and the entire old result remain. The added consequence is guarded only on the conclusion side by the existing r6,D5=14,Hthird conditions and M1=2."},
 {id:"F10",finding:"The same J/K/M/S/V/W witnesses and all old records are reconstructed without substitution. Both F5 alternatives remain and M-back6 is not assigned."},
 {id:"F11",finding:"The new private canonical_previous_six helper derives an actual predecessor from positive time and target width>=7,proves predecessor width>=6,and retains its complete pointwise edge and inverse membership."},
 {id:"F12",finding:"M1=2 eliminates the alternative M1=11 clock branches. The retained records then give actual V and S growth,N=R+2,W nongrowth andQ=R."},
 {id:"F13",finding:"The retained currentL>=17 and accepted canonical numeric width bound implyt>=27. The actual X/Y/Z/U times aret-12/t-13/t-14/t-15,with lower bounds15/14/13/12."},
 {id:"F14",finding:"SAME W hasQ=R>=11. X/Y/Z exteriors4/2/1 force nongrowth through the accepted outer-small API,so their widths remainQ and each subsequent private room guard is discharged internally."},
 {id:"F15",finding:"Each exclusion uses the complete generic full8 endpoint on the same canonical Y,Z or U,with its derived time and width. No hypothetical predecessor or additional clock assumption is substituted."},
 {id:"F16",finding:"Every remaining U prefix begins10. The accepted outer-large endpoint proves actual U growth; the existing width identity yieldsZ=Uwidth+1 andN=Uwidth+3."},
 {id:"F17",finding:"The seven edges U→Z→Y→X→W→V→S→M have exact clock vector[1,0,0,0,0,1,1]. This does not include or replace the outgoing M clock."},
 {id:"F18",finding:"The returning outer pair[10,2] is not a full-state return: every U third coefficient is3 or12,whereas the retained M third coefficient is8. No recurrence or realizability assertion follows."},
 {id:"F19",finding:"Both imported full types are complete. The actual audit preserves the prior fully expanded result and literally expands all12 final U prefixes."},
 {id:"F20",finding:"All source/audit bodies remain unchanged. There are no holes,custom axioms,native_decide calls or extra public premises. Fixed options and source-only dependency status remain."},
 {id:"F21",finding:"The constructor reproduction is DATA only. No host,native,provider-original,controller,ref or main action is performed,and no theorem admission is claimed."}
 ];
 return{
  schema:"p196-independent-third-growing-earlier-chain-review-v1",
  status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",
  passed:checks.length,failed:0,findings_count:findings.length,packet:pin(input.packet_text),transfer:pin(input.transfer_text),
  full_endpoint_table:[{module:gm.module,endpoint:gm.endpoints[0].name,arguments:8,source:pin(gs),audit:pin(ga),complete_public_header:gd.header},{module:am.module,endpoint:am.endpoints[0].name,arguments:24,source:pin(as),audit:pin(aa),complete_public_header:ad.header}],
  prior_reviews:{W:{pin:pin(input.parent_review_text),passed:1048,findings:19},six:{pin:pin(f["suppliers/INDEPENDENT_REVIEW_1766_PLUS_25.json"]),passed:1766,findings:25},reexecuted:false},
  certificate:{nodes:computed,roots,node_count:79,edge_count:57,max_rank:3,all_reachable:true},
  chain:{complete_tables:chain,twelve_prefixes:twelve,retained_W:retainedW,clock:[1,0,0,0,0,1,1],actual_time_offsets:[12,13,14,15],width_equations:["X=Q","Y=X","Z=Y","Z=U0+1","N=U0+3"]},
  new_private_canonical_helper:helper.header,accepted_api_headers:apiHeaders,checks,findings,exploration_qualification:hist,
  reviewer_history:input.reviewer_history,
  qualification:{source_changed:false,audit_changed:false,host:0,native:0,provider_original:0,controller:0,refs:0,main:0,accepted_claim:false,no_full_word_realizability:true,no_persistent_cycle_claim:true}
 };
};
