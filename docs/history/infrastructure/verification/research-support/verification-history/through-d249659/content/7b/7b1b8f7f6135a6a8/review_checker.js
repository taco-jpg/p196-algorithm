function reviewHighWidthTen(B,pin) {
 const I=B.I,P=JSON.parse(I.plan_text),Parent=JSON.parse(I.parent_plan_text),checks=[];
 const ck=(name,ok,detail)=>checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,""),id=p=>p.git_blob??p.blob;
 const samePin=(s,p)=>{const g=pin(s);return g.bytes===p.bytes&&g.sha256===p.sha256&&g.git_blob===id(p);};
 function strip(s){let out="",depth=0,line=false,quoted=false,esc=false;for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}if(quoted){out+=c;if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;out+=c;}else if(c==="-"&&n==="-"){line=true;out+="  ";i++;}else if(c==="/"&&n==="-"){depth=1;out+="  ";i++;}else out+=c;}return out;}
 const imports=s=>strip(s).split("\n").filter(l=>/^\s*import\s/.test(l)).flatMap(l=>l.trim().slice(7).trim().split(/\s+/));
 function header(s,n){const m=new RegExp("^theorem "+n+"\\b","m").exec(s);return m?s.slice(m.index,s.indexOf(":=",m.index)):null;}
 const source=strip(I.source),audit=strip(I.audit),ns="Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen";
 const names=["actual_two_two_four_three_nine_impossible","actual_four_four_eight_seven_nine_impossible","actual_sixteen_seventeen_thirteen_nine_width_at_least_ten"];
 const headers=[
 "theorem actual_two_two_four_three_nine_impossible (t : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d 9) (head : wordPrefix (columnSum d 9) 4=[2,2,4,3]) : False",
 "theorem actual_four_four_eight_seven_nine_impossible (t : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d 9) (head : wordPrefix (columnSum d 9) 4=[4,4,8,7]) : False",
 "theorem actual_sixteen_seventeen_thirteen_nine_width_at_least_ten (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,17,13,9]) : 10≤n"];
 const types=[
 "∀ (t : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d 9 → wordPrefix (columnSum d 9) 4=[2,2,4,3] → False",
 "∀ (t : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d 9 → wordPrefix (columnSum d 9) 4=[4,4,8,7] → False",
 "∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[16,17,13,9] → 10≤n"];
 ck("original packet exact",pin(B.packet_text).git_blob==="bb76a524c4e6b947cac97eb6043b83c44231b621");
 ck("original source selected pin",samePin(I.source,P.target.source)&&pin(I.source).git_blob==="cd93d8f26d449350e31c45b90e27323bd2e1a08f");
 ck("full3 audit selected pin",samePin(I.audit,P.target.audit)&&pin(I.audit).git_blob==="57ae1a190234a855118c635a7ff7064542308255");
 ck("source imports exact",eq(imports(I.source),P.target.imports));ck("audit only candidate import",eq(imports(I.audit),[P.target.module]));
 ck("three public declarations",(source.match(/^theorem /gm)??[]).length===3);ck("zero public predicates",!(source.match(/^def /gm)??[]).length&&P.target.predicate_count===0);
 ck("three full type audits",(audit.match(/^#check /gm)??[]).length===3);ck("no proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source));
 ck("fixed options",eq(source.split("\n").filter(l=>l.startsWith("set_option ")),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000"]));
 const printed=s=>[...s.matchAll(/^#print axioms ([^\s]+)/gm)].map(m=>m[1]);
 for(const [label,s]of [["source",source],["audit",audit]])ck(label+" prints exact3 endpoints",eq(printed(s),names.map(n=>ns+"."+n)));
 for(let i=0;i<3;i++){ck("complete public header "+names[i],norm(header(source,names[i])??"")===norm(headers[i]));ck("complete audit type "+names[i],norm(audit).includes(norm("#check (@"+ns+"."+names[i]+" : "+types[i]+")")));}
 ck("source-only native0",P.target.status==="SOURCE_ONLY_UNCOMPILED"&&P.target.object===null&&P.native_actions===0);

 ck("151 accepted providers",Object.keys(P.providers).length===151&&P.accepted_provider_count===151);
 ck("sole pending parent",Object.keys(P.pending_providers).length===1&&P.pending_provider_count===1);
 ck("152 providers and153 nodes",P.provider_count===152&&P.p196_graph_nodes===153);
 ck("whole151 inherited table",eq(P.providers,Parent.providers));
 ck("whole pending parent literal",eq(P.pending_providers[Parent.target.module],Parent.target));
 ck("parent remains uncompiled",P.pending_providers[Parent.target.module].object===null&&P.pending_providers[Parent.target.module].status==="SOURCE_ONLY_UNCOMPILED");
 ck("parent source exact",samePin(I.parent_source,Parent.target.source));ck("parent audit exact",samePin(I.parent_audit,Parent.target.audit));
 const peer=JSON.parse(B.parent_peer_map_text); ck("parent peer locator exact",pin(B.parent_peer_map_text).git_blob===I.parent_peer);
 ck("parent peer binds exact source/audit",peer.source.git_blob===id(Parent.target.source)&&peer.audit.git_blob===id(Parent.target.audit));
 ck("parent peer1010/0 remains source-only",peer.checks.passed===1010&&peer.checks.failed===0&&peer.status==="PASS_SOURCE_API_MATH_NATIVE_PENDING");
 ck("parent three-gate qualification retained",peer.qualifications.original_three_gate_qualification_retained===true);
 ck("parent13 earlier receipts qualification retained",peer.qualifications.thirteen_older_receipts_not_freshly_fetched===true);
 for(const k of ["provider_bindings","authority_tables","qualifications","duplicate_execution_correction"])ck("literal authority "+k,eq(P[k],Parent[k]));
 const sources={...B.provider_sources,[Parent.target.module]:I.parent_source,[P.target.module]:I.source},external=new Set();
 let actualEdges=0;const grammar=[];ck("all151 source bodies available",Object.keys(B.provider_sources).length===151);
 for(const[m,row]of Object.entries(P.providers)){
  const s=B.provider_sources[m],im=imports(s);
  ck("source identity "+m,samePin(s,row.source));ck("whole inherited row "+m,eq(row,Parent.providers[m]));
  ck("actual import list "+m,eq(im,row.imports));ck("actual graph row "+m,eq(im,P.graph[m]));
  for(const q of im){if(q.startsWith("P196."))actualEdges++;else external.add(q);}
  if(/\bby_contra\b/.test(strip(s)))grammar.push(m);
 }
 for(const[m,s]of [[Parent.target.module,I.parent_source],[P.target.module,I.source]]){
  const im=imports(s);ck("actual parent/target graph "+m,eq(im,P.graph[m]));
  for(const q of im){if(q.startsWith("P196."))actualEdges++;else external.add(q);}
 }
 ck("236 actual project edges",actualEdges===236&&P.project_import_edges===236);
 ck("external roots Lean and Std",eq([...external].sort(),["Lean","Std"])&&eq(P.standard_runtime_roots,["Lean","Std"]));
 ck("no imported provider by_contra definition",grammar.length===0,grammar);
 const order=P.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
 ck("153 unique ordered nodes",order.length===153&&pos.size===153&&eq([...order].sort(),Object.keys(sources).sort()));
 for(const[m,im]of Object.entries(P.graph))for(const q of im)if(q.startsWith("P196."))ck("dependency "+m+" ← "+q,pos.has(q)&&pos.has(m)&&pos.get(q)<pos.get(m));
 const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const q of(P.graph[m]??[]))if(q.startsWith("P196."))visit(q);}visit(P.target.module);
 ck("all153 nodes reachable",eq([...reached].sort(),Object.keys(sources).sort()));
 for(const[m,row]of Object.entries(I.suppliers)){ck("complete used supplier "+m,samePin(row.source,row.record.source));ck("used supplier literal row "+m,eq(row.record,P.providers[m]));}
 ck("16 complete defining API bodies",B.apis.length===16);
 for(const a of B.apis)ck("whole API "+a.name,B.provider_sources[a.module].includes(a.body)&&samePin(B.provider_sources[a.module],a.source));
 const highApi=B.apis.find(a=>a.name.endsWith(".actual_five_family_one_one_two_small_impossible"));
 ck("old1121 exact ownwidth5 and fourth<=1 guards",norm(highApi?.body??"").includes("(tLu:Nat)(d:Nat→Nat)(hL:5≤L)(hu:u≤1)(hd:Canonical(orbit196t)dL)(hp:wordPrefix(columnSumdL)4=[1,1,2,u]):False:="));
 ck("two private API declarations retained",eq(B.apis.filter(a=>a.private).map(a=>a.name).sort(),["Actual196TwoFourteenOuterOneZero.actual_five_family_one_one_two_small_impossible","Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission"]));

 const containChecks=[
 ["actual clock at own9","actual_width_four_positive t 9 d (by decide) can"],
 ["qualified actual predecessor","_root_.Direct196Overflow.ZeroGapASecondActual.previous_columns t 9 d positive can"],
 ["full four-column image","(image_four (columnSum r R) R 9 d (by decide) maps).trans head"],
 ["nongrowing derives same width9","have width : R=9 := by simpa [nextWidth,zero] using next"],
 ["growing derives own width8","have size : R+1=9 := by simpa [nextWidth,one] using next"],
 ["full nongrowing relation00","NoOverflow [a,b,c,v] (wordPrefix (columnSum r 9) 4) 0 0"],
 ["only A2 or A4","(pick : A=2 ∨ A=4)"],
 ["accepted growing frame","growing_four_frame A A (2*A) (2*A-1)"],
 ["first low carry normalized","change (q 0+0)/10=1"],
 ["old1121 with own9 fourth1","(t-1) 9 1 r (by decide) (by decide) canR previous"],
 ["4487 SAME actual predecessor","actual_two_two_four_three_nine_impossible (t-1) r canR previous"],
 ["high SAME selected s","actual_four_four_eight_seven_nine_impossible (t-2) s canS headS"],
 ["whole parent witness selection","⟨_can,_head,room,_clock,r,s,_rfacts,sfacts,_corner⟩"],
 ["same s actual facts","⟨canS,_adS,_clockS,_nextS,_mapsS,_zeroS,headS,_restS⟩"]];
 for(const[n,v]of containChecks)ck(n,source.includes(v));
 ck("one exact parent supplier call",(source.match(/\.previous_sixteen_seventeen_thirteen_nine\b/g)??[]).length===1);
 const parent=strip(I.parent_source);
 ck("parent same-width s actualt-2",parent.includes("Canonical (orbit 196 (t-2)) s n ∧ Admissible n (columnSum s n)")&&parent.includes("wordPrefix (columnSum s n) 4=[4,4,8,7]"));
 ck("parent ownwidth>=9 supplied",norm(parent).includes("wordPrefix(columnSumdn)4=[16,17,13,9]∧9≤n∧5≤t"));
 ck("all3 G emissions",(source.match(/acceptedWidthTen\[growing_emission\]/g)??[]).length===3);
 ck("all3 paired carry transitions",(source.match(/folded_carry_transition q 8 [123]/g)??[]).length===3);
 ck("all6 SAME carry indices2..7",[2,3,4,5,6,7].every(i=>source.includes("carry_bounded q 8 ad.2.2.1 "+i+" (by decide)")));
 ck("private macro source module and namespace",source.includes("let supplier := \u0060P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&source.includes("let space := \u0060Direct196Overflow.BTenEighteenZeroNineReturn")&&source.includes("let supplier := \u0060P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenHighFourthObstruction")&&source.includes("let space := \u0060Actual196TwoFourteenOuterOneZero"));
 ck("official private-name constructor twice",(source.match(/Lean\.mkPrivateNameCore supplier \(space \+\+ n\.getId\)/g)??[]).length===2);
 ck("eight exact non9 inverse calls",(source.match(/\bnongrowing_inverse_unique [24837] a/g)??[]).length===8);
 ck("final endpoint is width10, not global False",norm(header(source,names[2])??"").endsWith(":10≤n"));
 const ar=B.arithmetic;
 ck("arithmetic is local only",ar.orbit_queries===0&&ar.native_actions===0&&ar.profiles.length===2);
 for(const p of ar.profiles){
  const A=p.A,expected=A===2?[1,1,2,1]:[2,2,4,3];
  ck("A"+A+" unique NG source and ports",p.non_growing.length===1&&eq(p.non_growing[0].source,expected)&&eq(p.non_growing[0].low,[0,0,0,0,0])&&eq(p.non_growing[0].upper,[0,0,0,0,1]));
  ck("A"+A+" BOTH G alternatives",eq(p.growing.map(s=>s.source),[[A+9,0,2*A+9,9],[A+9,9,2*A+9,9]]));
  ck("A"+A+" SAME cut4 clash",p.growing.length===2&&p.growing.every(s=>s.low[4]===1&&s.upper[4]===0)&&p.middle_clash);
  ck("A"+A+" all6859 reflected width8 arrays",p.width8_reflection.examined===6859&&p.width8_reflection.overflowing===6859&&p.width8_reflection.matches.length===0);
  const author=I.local_profile_rows.find(a=>eq(a.target,p.target));ck("A"+A+" independent results equal preserved profiles",!!author&&eq(author.rows,[...p.non_growing,...p.growing]));
 }
 ck("exact Batteries by_contra definition",B.official.batteries.sha==="1a959e1b32b812ab43126cf4698d5df38adfebb5"&&B.official.batteries.content.includes('macro (name := byContra) tk:"by_contra"'));
 ck("exact core Init.ByCases syntax",B.official.byCases.sha==="6e0a21841901366e39d5d54ed3549b366e55295e"&&B.official.byCases.content.includes('syntax "by_cases " (atomic(ident " : "))? term : tactic'));
 ck("core Init has false_or_by_contra",B.official.init.content.includes('"false_or_by_contra"')&&!/\bby_contra\b/.test(strip(B.official.init.content)));
 ck("exact core false_or_by_contra implementation",B.official.falseOrByContra.content.includes("builtin_tactic Lean.Parser.Tactic.falseOrByContra")&&!/\bby_contra\b/.test(strip(B.official.falseOrByContra.content)));
 const unavailable=source.split("\n").map((l,i)=>({line:i+1,text:l.trim()})).filter(x=>/^by_contra\b/.test(x.text));
 ck("TACTIC-1 no unimported by_contra",unavailable.length===0,{occurrences:unavailable,missing_import:"Batteries.Tactic.Init"});
 return {schema:"p196.high-width10.distinct-whole-peer.v1",status:checks.some(c=>!c.passed)?"SOURCE_READINESS_FINDING_NATIVE_NOT_RUN":"PASS_SOURCE_API_MATH_NATIVE_PENDING",source:pin(I.source),audit:pin(I.audit),plan:pin(I.plan_text),passed:checks.filter(c=>c.passed).length,failed:checks.filter(c=>!c.passed).length,checks,findings:unavailable.length?[{id:"TACTIC-1",class:"source-readiness",status:"OPEN_IN_ORIGINAL",occurrences:unavailable,description:"Both by_contra calls need the unimported Batteries tactic. Pre-native source finding, not a kernel/native failure."}]:[],scope:{full_theorems:3,predicates:0,accepted_providers:151,pending_providers:1,nodes:153,edges:236},native_actions:0,accepted_provider_replays:0,provider_objects_read:0,orbit_queries:0};
}
