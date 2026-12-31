"use strict";
module.exports=function verify(I){
 const H=new Function(I.utilities.hash.body)(),D=new Function("return "+I.utilities.declaration.body)(),parse=new Function("return "+I.utilities.parser.body)();
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g,""),sig=w=>w.join(",");
 const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const queries=s=>[...s.matchAll(/^#print axioms\s+([^\n]+)$/gm)].map(m=>m[1].trim());
 const rows=x=>Array.isArray(x)?Object.fromEntries(x.map(r=>[r.module,r])):x;
 function pinned(name,x){check(name+" exact Git/SHA256/length",same(H.pin(x.body),x.pin));}
 function header(s,n){const d=D(s,n),i=d.indexOf(":=");if(i<0)throw Error("missing assignment "+n);return d.slice(0,i).replace(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|theorem|abbrev)\s+\S+/,"").trim();}
 function value(s,n){const d=D(s,n),i=d.indexOf(":=");if(i<0)throw Error("missing assignment "+n);return d.slice(i+2).trim();}
 for(const[m,g]of Object.entries(I.selected))for(const[k,v]of Object.entries(g))pinned(m+" "+k,v);
 for(const group of ["evidence","parent","api","origin","utilities"])for(const[k,v]of Object.entries(I[group]))pinned(group+" "+k,v);
 const S=I.selected,source=S.rank.source.body,actual=S.actual.source.body,thin=S.thin.source.body,gen=JSON.parse(I.evidence.generated.body);
 const expectedBad=[[14,4,3],[14,4,12],[1,4,16],[0,13,12],[3,13,5],[3,13,7],[5,7,14],[2,13,14],[0,12,14],[0,12,16],[0,10,5],[0,15,7],[1,4,15],[14,4,4],[14,4,13],[1,4,17]];
 const expectedSeeds=[[12,6,15,13,5,15],[12,6,15,13,14,6],[12,6,15,13,14,15]];
 check("selected exact three source identities",same(Object.values(S).map(s=>s.source.pin.git_blob),["38c04c1f4e2842c7dcdac8cc8c84a3096615cd79","45d4e86f83153e7f2b467c0549f7059936e43fbf","4f21a496dd3ba035343fa413f6cec65db14462c5"]));
 check("no unchecked proof escape",Object.values(S).every(s=>!/\b(?:sorry|admit|native_decide|run_meta|unsafe|implemented_by)\b|^\s*axiom\s/m.test(s.source.body)));
 check("all three targets explicitly uncompiled",Object.values(S).every(s=>s.source.body.includes("SOURCE_ONLY_UNCOMPILED")));
 check("selected repository comments English-only",Object.values(S).every(s=>!/[\u3400-\u9fff]/.test(s.source.body)));
 check("rank exact direct imports",same(imports(source),["Lean","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.FastInverse","P196.Direct196Overflow.BThirdOneInvariantHeads"]));
 const baseBad=JSON.parse(value(I.parent.fixedHeadsSource.body,"FixedZeroAbsentHeads")),extraBad=JSON.parse(value(I.parent.headsSource.body,"ThirdOneExtraAbsentHeads"));
 check("literal sixteen-head union and order",same(baseBad.concat(extraBad),expectedBad)&&same(gen.bad,expectedBad)&&compact(value(I.parent.headsSource.body,"ThirdOneAbsentHeads"))==="FixedZeroAbsentHeads++ThirdOneExtraAbsentHeads");
 check("exact three closed seeds and order",same(JSON.parse(value(source,"ThirdOneClosedSeeds")),expectedSeeds)&&same(gen.seeds,expectedSeeds));
 check("filter retains full original predecessor API",compact(value(source,"filteredPredecessors"))===compact("(fastPrefixPredecessors p).filter (fun q => decide (q.take 3∉ThirdOneAbsentHeads))"));
 check("edge is complete compatibility and same-head exclusion",compact(value(source,"ThirdOneFilteredEdge"))===compact("LongCompatible p q ∧ q.take 3∉ThirdOneAbsentHeads"));
 check("filtered membership joins exact accepted API",compact(D(source,"filtered_complete"))===compact("private theorem filtered_complete (p q : List Nat) (h : ThirdOneFilteredEdge p q) : q∈filteredPredecessors p := by apply List.mem_filter.mpr exact ⟨longCompatible_mem_fastPrefixPredecessors h.1, by simpa only [decide_eq_true_eq] using h.2⟩"));
 check("original fast membership has no extra premise",compact(header(I.api.FastInverse.body,"longCompatible_mem_fastPrefixPredecessors"))===compact("{p s : List Nat} (h : LongCompatible p s) : s∈fastPrefixPredecessors p"));
 check("original rank checks complete predecessor list",compact(D(I.api.PrefixCertificate.body,"checkRow")).includes(compact("(pred p).all (checkBelow tree r)")));
 check("original lookup checks complete word after code",I.api.PrefixCertificate.body.includes("else if w = p then some r else none"));
 check("original path has backward edge orientation",I.api.PrefixCertificate.body.includes("R p q → BackPath R n q z → BackPath R (n + 1) p z"));
 check("accepted completeness hypothesis is all edges",D(I.api.PrefixCertificate.body,"backPath_length_le").includes("(complete : ∀ p q, R p q → q ∈ pred p)"));
 check("terminal carry remains in original fast implementation",compact(D(I.api.FastInverse.body,"fastOverflowTailPred")).includes(compact("| [], a, _, y => if (List.range 2).any (fun z => carry a z == y) then [[]] else []")));
 check("outer10 source9 remains in original implementation",compact(D(I.api.PrefixInverse.body,"overflowFirst")).includes(compact("if v ≤ 9 then v + 9 else 9")));
 const parsed=parse(source),code=w=>w.reduce((a,d)=>19*a+d,1);
 check("338 literal nodes and row propositions",parsed.nodes.length===338&&parsed.rows.length===338);
 check("literal RankTree equals saved generator output",parsed.treeText===gen.leanTree);
 check("saved six generator assertions retained",gen.failed===0&&gen.checked===6&&gen.checks.length===6&&gen.checks.every(c=>c.pass));
 check("saved 338 slow-fast comparisons cover exact nodes",gen.comparison.length===338&&gen.comparison.every(c=>c.agree)&&same(gen.comparison.map(c=>sig(c.word)).sort(),gen.nodes.map(c=>sig(c.word)).sort()));
 const byWord=new Map(gen.nodes.map(n=>[sig(n.word),n])),byRow=new Map(parsed.rows.map(r=>[sig(r.word),r])),bad=new Set(expectedBad.map(sig));
 check("unique words, row indices and pivots",byWord.size===338&&byRow.size===338&&new Set(parsed.rows.map(n=>n.index)).size===338&&new Set(parsed.nodes.map(n=>n.pivot)).size===338);
 function lookup(t,w){const key=code(w);while(t){if(key<t.pivot)t=t.left;else if(t.pivot<key)t=t.right;else return same(t.word,w)?t.rank:null;}return null;}
 for(let i=0;i<parsed.nodes.length;i++){
  const n=parsed.nodes[i],saved=byWord.get(sig(n.word)),row=byRow.get(sig(n.word));
  check("node"+i+" coefficients/code/rank",!!saved&&n.word.length===6&&n.word.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&n.pivot===code(n.word)&&n.pivot===saved.key&&n.rank===saved.rank);
  check("node"+i+" full-word tree lookup",lookup(parsed.root,n.word)===n.rank);
  check("row"+i+" literal complete checkRow and decide",!!row&&row.index===i&&same(row.word,n.word)&&row.rank===n.rank);
  if(!saved)continue;
  check("record"+i+" saved count and partition",saved.all_count===saved.edges.length+saved.blocked.length&&new Set(saved.edges.map(sig)).size===saved.edges.length);
  check("record"+i+" every saved retained edge lowers rank",saved.edges.every(q=>q.length===6&&!bad.has(sig(q.slice(0,3)))&&byWord.has(sig(q))&&byWord.get(sig(q)).rank<n.rank&&lookup(parsed.root,q)===byWord.get(sig(q)).rank));
  check("record"+i+" every saved removed edge matches forbidden head",saved.blocked.every(q=>q.length===6&&bad.has(sig(q.slice(0,3)))));
 }
 let proofNodes=0,proofLeaves=0;
 function assembled(t,p){if(!t){proofLeaves++;return p?.empty===true;}proofNodes++;if(!p?.tuple||p.tuple.length!==3)return false;const row=byRow.get(sig(t.word));return assembled(t.left,p.tuple[0])&&p.tuple[1]?.index===row?.index&&assembled(t.right,p.tuple[2]);}
 check("whole CheckedRows construction matches all338 tree positions",assembled(parsed.root,parsed.assembled)&&proofNodes===338&&proofLeaves===339);
 check("three seed ranks exactly12,12,2",same(expectedSeeds.map(w=>lookup(parsed.root,w)),[12,12,2]));
 const seen=new Set(),todo=expectedSeeds.map(sig);while(todo.length){const k=todo.pop();if(seen.has(k))continue;seen.add(k);for(const q of byWord.get(k)?.edges||[])todo.push(sig(q));}
 check("all338 saved nodes reachable from exact three seeds",seen.size===338);
 const prior=JSON.parse(I.evidence.prior102.body);check("new338 literal words disjoint from earlier102 record",prior.nodes.length===102&&prior.nodes.every(n=>!byWord.has(sig(n.word))));
 check("initial check covers exact three membership branches",compact(D(source,"initial_checked"))===compact("private theorem initial_checked (p : List Nat) (member : p∈ThirdOneClosedSeeds) : checkInitial certificate 12 p=true := by simp only [ThirdOneClosedSeeds,List.mem_cons,List.not_mem_nil,or_false] at member rcases member with h | h | h all_goals subst p decide"));
 check("public rank theorem has exact path and seed premises",compact(header(source,"third_one_backward_path_bound"))===compact("{n : Nat} {p z : List Nat} (path : BackPath ThirdOneFilteredEdge n p z) (initial : p∈ThirdOneClosedSeeds) : n≤12"));
 check("rank soundness invokes accepted general theorem",compact(D(source,"third_one_backward_path_bound")).endsWith(compact("exact initial_backPath_length_le checked_rows filtered_complete path (initial_checked p initial)")));

 const actualName="actual_third_one_closed_seed_impossible",actualDecl=D(actual,actualName);
 check("actual public caller has canonical row and exact seed membership only",compact(header(actual,actualName))===compact("(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6∈ThirdOneClosedSeeds) : False"));
 check("actual head3 derived from each same six-head",compact(actualDecl).includes(compact("have selected := head simp only [ThirdOneClosedSeeds,List.mem_cons,List.not_mem_nil,or_false] at selected rcases selected with h | h | h all_goals exact congrArg (fun xs : List Nat => xs.take 3) h")));
 check("all three literal takes equal12,6,15",expectedSeeds.every(s=>same(s.slice(0,3),[12,6,15])));
 check("exact late-width API is source-backed",compact(header(I.parent.headsSource.body,"actual_twelve_six_fifteen_late"))===compact("(t W : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d W) (head : wordPrefix (columnSum d W) 3=[12,6,15]) : 100≤t ∧ 28≤W"));
 check("all-clock excluded-head API is source-backed",compact(header(I.parent.headsSource.body,"actual_third_one_head_impossible"))===compact("(t W : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d W) (h : wordPrefix (columnSum d W) 3∈ThirdOneAbsentHeads) : False"));
 check("late width inference uses identical t/n/d/can",compact(actualDecl).includes(compact("obtain ⟨late,wide⟩ := actual_twelve_six_fifteen_late t n d can headThree")));
 check("generic API retains all-clock exclusion and k-width guards",compact(header(I.parent.pathSource.body,"actual_excluded_prefix_path"))===compact("(bad : List (List Nat)) (excluded : ∀ (s W : Nat) (e : Nat → Nat), Canonical (orbit 196 s) e W → wordPrefix (columnSum e W) 3∈bad → False) (k : Nat) (atLeastThree : 3≤k) (steps t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (clock : steps≤t) (room : steps+k≤n) : ∃ z, BackPath (ExcludedPrefixEdge bad) steps (wordPrefix (columnSum d n) k) z"));
 check("actual generic call binds k6/steps13/same row",compact(actualDecl).includes(compact("actual_excluded_prefix_path ThirdOneAbsentHeads actual_third_one_head_impossible 6 (by decide) 13 t n d can (by omega) (by omega)")));
 check("actual relation change is definitionally the same edge",compact(value(I.parent.pathSource.body,"ExcludedPrefixEdge"))===compact("LongCompatible p q ∧ q.take 3∉bad")&&compact(actualDecl).includes(compact("change BackPath ThirdOneFilteredEdge 13 (wordPrefix (columnSum d n) 6) z at path")));
 check("rank contradiction keeps original seed witness",compact(actualDecl).endsWith(compact("have bounded := third_one_backward_path_bound path head omega")));
 check("derived100/28 satisfy thirteen-step generic guards",13<=100&&13+6<=28&&Array.from({length:14},(_,i)=>i).every(i=>13-i<=100-i&&13-i+6<=28-i&&28-i>=15));
 const oldPred="ThreeNineTwelveTenNineElevenThirdOneAt",newPred="ThreeNineTwelveTenNineElevenFourthOneAt";
 const thinName="actual_three_nine_twelve_ten_nine_eleven_fourth_one",thinDecl=D(thin,thinName),oldName="actual_three_nine_twelve_ten_nine_eleven_third_one";
 check("new predicate preserves literal entire old body plus one implication",value(thin,newPred)===value(I.parent.thirdSource.body,oldPred)+" ∧ (s=1 → u=0 ∧ v=0)");
 check("no additional public caller premise",compact(header(thin,thinName))===compact(header(I.parent.thirdSource.body,oldName).replace(oldPred,newPred)));
 const oldFields=["e","K","canE","roomK","width","ad","next","maps","one","p","r","s","u","v","w","pbit","rbit","sbit","ubit","vbit","wbit","sourceHead","low1","low2","low3","low4","low5","low6","far1","far2","far3","far4","far5","far6","pzero","active","fifthBound","sixthBound","earlier","rone"];
 const obtained=thinDecl.match(/obtain ⟨([\s\S]*?)⟩\s*:=\s*actual_three_nine_twelve_ten_nine_eleven_third_one/),returned=thinDecl.slice(thinDecl.lastIndexOf("exact ⟨e,K")).match(/exact ⟨([\s\S]*)⟩\s*$/);
 check("all forty original witnesses destructured in exact order",!!obtained&&same(obtained[1].replace(/\s/g,"").split(","),oldFields));
 check("all forty original witnesses reconstructed plus selected",!!returned&&same(returned[1].replace(/\s/g,"").split(","),oldFields.concat("selected")));
 check("parent actual theorem called once on identical public inputs",(thinDecl.match(/actual_three_nine_twelve_ten_nine_eleven_third_one t n d room can head/g)||[]).length===1);
 check("both fourth-one proof branches retain independent u/v guards",thinDecl.includes("by_cases uzero : u=0")&&(thinDecl.match(/by_cases vzero : v=0/g)||[]).length===2&&(thinDecl.match(/have vone : v=1 := by omega/g)||[]).length===2&&thinDecl.includes("have uone : u=1 := by omega"));
 check("u0v0 branch supplies exactly new conclusion",thinDecl.includes("exact ⟨uzero,vzero⟩"));
 check("all three forbidden applications use SAME e/K/t-1 canonical witness",(thinDecl.match(/actual_third_one_closed_seed_impossible \(t-1\) K e canE forbidden/g)||[]).length===3);
 const memberships=["Or.inl source","Or.inr (Or.inl source)","Or.inr (Or.inr source)"],substitutions=["pzero,rone,sone,uzero,vone","pzero,rone,sone,uone,vzero","pzero,rone,sone,uone,vone"];
 for(let j=0;j<3;j++){
  check("consumer seed"+j+" exact literal prefix",thinDecl.includes("wordPrefix (columnSum e K) 6=["+expectedSeeds[j].join(",")+"]"));
  check("consumer seed"+j+" exact substitutions and membership",thinDecl.includes("simpa only ["+substitutions[j]+"] using sourceHead")&&thinDecl.includes("exact "+memberships[j]));
 }
 check("all twelve low/far ports retained and terminal w free",Array.from({length:6},(_,i)=>i+1).every(i=>value(thin,newPred).includes("carry (columnSum e K) "+i+"=")&&value(thin,newPred).includes("carry (columnSum e K) (K-"+i+")="))&&!value(thin,newPred).endsWith("w=0"));
 check("exact logical bit removal leaves five patterns",[[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,0]].every(([s,u,v])=>!expectedSeeds.some(q=>same(q,[12,6,15,4+9*s,5+9*u,6+9*v]))));
 check("comment explicitly preserves five unresolved patterns",thin.includes("The other five source patterns are still unresolved."));
 for(const[k,old]of [["actual",I.origin.actualSource],["thin",I.origin.thinSource]]){
  const selected=S[k].source;
  check(k+" one opening-comment language repair only",(old.body.match(/和/g)||[]).length===1&&old.body.replace("和","and")===selected.body&&selected.body.replace("and", "和")===old.body);
  check(k+" all code after namespace identical",old.body.slice(old.body.indexOf("\nnamespace "))===selected.body.slice(selected.body.indexOf("\nnamespace ")));
 }
 const publicCounts={rank:[1,3,4],actual:[1,0,1],thin:[1,1,2]};
 for(const[name,s]of Object.entries(S)){
  const p=JSON.parse(s.plan.body),target=Object.values(rows(p.targets))[0],Q=publicCounts[name][2];
  for(const stage of ["source","full","imported"])check(name+" "+stage+" exact queries",same(queries(s[stage].body),target.query_names)&&queries(s[stage].body).length===Q);
  check(name+" source stage/object/import/full contract",same(target.source_stage_query_contract,[Q,0,Q,Q]));
  check(name+" exact public type and expanded definition counts",target.full_theorem_count===publicCounts[name][0]&&target.predicate_bodies===publicCounts[name][1]&&target.contracts.length===Q);
  check(name+" full audit imports target",same(imports(s.full.body),[target.module]));
  check(name+" imported audit is import and exact query list only",s.imported.body.trim()===["import "+target.module,...target.query_names.map(n=>"#print axioms "+n)].join("\n"));
  for(const c of target.contracts){
   const simple=c.name.split(".").at(-1);
   check(name+" "+simple+" literal complete contract",compact(header(s.source.body,simple))===compact(c.header));
   if(c.kind==="definition"){
    check(name+" "+simple+" literal expanded body",value(s.source.body,simple)===c.body);
    check(name+" "+simple+" full audit exact rfl body",compact(s.full.body).includes(compact(c.name+" "+c.arguments+" = ("+c.body+") := rfl")));
   }else{
    check(name+" "+simple+" full audit entire theorem type",compact(s.full.body).includes(compact("example "+c.header+" :=")));
    check(name+" "+simple+" exact full audit application",compact(s.full.body).includes(compact(c.name+" "+c.arguments)));
   }
  }
 }

 const hp=JSON.parse(I.parent.headsPlan.body),gp=JSON.parse(I.parent.pathPlan.body),tp=JSON.parse(I.parent.thirdPlan.body);
 const rp=JSON.parse(S.rank.plan.body),ap=JSON.parse(S.actual.plan.body),fp=JSON.parse(S.thin.plan.body);
 const rMod="P196.Direct196Overflow.BThirdOneBackwardCertificate",aMod="P196.Direct196Overflow.BThirdOneClosedSeedExclusion",fMod="P196.Direct196Overflow.BThreeNineTwelveTenNineElevenFourthOne";
 const target=(p,m)=>rows(p.targets)[m],rt=target(rp,rMod),at=target(ap,aMod);
 check("rank all27 provider rows whole-literal from head plan",same(rp.providers,hp.providers)&&Object.keys(rp.providers).length===27);
 check("rank pending head closure moved without edits",same(rp.pending_providers,{...hp.pending_providers,...rows(hp.targets)}));
 let shared=0;
 const actualOriginal={...rp.providers};
 for(const[m,row]of Object.entries(gp.providers)){if(m in actualOriginal){shared++;check("actual shared original row literal "+m,same(actualOriginal[m],row));}else actualOriginal[m]=row;}
 check("actual exact84-provider union with26 shared",shared===26&&Object.keys(actualOriginal).length===84&&same(ap.providers,actualOriginal));
 const actualPending={...rp.pending_providers,...rows(rp.targets),...gp.pending_providers,...rows(gp.targets)};
 check("actual five pending parents whole-literal",same(ap.pending_providers,actualPending)&&Object.keys(actualPending).length===5);
 const finalOriginal={...tp.providers};let finalShared=0;
 for(const[m,row]of Object.entries(ap.providers)){if(m in finalOriginal){finalShared++;check("consumer shared original row literal "+m,same(finalOriginal[m],row));}else finalOriginal[m]=row;}
 check("consumer exact130 original provider union",finalShared===84&&Object.keys(finalOriginal).length===130&&same(fp.providers,finalOriginal));
 const finalPending={...tp.pending_providers,...rows(tp.targets)};
 for(const[m,row]of Object.entries({...ap.pending_providers,...rows(ap.targets)})){if(m in finalPending)check("consumer shared pending row literal "+m,same(finalPending[m],row));else finalPending[m]=row;}
 check("consumer exact21 source-only pending union",Object.keys(finalPending).length===21&&same(Object.keys(fp.pending_providers).sort(),Object.keys(finalPending).sort())&&Object.keys(finalPending).every(m=>same(fp.pending_providers[m],finalPending[m])));
 for(const[name,p,s,module,N,E,PC,PN,Q]of [["rank",rp,S.rank,rMod,31,51,27,3,4],["actual",ap,S.actual,aMod,90,160,84,5,1],["thin",fp,S.thin,fMod,152,247,130,21,2]]){
  const t=target(p,module),all={...p.providers,...p.pending_providers,...rows(p.targets)},graph=p.graph;
  check(name+" one exact target",Object.keys(rows(p.targets)).length===1&&!!t);
  check(name+" target exact source/full/imported identities",same(t.source,s.source.pin)&&same(t.audit,s.full.pin)&&same(t.imported_audit,s.imported.pin));
  check(name+" exact source import list and graph",same(t.imports,imports(s.source.body))&&same(graph[module],t.imports));
  check(name+" all count metadata",p.provider_count===PC&&Object.keys(p.providers).length===PC&&p.pending_provider_count===PN&&Object.keys(p.pending_providers).length===PN&&p.target_count===1&&p.node_count===N&&Object.keys(all).length===N);
  const edges=Object.values(graph).reduce((n,im)=>n+im.filter(x=>x.startsWith("P196.")).length,0);
  check(name+" exact graph and project-edge counts",Object.keys(graph).length===N&&p.project_import_edges===E&&edges===E);
  const order=p.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
  check(name+" complete acyclic topological order",order.length===N&&pos.size===N&&Object.keys(all).every(m=>pos.has(m))&&Object.entries(graph).every(([m,im])=>im.filter(x=>x.startsWith("P196.")).every(x=>x in all&&pos.get(x)<pos.get(m))));
  check(name+" every row import list literal in graph",Object.entries(all).every(([m,r])=>same(r.imports,graph[m])));
  const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const x of graph[m]||[])if(x.startsWith("P196."))visit(x);}visit(module);
  check(name+" every selected node reachable",reached.size===N&&p.reachable_node_count===N);
  check(name+" no invented object or accepted status for pending/target",[...Object.values(p.pending_providers),...Object.values(rows(p.targets))].every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
  check(name+" standard roots unchanged",same(p.standard_roots,["Lean","Std"]));
  check(name+" source import/full query contract",same(t.source_stage_query_contract,[Q,0,Q,Q]));
 }
 check("rank inherited head graph unchanged",Object.keys(hp.graph).every(m=>same(rp.graph[m],hp.graph[m])));
 check("actual both inherited project graphs unchanged",[rp,gp].every(p=>Object.keys(p.graph).every(m=>same(ap.graph[m],p.graph[m]))));
 check("consumer both inherited project graphs unchanged",[tp,ap].every(p=>Object.keys(p.graph).every(m=>same(fp.graph[m],p.graph[m]))));
 check("rank exact parent plan pin",same(rp.parents,[I.parent.headsPlan.pin]));
 check("actual exact parent plan pins",same(ap.parents,[S.rank.plan.pin,I.parent.pathPlan.pin]));
 check("consumer exact parent plan pins",same(fp.parents,[I.parent.thirdPlan.pin,S.actual.plan.pin]));
 for(const[k,x]of Object.entries(I.api)){
  const match=Object.values(ap.providers).filter(r=>r.source.git_blob===x.pin.git_blob);
  check("accepted API exact provider source "+k,match.length===1&&match[0].source.bytes===x.pin.bytes&&match[0].source.sha256===x.pin.sha256);
 }
 const actualOld=JSON.parse(I.origin.actualPlan.body),thinOld=JSON.parse(I.origin.thinPlan.body);
 actualOld.targets[0].source=S.actual.source.pin;actualOld.parents=ap.parents;actualOld.qualification=ap.qualification;
 check("actual plan change only source/comment and propagated rank-parent pin",same(actualOld,ap));
 const arow="P196.Direct196Overflow.BThirdOneClosedSeedExclusion";
 thinOld.pending_providers[arow].source=S.actual.source.pin;thinOld.targets[0].source=S.thin.source.pin;thinOld.parents=fp.parents;thinOld.qualification=fp.qualification;
 check("consumer plan change only comment-source and parent-plan pins",same(thinOld,fp));
 check("closed head peer binds exact head source",I.origin.headsPeerReport.body.includes(I.parent.headsSource.pin.git_blob));
 check("closed prior whole-history peer binds exact parent source",I.origin.thirdPeerReport.body.includes(I.parent.thirdSource.pin.git_blob));
 check("generic helper authorship disclosed",I.disclosure.reviewer_parent_authorship.includes("authored BActualExcludedPrefixPath"));
 check("no old orbit/inverse/provider/native operation claimed",Object.values(I.disclosure.operations).every(x=>x===0));
 return {
  schema:"p196-third-one-rank-actual-consumer-independent-check-result-v1",
  status:checks.every(c=>c.pass)?"PASS_STATIC_SOURCE_API_DATA_CHECKS":"CHECK_FAILURE",
  passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,
  certificate:{literal_nodes:338,literal_check_rows:338,seed_ranks:[12,12,2],new_kernel_rows_executed:0,seed_kernel_checks_executed:0,graph_regenerations:0,comparison_evidence_reused:true},
  selected:Object.fromEntries(Object.entries(S).map(([k,s])=>[k,{source:s.source.pin,full:s.full.pin,imported:s.imported.pin,plan:s.plan.pin}])),
  operations:I.disclosure.operations,
  qualification:"New literal certificate/proof assembly, original API declarations, full audits, exact dependency unions and new SAME-witness applications are checked. Saved graph records are compared, never regenerated. Lean kernel checks and all source entries remain unexecuted."
 };
};
