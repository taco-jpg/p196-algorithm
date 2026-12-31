"use strict";
module.exports=function verify(I){
 const H=new Function(I.utilities.hash.body)(),D=new Function("return "+I.utilities.declaration.body)();
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g,"");
 const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const queries=s=>[...s.matchAll(/^#print axioms\s+([^\n]+)$/gm)].map(m=>m[1].trim());
 const rows=x=>Array.isArray(x)?Object.fromEntries(x.map(r=>[r.module,r])):x;
 function pinned(name,x){check(name+" exact Git/SHA256/length",same(H.pin(x.body),x.pin));}
 function header(s,n){const d=D(s,n),i=d.indexOf(":=");if(i<0)throw Error("missing assignment "+n);return d.slice(0,i).replace(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|theorem|abbrev)\s+\S+/,"").trim();}
 function value(s,n){const d=D(s,n),i=d.indexOf(":=");if(i<0)throw Error("missing assignment "+n);return d.slice(i+2).trim();}
 const source=I.selected.rank.source.body,gen=JSON.parse(I.evidence.generated.body);
 for(const[m,s]of Object.entries(I.selected))for(const[k,v]of Object.entries(s))pinned(m+" "+k,v);
 for(const group of ["api","parent","evidence","origin","utilities"])for(const[k,v]of Object.entries(I[group]))pinned(group+" "+k,v);
 check("selected rank source",I.selected.rank.source.pin.git_blob==="af545052d42c0c9dcdcf4f670d5782d5ca2b3f9a");
 check("rank exact imports",same(imports(source),["Lean","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.FastInverse","P196.Direct196Overflow.BFixedZeroInvariantHeads"]));
 check("no unchecked proof escape",Object.values(I.selected).every(s=>!/\b(?:sorry|admit|native_decide|run_meta|unsafe|implemented_by)\b|^\s*axiom\s/m.test(s.source.body)));
 check("both sources explicitly uncompiled",Object.values(I.selected).every(s=>s.source.body.includes("SOURCE_ONLY_UNCOMPILED")));
 check("filter keeps complete original inverse",compact(value(source,"filteredPredecessors"))===compact("(fastPrefixPredecessors p).filter (fun q => decide (q.take 3∉FixedZeroAbsentHeads))"));
 check("edge keeps same predecessor head",compact(value(source,"FilteredEdge"))===compact("LongCompatible p q ∧ q.take 3∉FixedZeroAbsentHeads"));
 check("complete membership API join",compact(D(source,"filtered_complete")).includes(compact("exact ⟨longCompatible_mem_fastPrefixPredecessors h.1, by simpa only [decide_eq_true_eq] using h.2⟩")));

 check("accepted fast API has only compatibility hypothesis",compact(header(I.api.FastInverse.body,"longCompatible_mem_fastPrefixPredecessors"))===compact("{p s : List Nat} (h : LongCompatible p s) : s ∈ fastPrefixPredecessors p"));
 check("accepted path direction and completeness",I.api.PrefixCertificate.body.includes("R p q → BackPath R n q z → BackPath R (n + 1) p z")&&D(I.api.PrefixCertificate.body,"backPath_length_le").includes("(complete : ∀ p q, R p q → q ∈ pred p)"));
 check("accepted checkRow covers full list",compact(D(I.api.PrefixCertificate.body,"checkRow")).includes(compact("(pred p).all (checkBelow tree r)")));
 check("accepted lookup checks whole word",I.api.PrefixCertificate.body.includes("else if w = p then some r else none"));
 check("terminal reverse carry preserved",compact(D(I.api.FastInverse.body,"fastOverflowTailPred")).includes(compact("| [], a, _, y => if (List.range 2).any (fun z => carry a z == y) then [[]] else []")));
 check("outer10 exceptional source9 retained",compact(D(I.api.PrefixInverse.body,"overflowFirst")).includes(compact("if v ≤ 9 then v + 9 else 9")));
 const expectedBad=[[14,4,3],[14,4,12],[1,4,16],[0,13,12],[3,13,5],[3,13,7],[5,7,14],[2,13,14],[0,12,14],[0,12,16],[0,10,5]];
 const actualBad=JSON.parse(value(I.parent.source.body,"FixedZeroAbsentHeads"));
 check("exact eleven heads and order",same(actualBad,expectedBad)&&same(gen.bad,expectedBad));
 check("pending parent adds no width or clock",I.parent.source.body.includes("SOURCE_ONLY_UNCOMPILED")&&compact(header(I.parent.source.body,"actual_fixed_zero_head_impossible"))===compact("(t W : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d W) (h : wordPrefix (columnSum d W) 3∈FixedZeroAbsentHeads) : False"));
 const parsed=parseCertificate(source),sig=w=>w.join(","),code=w=>w.reduce((a,d)=>19*a+d,1);
 check("102 tree nodes and102 row propositions",parsed.nodes.length===102&&parsed.rows.length===102);
 check("literal tree equals saved evidence",parsed.treeText===gen.leanTree);
 check("saved six generator checks pass",gen.failed===0&&gen.checked===6&&gen.checks.length===6&&gen.checks.every(c=>c.pass));
 check("saved comparisons cover all102",gen.comparison.length===102&&gen.comparison.every(c=>c.agree)&&same(gen.comparison.map(c=>sig(c.word)).sort(),gen.nodes.map(c=>sig(c.word)).sort()));
 const byWord=new Map(gen.nodes.map(n=>[sig(n.word),n])),byRow=new Map(parsed.rows.map(r=>[sig(r.word),r])),bad=new Set(actualBad.map(sig));
 check("unique records, row words and pivots",byWord.size===102&&byRow.size===102&&new Set(parsed.nodes.map(n=>n.pivot)).size===102);
 function lookup(t,w){const key=code(w);while(t){if(key<t.pivot)t=t.left;else if(t.pivot<key)t=t.right;else return same(t.word,w)?t.rank:null;}return null;}

 for(let i=0;i<parsed.nodes.length;i++){
  const n=parsed.nodes[i],saved=byWord.get(sig(n.word)),row=byRow.get(sig(n.word));
  check("node"+i+" six coefficients/key/rank",!!saved&&n.word.length===6&&n.word.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&n.pivot===code(n.word)&&n.pivot===saved.key&&n.rank===saved.rank);
  check("node"+i+" exact lookup",lookup(parsed.root,n.word)===n.rank);
  check("row"+i+" exact proposition/decide",!!row&&row.index===i&&same(row.word,n.word)&&row.rank===n.rank);
  if(!saved)continue;
  check("record"+i+" stored count/partition",saved.all_count===saved.edges.length+saved.blocked.length&&new Set(saved.edges.map(sig)).size===saved.edges.length);
  check("record"+i+" retained edges lower",saved.edges.every(q=>q.length===6&&!bad.has(sig(q.slice(0,3)))&&byWord.has(sig(q))&&byWord.get(sig(q)).rank<n.rank&&lookup(parsed.root,q)===byWord.get(sig(q)).rank));
  check("record"+i+" removed edges forbidden",saved.blocked.every(q=>q.length===6&&bad.has(sig(q.slice(0,3)))));
 }
 let proofNodes=0,proofLeaves=0;
 function assembled(t,p){if(!t){proofLeaves++;return p?.empty===true;}proofNodes++;if(!p?.tuple||p.tuple.length!==3)return false;const row=byRow.get(sig(t.word));return assembled(t.left,p.tuple[0])&&p.tuple[1]?.index===row?.index&&assembled(t.right,p.tuple[2]);}
 check("whole CheckedRows assembly follows tree",assembled(parsed.root,parsed.assembled)&&proofNodes===102&&proofLeaves===103);
 check("initial exact lookup8",lookup(parsed.root,[10,18,15,9,7,9])===8&&compact(D(source,"initial_lookup"))===compact("private theorem initial_lookup : lookup certificate [10,18,15,9,7,9]=some 8 := by decide"));
 const root=byWord.get("10,18,15,9,7,9");
 check("all three root predecessors retained",same(root.edges,[[5,9,7,9,13,14],[5,9,7,14,13,4],[5,9,7,14,13,9]])&&root.edges.every(q=>byWord.get(sig(q)).rank<=7));
 const seen=new Set(),todo=["10,18,15,9,7,9"];
 while(todo.length){const key=todo.pop();if(seen.has(key))continue;seen.add(key);for(const q of byWord.get(key).edges)todo.push(sig(q));}
 check("stored-edge traversal covers102 nodes",seen.size===102&&[...byWord.keys()].every(k=>seen.has(k)));
 check("public result is only conditional path bound",compact(header(source,"fixed_zero_backward_path_bound"))===compact("{n : Nat} {z : List Nat} (path : BackPath FilteredEdge n [10,18,15,9,7,9] z) : n≤8"));
 check("rank public proof accepted API join",compact(D(source,"fixed_zero_backward_path_bound")).includes(compact("exact backPath_length_le checked_rows filtered_complete path initial_lookup (by decide)")));
 const rankNames=["Direct196Overflow.BFixedZeroBackwardCertificate.filteredPredecessors","Direct196Overflow.BFixedZeroBackwardCertificate.FilteredEdge","Direct196Overflow.BFixedZeroBackwardCertificate.fixed_zero_backward_path_bound"];
 for(const k of ["source","full","imported"])check("rank "+k+" exact ordered queries",same(queries(I.selected.rank[k].body),rankNames));
 const rf=I.selected.rank.full.body;
 check("rank full literal theorem",compact(rf).includes(compact("example "+header(source,"fixed_zero_backward_path_bound")+" :=")));
 check("rank full complete list definition",compact(rf).includes(compact("Direct196Overflow.BFixedZeroBackwardCertificate.filteredPredecessors p = ("+value(source,"filteredPredecessors")+") := rfl")));
 check("rank full complete edge definition",compact(rf).includes(compact("Direct196Overflow.BFixedZeroBackwardCertificate.FilteredEdge p q = ("+value(source,"FilteredEdge")+") := rfl")));

 const actual=I.selected.actual.source.body,publicName="actual_ten_eighteen_fifteen_nine_seven_nine_impossible",actualQualified="Direct196Overflow.BFixedZeroAncestorExclusion."+publicName;
 check("actual exact imports",same(imports(actual),["Lean","P196.Direct196Overflow.BFixedZeroBackwardCertificate","P196.Direct196Overflow.BTenNonFourteenThirdLate","P196.Direct196Overflow.ZeroGapASecondActual"]));
 check("actual public caller has no additional guard",compact(header(actual,publicName))===compact("(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[10,18,15,9,7,9]) : False"));
 check("generic path keeps explicit clock/room",compact(header(actual,"actual_filtered_backward_path"))===compact("(steps t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (clock : steps≤t) (room : steps+6≤n) : ∃ z, BackPath FilteredEdge steps (wordPrefix (columnSum d n) 6) z"));
 check("actual compatibility API has only admissibility and prefix width",
 compact(header(I.api.ActualPrefix.body,"actual_longCompatible"))===compact("(q : Nat → Nat) (L k : Nat) (ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) : SevenColumn.LongCompatible (wordPrefix (nextColumns q L) k) (wordPrefix q k)"));
 check("accepted previous_columns returns SAME actual predecessor",
 compact(header(I.api.ZeroGapASecondActual.body,"previous_columns"))===compact("(t L : Nat) (d : Nat → Nat) (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L) : ∃ e K, Canonical (orbit 196 (t - 1)) e K ∧ nextWidth (columnSum e K) K = L ∧ ∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i"));
 check("early helper interface derives clock100 and width28",
 compact(header(I.api.EarlyHelper.body,"actual_ten_nonfourteen_third_late"))===compact("(t W : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d W) (outer : columnSum d W 0=10) (third : columnSum d W 2≠14) : 100≤t ∧ 28≤W"));
 const pathDecl=D(actual,"actual_filtered_backward_path");
 check("zero path keeps same prefix",compact(pathDecl).includes(compact("exact ⟨wordPrefix (columnSum d n) 6,BackPath.refl _⟩")));
 check("one predecessor call and same q/canonical witness",
 (pathDecl.match(/previous_columns/g)||[]).length===1&&compact(pathDecl).includes(compact("ZeroGapASecondActual.previous_columns t n d (by omega) can"))&&compact(pathDecl).includes(compact("let q := columnSum e K"))&&compact(pathDecl).includes(compact("have ad : Admissible K q := canonical_admissible _ _ _ canE")));
 check("width bound retains both growth modes",compact(pathDecl).includes(compact("have widthBound : nextWidth q K≤K+1 := by unfold nextWidth split <;> omega"))&&compact(pathDecl).includes(compact("have roomK : steps+6≤K := by omega")));
 const mapIndices=[...pathDecl.matchAll(/maps (\d+) \(by omega\)/g)].map(m=>Number(m[1]));
 check("whole six-column map uses exactly indices0..5",same(mapIndices,[0,1,2,3,4,5]));
 check("compatibility uses same q/K and whole mapped current prefix",compact(pathDecl).includes(compact("actual_longCompatible q K 6 ad (by decide) (by omega)"))&&pathDecl.includes("rw [image] at compatible"));
 check("head exclusion uses same predecessor and own clock",compact(pathDecl).includes(compact("change wordPrefix (columnSum e K) 3∈FixedZeroAbsentHeads at forbidden"))&&compact(pathDecl).includes(compact("exact actual_fixed_zero_head_impossible (t-1) K e canE forbidden")));
 check("step recurses on same e/K at t-1",compact(pathDecl).includes(compact("ih (t-1) K e canE (by omega) roomK"))&&compact(pathDecl).includes(compact("exact ⟨z,BackPath.step edge path⟩")));
 check("actual late deduction uses outer10/third15 only",compact(D(actual,publicName)).includes(compact("actual_ten_nonfourteen_third_late t n d can outer (by omega)")));
 check("actual contradiction is nine-step path versus rank8",compact(D(actual,publicName)).includes(compact("actual_filtered_backward_path 9 t n d can (by omega) (by omega)"))&&compact(D(actual,publicName)).includes(compact("rw [head] at path have bounded := fixed_zero_backward_path_bound path omega")));
 check("nine-step limiting widths/clocks leave prefix6 valid",Array.from({length:10},(_,i)=>i).every(i=>28-i>=19&&100-i>=91&&9-i+6<=28-i&&9-i<=100-i));
 for(const k of ["source","full","imported"])check("actual "+k+" exact single query",same(queries(I.selected.actual[k].body),[actualQualified]));
 check("actual full literal public type",compact(I.selected.actual.full.body).includes(compact("example "+header(actual,publicName)+" :=")));

 const hp=JSON.parse(I.parent.plan.body),rp=JSON.parse(I.selected.rank.plan.body),ap=JSON.parse(I.selected.actual.plan.body),base=JSON.parse(I.origin.base125.body);
 const early="P196.Direct196Overflow.BTenNonFourteenThirdLate",heads="P196.Direct196Overflow.BFixedZeroInvariantHeads",rank="P196.Direct196Overflow.BFixedZeroBackwardCertificate",actualMod="P196.Direct196Overflow.BFixedZeroAncestorExclusion";
 check("rank all27 inherited rows literal",same(rp.providers,hp.providers)&&Object.keys(rp.providers).length===27);
 check("rank inherited early row literal",same(rp.pending_providers[early],hp.pending_providers[early]));
 check("rank heads target moved literally",same(rp.pending_providers[heads],rows(hp.targets)[heads]));
 check("rank pending count2",Object.keys(rp.pending_providers).length===2);
 const rTarget=rows(rp.targets)[rank],aTarget=rows(ap.targets)[actualMod];
 check("actual inherited rank and pending heads literal",same(ap.pending_providers[rank],rTarget)&&same(ap.pending_providers[heads],rp.pending_providers[heads])&&same(ap.pending_providers[early],rp.pending_providers[early]));
 check("actual pending count3",Object.keys(ap.pending_providers).length===3);
 const inherited=rows(base.providers);
 for(const[m,row]of Object.entries(inherited))check("actual original provider literal "+m,same(ap.providers[m],row));
 const hmod="P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions";
 check("actual sole extra original is exact HDescendant",Object.keys(ap.providers).length===126&&same(ap.providers[hmod],hp.providers[hmod])&&Object.keys(ap.providers).every(m=>m in inherited||m===hmod));
 for(const[name,p,s,module,N,E,R,Q]of [["rank",rp,I.selected.rank,rank,30,48,30,3],["actual",ap,I.selected.actual,actualMod,130,203,88,1]]){
  const target=rows(p.targets)[module],all={...p.providers,...p.pending_providers,...rows(p.targets)},graph=p.graph;
  check(name+" one exact target",Object.keys(rows(p.targets)).length===1&&!!target);
  check(name+" source/full/imported pins",same(target.source,s.source.pin)&&same(target.audit,s.full.pin)&&same(target.imported_audit,s.imported.pin));
  check(name+" target source imports",same(target.imports,imports(s.source.body))&&same(graph[module],target.imports));
  check(name+" exact query contract",same(target.source_stage_query_contract,[Q,0,Q,Q])&&same(target.query_names,queries(s.source.body)));
  for(const contract of target.contracts){
   const simple=contract.name.split(".").at(-1);
   check(name+" literal header "+simple,compact(header(s.source.body,simple))===compact(contract.header));
   if(contract.kind==="definition")check(name+" literal expanded body "+simple,compact(value(s.source.body,simple))===compact(contract.body));
  }
  const edgeCount=Object.values(graph).reduce((n,im)=>n+im.filter(x=>x.startsWith("P196.")).length,0);
  check(name+" exact graph/node/edge metadata",Object.keys(all).length===N&&Object.keys(graph).length===N&&p.node_count===N&&p.project_import_edges===E&&edgeCount===E);
  const order=p.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
  check(name+" full acyclic topological order",order.length===N&&pos.size===N&&Object.keys(all).every(m=>pos.has(m))&&Object.entries(graph).every(([m,im])=>im.filter(x=>x.startsWith("P196.")).every(x=>x in all&&pos.get(x)<pos.get(m))));
  check(name+" exact row imports versus graph",Object.entries(all).every(([m,r])=>same(r.imports,graph[m])));
  const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const x of graph[m]||[])if(x.startsWith("P196."))visit(x);}visit(module);
  check(name+" exact reachable closure",reached.size===R&&p.reachable_node_count===R);
  check(name+" pending/target no invented object",[...Object.values(p.pending_providers),...Object.values(rows(p.targets))].every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
  check(name+" only Lean/Std standard roots",same(p.standard_roots,["Lean","Std"]));
 }
 check("rank all inherited graph rows unchanged",Object.keys(hp.graph).every(m=>same(rp.graph[m],hp.graph[m])));
 check("actual rank subtree project edges unchanged",Object.keys(rp.graph).every(m=>same(ap.graph[m],rp.graph[m])));
 check("all supplied accepted API identities join plan",["PrefixCertificate","PrefixInverse","FastInverse","ActualPrefix","ZeroGapASecondActual"].every(k=>{const found=Object.values(ap.providers).filter(r=>r.source.git_blob===I.api[k].pin.git_blob);return found.length===1&&same(found[0].source.bytes,I.api[k].pin.bytes)&&found[0].source.sha256===I.api[k].pin.sha256;}));
 check("early API identity joins pending row",same(ap.pending_providers[early].source,I.api.EarlyHelper.pin));
 const parentPeer=I.origin.headsPeerReport.body;
 check("independent heads peer exact selected source",parentPeer.includes(I.parent.source.pin.git_blob));
 return{schema:"p196-fixed-zero-rank-and-actual-independent-check-result-v1",status:checks.every(c=>c.pass)?"PASS_STATIC_SOURCE_API_DATA_CHECKS":"CHECK_FAILURE",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,
 operations:{native:0,Lean_kernel_decide:0,inverse_graph_regenerations:0,accepted_provider_replays:0,object_acquisitions:0,ref_actions:0},
 qualification:"Parses and compares the new literal certificate, proof assembly, original API declarations, audits and dependency rows. No inverse graph, old invariant/orbit or Lean kernel certificate is executed."};
};

function parseCertificate(source){
 const block=source.slice(source.indexOf("private def certificate : RankTree :=")+"private def certificate : RankTree :=".length,source.indexOf("\ndef filteredPredecessors"));
 const tokens=block.match(/\.node|\.empty|\(|\)|\[|\]|,|\d+/g)||[];
 if(tokens.join("")!==block.replace(/\s/g,""))throw Error("unexpected RankTree syntax");
 let i=0; const eat=t=>{if(tokens[i++]!==t)throw Error("expected "+t+" at "+(i-1));};
 const nat=()=>{const t=tokens[i++];if(!/^\d+$/.test(t||""))throw Error("nat");return Number(t);};
 function tree(){if(tokens[i]===".empty"){i++;return null;}eat("(");eat(".node");const pivot=nat();eat("[");const word=[];if(tokens[i]!=="]"){word.push(nat());while(tokens[i]===","){i++;word.push(nat());}}eat("]");const rank=nat(),left=tree(),right=tree();eat(")");return{pivot,word,rank,left,right};}
 const root=tree();if(i!==tokens.length)throw Error("unconsumed tree tokens");
 const nodes=[];function walk(t){if(t){walk(t.left);nodes.push(t);walk(t.right);}}walk(root);
 const rowRe=/private theorem checked_row_(\d+)\s*:\s*checkRow certificate filteredPredecessors (\[[\d,\s]+\]) (\d+)=true\s*:= by\s+decide/g;const rows=[...source.matchAll(rowRe)].map(m=>({index:Number(m[1]),word:JSON.parse(m[2]),rank:Number(m[3])}));
 const proof=source.slice(source.indexOf("private theorem checked_rows :"),source.indexOf("private theorem initial_lookup"));
 const expr=proof.slice(proof.indexOf("exact")+"exact".length).trim();const ts=expr.match(/⟨|⟩|,|True\.intro|checked_row_\d+/g)||[];if(ts.join("")!==expr.replace(/\s/g,""))throw Error("unexpected CheckedRows expression");
 let k=0;function term(){const t=ts[k++];if(t==="True.intro")return{empty:true};if(/^checked_row_\d+$/.test(t||""))return{index:Number(t.slice(12))};if(t==="⟨"){const out=[];out.push(term());while(ts[k]===","){k++;out.push(term());}if(ts[k++]!=="⟩")throw Error("tuple close");return{tuple:out};}throw Error("proof token "+t);}
 const assembled=term();if(k!==ts.length)throw Error("unconsumed proof tokens");return{root,nodes,rows,assembled,treeText:block.trim()};
}
