"use strict";
const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const check=(name,ok,evidence)=>checks.push({name,passed:!!ok,...(evidence===undefined?{}:{evidence})});
const ws=s=>s.replace(/\s+/g," ").trim();
const pinEq=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
for(const [group,files] of [["selected",I.selected],["original",I.originals]])for(const [k,v]of Object.entries(files))check(group+" whole identity "+k,pinEq(H.pin(v.body),v.pin));
for(const k of ["saved_data","saved_projection","saved_generator","author_packet","author_report"])check("whole identity "+k,pinEq(H.pin(I[k].body),I[k].pin));
const S=I.selected.Source.body,F=I.selected.Full.body,M=I.selected.Imported.body,P=JSON.parse(I.selected.Plan.body),D=JSON.parse(I.saved_data.body),old4=JSON.parse(I.originals.Original4.body),old5=JSON.parse(I.originals.Original5.body),Q=JSON.parse(I.originals.QualifiedDonor.body),A=JSON.parse(I.author_packet.body),projection=JSON.parse(I.saved_projection.body),target=P.targets[0];
const module="P196.Direct196Overflow.COneAOneG42FourConditionalNineCaps",space="Direct196Overflow.COneAOneG42FourConditionalNineCaps";
const names=["familyHead","recordedBlocks","cached_tree_coverage","recorded_case","actual_four_heads_eighth_ne_nine"];
const roots=[[14,2,8,9,4,12,17],[14,11,8,9,4,3,17],[14,11,8,18,4,12,17],[14,11,17,18,13,12,17]];
check("four exact selected roots",same(D.roots,roots));
check("existing fifth cap excluded from new family",!D.roots.some(w=>same(w,[14,11,17,18,4,12,17])));
check("saved raw source anchors",D.original_sources.origin4===I.originals.Original4.pin.git_blob&&D.original_sources.origin5===I.originals.Original5.pin.git_blob);
check("original offset descriptors",old4.parent_nodes===14353&&old5.parent_node_count===15853&&old5.parent_blob===I.originals.Original4.pin.git_blob);
check("13 unique saved raw records and no missing row",D.records.length===13&&new Set(D.records.map(r=>JSON.stringify(r.word))).size===13&&D.missing.length===0);
for(const r of D.records){
 const old=r.origin===4?old4.added[r.index-old4.parent_nodes]:r.origin===5?old5.added[r.index-old5.parent_node_count]:null;
 check("saved original record at global index "+r.index,old&&same(old.word,r.word)&&same(old.all,r.all)&&same(old.edges,r.edges),{origin:r.origin,word:r.word});
 check("saved record list lengths and digits "+r.index,[r.word,...r.all,...r.edges].every(w=>w.length===7&&w.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
 if(Object.prototype.hasOwnProperty.call(r,"blocked"))check("literal blocked metadata "+r.index,same(r.blocked,old.blocked));
 if(Object.prototype.hasOwnProperty.call(r,"fast_slow_agree"))check("literal historical agreement flag "+r.index,r.fast_slow_agree===old.fast_slow_agree);
}
const raw=new Map(D.records.map(r=>[JSON.stringify(r.word),r]));
const rec=w=>raw.get(JSON.stringify(w));
const derived=[];
for(const root of roots){
 const blocks=[],visited=[];
 for(const a of rec(root).all){
  visited.push(a);
  const rowA=rec(a);check("saved intermediate record exists "+JSON.stringify(a),!!rowA);
  for(const b of rowA.all){
   const rowB=rec(b);check("saved deepest record exists "+JSON.stringify(b),!!rowB);
   for(const c of rowB.all)blocks.push([c,b,a,root]);
  }
 }
 derived.push(blocks);
}
check("all paths from saved raw lists retained",derived.reduce((n,a)=>n+a.length,0)===127);
const defBody=name=>{const begin=S.indexOf("def "+name+" ");if(begin<0)throw Error("missing definition "+name);const a=S.indexOf(":=",begin)+2;const rest=S.slice(a);const end=rest.search(/\n(?:\n)*(?:set_option|(?:private )?(?:def|theorem)|#print|end)\b/);return rest.slice(0,end<0?rest.length:end).trim();};
const familyBody=defBody("familyHead"),blocksBody=defBody("recordedBlocks");
const numericLists=body=>{const out=[];for(let i=0;i<body.length;i++){if(body[i]!=="[")continue;let depth=0,j=i;for(;j<body.length;j++){if(body[j]==="[")depth++;if(body[j]==="]")depth--;if(depth===0)break;}const literal=body.slice(i,j+1);if(!/^[\[\],\d\s]+$/.test(literal))throw Error("not a numeric list");out.push(JSON.parse(literal));i=j;}return out;};
const sourceRoots=numericLists(familyBody),sourceBlocks=numericLists(blocksBody);
check("source family body contains exactly four roots",same(sourceRoots,roots));
check("source recordedBlocks has four branch bodies",sourceBlocks.length===4);
const counts=[65,33,21,8],empties=[64,32,20,8],rejects=[1,1,1,0];
for(let v=0;v<4;v++){
 const f=D.families[v];
 check("family root at variant "+v,same(f.root,roots[v]));
 check("source branch complete saved path order "+v,same(sourceBlocks[v],derived[v]));
 check("saved family path count "+v,f.blocks.length===counts[v]&&derived[v].length===counts[v]);
 check("saved classification counts "+v,f.empty===empties[v]&&f.rejected===rejects[v]&&f.open===0);
 for(let i=0;i<f.blocks.length;i++){
  const block=f.blocks[i],list=derived[v][i],oldest=list[0],parent=list[1],row=rec(parent);
  check("literal saved/source/raw path "+v+":"+i,same(block.heads,list)&&same(sourceBlocks[v][i],list));
  const wasRetained=row.edges.some(w=>same(w,oldest));
  check("original oldest filter label "+v+":"+i,block.oldest_retained===wasRetained&&block.closed===(!wasRetained||block.allowed_oldest.length===0));
 }
 check("projection report preserves saved counts "+v,same(projection.families[v],{root:roots[v],paths:counts[v],empty:empties[v],rejected:rejects[v],open:0}));
}
check("known empty intermediate branch preserved",rec([7,5,14,9,1,11,18])?.all.length===0&&rec(roots[1]).all.some(w=>same(w,[7,5,14,9,1,11,18])));
const rejected=D.families.flatMap(f=>f.blocks).filter(b=>!b.oldest_retained&&b.allowed_oldest.length>0);
check("all three nonempty oldest rejections retained",rejected.length===3&&same(rejected.map(b=>b.heads[0]),[[1,15,5,5,17,15,13],[1,16,7,15,14,14,13],[1,16,7,16,17,5,14]]));
for(const b of rejected){const r=rec(b.heads[1]),o=old5.added[r.index-old5.parent_node_count];check("rejection is in exact original blocked list "+r.index,o.blocked.some(w=>same(w,b.heads[0])));}
check("saved projected-empty count only, no reevaluation",D.families.flatMap(f=>f.blocks).filter(b=>b.allowed_oldest.length===0).length===124);
check("saved computation status qualified",D.status==="SAVED_ROWS_BOUNDARY_CHECK_NOT_LEAN_VERIFIED"&&D.inverse_calls===0&&D.pruning_calls===0);
const decl=name=>{
 const re=new RegExp("^(?:private )?(def|theorem) "+name+"\\b","m"),m=S.match(re);if(!m)throw Error("missing decl "+name);
 const start=m.index+m[0].length,end=S.indexOf(":=",start);return S.slice(start,end).trim();
};
for(const c of target.contracts){
 const name=c.name.slice(space.length+1),h=decl(name);
 check("contract header literal "+name,h===c.header);
 if(c.kind==="definition"){
  const b=defBody(name);
  check("contract definition body literal "+name,b===c.body);
  check("full audit complete literal body "+name,F.includes("example (variant : Fin 4) : "+c.name+" variant =\n  "+b+" := rfl"));
 }else{
  check("full theorem header and ordered application "+name,F.includes("example "+h+" :=\n  "+c.name+" "+c.arguments));
 }
}
const prints=s=>[...s.matchAll(/^#print axioms ([\w.]+)/gm)].map(m=>m[1].startsWith(space+".")?m[1]:space+"."+m[1]);
check("source prints five selected declarations",same(prints(S),names.map(n=>space+"."+n)));
check("full audit prints five selected declarations",same(prints(F),names.map(n=>space+"."+n)));
check("imported audit prints five selected declarations",same(prints(M),names.map(n=>space+"."+n)));
check("imported audit five full type checks",same([...M.matchAll(/^#check ([\w.]+)/gm)].map(m=>m[1]),names.map(n=>space+"."+n)));
check("5/0/10/5 event contract",same(P.ordered_native_events,[5,0,10,5])&&same(A.graph.events,[5,0,10,5]));
for(const k of ["source","audit","imported_audit"])check("target pin "+k,pinEq(target[k],I.selected[{source:"Source",audit:"Full",imported_audit:"Imported"}[k]].pin));
check("target source-only with no object",target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
check("source imports literal target graph",same([...S.matchAll(/^import ([\w.]+)/gm)].map(m=>m[1]),target.imports)&&same(P.graph[module],target.imports));
check("three new kernel checks stay explicit",S.split("decide +kernel").length-1===3&&S.includes("private theorem all_raw_paths_checked")&&S.includes("private theorem all_recorded_cases")&&S.includes("private theorem family_fields"));
check("raw certificate universally covers three unfiltered predecessor levels",ws(S).includes(ws("∀ variant : Fin 4, (fastPrefixPredecessors (familyHead variant)).all (fun a => (fastPrefixPredecessors a).all (fun b => (fastPrefixPredecessors b).all (fun c => decide ([c,b,a,familyHead variant] ∈ recordedBlocks variant)))) = true")));
check("coverage proof applies three all membership implications",ws(S).includes(ws('have checkA := (List.all_eq_true.mp (all_raw_paths_checked variant)) a ha have checkB := (List.all_eq_true.mp checkA) b hb exact of_decide_eq_true ((List.all_eq_true.mp checkB) c hc)')));
check("recorded disjunction uses explicit lookup Boolean and allowed9",ws(S).includes(ws('decide (¬ (lookupC Agent124.FwdW3.fset (SevenColumn.Certificate.wordCode ((hs.getD 0 []).take 3))).isSome = true ∨ propagate hs [9]=[])')));
check("Mem defining API is original Boolean lookup",I.originals.Forward.body.includes("def Mem (t : CodeTree) (w : List Nat) : Prop := (lookupC t (wordCode w)).isSome = true"));
check("exact private previous supplier namespace",S.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BActualFourEighteenFiveHighBlock")&&S.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BActualFourEighteenFiveHighBlock"));
check("three same-row predecessor applications retained",(S.match(/reuseG42ConditionalPrevious\[previous_with_fast_head\]/g)||[]).length===3);
check("previous API requires current positive clock and width8",I.api_excerpts.previous.includes("(clock : 0<t) (room : 8≤n)")&&I.api_excerpts.previous.includes("n≤K+1 ∧ 7≤K ∧ Admissible K (columnSum e K)")&&I.api_excerpts.previous.includes("PhysicalStep K n (columnSum e K) (columnSum d n)"));
check("same ordered canonical predecessor chain",ws(S).includes(ws("reuseG42ConditionalPrevious[previous_with_fast_head] t n d (familyHead variant) (by omega) (by omega) can head"))&&ws(S).includes(ws("reuseG42ConditionalPrevious[previous_with_fast_head] (t-1) nA a (wordPrefix (columnSum a nA) 7) (by omega) (by omega) canA rfl"))&&ws(S).includes(ws("reuseG42ConditionalPrevious[previous_with_fast_head] ((t-1)-1) nB b (wordPrefix (columnSum b nB) 7) (by omega) (by omega) canB rfl")));
check("original numeric width and canonical uniqueness",S.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&S.includes("SevenColumnKernel.PalindromeBridge.canonical_unique can canE")&&I.originals.Foundation.body.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&I.originals.Canonical.body.includes("L = W ∧ ∀ i, i < L → d i = e i"));
check("room14 and clock21 are derived inside proof",S.includes("have room : 14≤n")&&S.includes("have clock : 21≤t := by omega"));
check("public theorem contains no clock or width guard",decl("actual_four_heads_eighth_ne_nine")==="(variant : Fin 4) (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 7=familyHead variant) :\n    columnSum d n 7≠9");
check("actual oldest invariant has exact nested clock and canonical witness",ws(S).includes(ws("Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two (((t-1)-1)-1) nC c canC (by omega)"))&&I.api_excerpts.actualClock.includes("(afterTwo : 2≤t)"));
check("oldest take3 converted to actual prefix3",S.includes("change ¬ Mem Agent124.FwdW3.fset (wordPrefix (columnSum c nC) 3) at rejected"));
check("original segment definition permits literal take3 reduction",I.api_excerpts.wordPrefix.includes("| n + 1 => q start :: segment q (start + 1) n")&&I.api_excerpts.wordPrefix.includes("wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
for(const [source,targetWidth,targetRow,step]of [["C","nB","b nB","stepC"],["B","nA","a nA","stepB"],["A","n","d n","stepA"]])check("trace complete source "+source+" map into "+targetWidth,S.includes("refine ⟨by omega,ad"+source+","+targetWidth+",columnSum "+targetRow+","+step+".1,"+step+".2,rfl,?_⟩"));
check("accepted physical trace keeps whole map and own width",I.api_excerpts.PhysicalTrace.includes("8 ≤ n ∧ Admissible n q")&&I.api_excerpts.PhysicalTrace.includes("nextWidth q n = m")&&I.api_excerpts.PhysicalTrace.includes("(∀ i, i < m → nextColumns q n i = r i)"));
check("conditional allowed singleton9 supplied to accepted endpoint",ws(S).includes(ws("have permitted : columnSum d n 7 ∈ [9] := by simpa only [List.mem_singleton] using nine"))&&ws(S).includes(ws("trace [9] permitted emptyActual")));
check("accepted endpoint takes supplied allowed list and final membership",I.api_excerpts.TraceEmpty.includes("(allowed : List Nat) (permitted : z 7 ∈ allowed)")&&I.api_excerpts.TraceEmpty.includes("(empty : propagate (wordPrefix q 7 :: words) allowed = [])"));
check("no replacement trace projection or inverse function declared",!/^def (?:propagate|liftCandidates|fastPrefixPredecessors)\b/m.test(S));
check("no unsupported tactic or proof bypass introduced",!/\b(?:sorry|admit|native_decide|by_contra)\b|^axiom\s/m.test(S));
check("11 small widths handled",S.includes("n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨\n      n=10 ∨ n=11 ∨ n=12 ∨ n=13")&&(S.match(/have symmetric := ad\.2\.2\.2\.1/g)||[]).length===10&&S.includes("have center := ad.2.2.2.2 6"));
check("width9 uses distinct coordinates3 and5",S.includes("rw [show n-1-3=5 by omega] at symmetric")&&S.includes("rcases h3 with case0 | case0 <;> rcases h5 with case1 | case1 <;> omega"));
check("original admissibility includes symmetry and center parity",I.originals.Foundation.body.includes("(∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
check("89 provider names literal",same(Object.keys(P.providers),Object.keys(Q.providers))&&Object.keys(P.providers).length===89);
for(const [name,row]of Object.entries(P.providers))check("literal qualified provider "+name,same(row,Q.providers[name]));
check("zero pending rows",Object.keys(P.pending_providers).length===0&&P.pending_provider_count===0&&P.pending_custody_only.length===0);
check("declared original83 and accepted6",P.original_provider_count===83&&P.accepted_followon_provider_count===6&&P.provider_count===89);
const graph=P.graph,standard=new Set(P.standard_roots),nodes=Object.keys(graph),reachable=new Set();
function visit(n){if(standard.has(n)||reachable.has(n))return;reachable.add(n);for(const p of graph[n]??[])visit(p);}
visit(module);
check("90 nodes155 project edges all reachable",nodes.length===90&&reachable.size===90&&Object.values(graph).reduce((n,ps)=>n+ps.filter(p=>!standard.has(p)).length,0)===155&&P.project_import_edges===155);
check("declared graph counts match",P.node_count===90&&P.reachable_node_count===90&&P.target_count===1);
for(const [name,row]of Object.entries(P.providers))check("provider imports exact graph "+name,same(row.imports,graph[name]));
const order=P.topological_order,where=new Map(order.map((n,i)=>[n,i]));
check("topological order has every project node once",order.length===90&&new Set(order).size===90&&nodes.every(n=>where.has(n)));
check("all graph dependencies are defined and preceding",nodes.every(n=>graph[n].every(p=>standard.has(p)||(where.has(p)&&where.get(p)<where.get(n)))));
for(const [key,name]of [["ActualHigh","P196.Direct196Overflow.BActualFourEighteenFiveHighBlock"],["Trace","P196.Direct196Overflow.EighthBoundaryTrace"],["Clock","P196.Direct196Overflow.ActualPrefixFromTwo"],["Foundation","P196.Foundations.LychrelDigitSums"],["Canonical","P196.Agent104P620Witness.PalindromeBridge"]])check("exact actual API provider "+key,pinEq(P.providers[name].source,I.originals[key].pin)&&!!P.providers[name].object);
check("donor qualification pointer literal",P.parents.qualified_rows_plan===I.originals.QualifiedDonor.pin.git_blob);
check("saved data/generator plan pins exact",pinEq(P.parents.saved_raw_paths,I.saved_data.pin)&&pinEq(P.parents.saved_projection_generator,I.saved_generator.pin));
return {schema:"p196.four-conditional-nine.distinct-result.v1",passed:checks.filter(c=>c.passed).length,failed:checks.filter(c=>!c.passed).length,checks,scope:"Source/API/literal saved-list coverage only; saved propagation values inspected but not reevaluated. Three kernel certificates remain NOT_RUN.",native_calls:0,provider_calls:0,kernel_calls:0,inverse_calls:0,projection_calls:0,pruning_calls:0,orbit_calls:0};
