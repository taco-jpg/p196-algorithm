// Deterministic source/data rendering from immutable saved adjacency only.
// No inverse queries, native Lean execution, or repository mutation.

function prepareCycleExitData(analysis) {
  const key=w=>w.join(","),code=w=>w.reduce((n,x)=>19*n+x,1);
  const phases=analysis.named_cycle.phases;
  if(phases.length!==9||new Set(phases.map(key)).size!==9)throw Error("phase mismatch");
  const graph=new Map(analysis.named_cycle.complete_cone_rows.map(n=>[key(n.target),n]));
  const phaseSet=new Set(phases.map(key));
  const phaseExits=phases.map((p,i)=>{
    const row=graph.get(key(p));if(!row)throw Error("missing named row");
    const sources=[...new Set(row.rows.map(r=>key(r.source)))];
    const internal=sources.filter(k=>phaseSet.has(k));
    if(internal.length!==1||internal[0]!==key(phases[(i+1)%9]))throw Error("additional internal arc");
    return sources.filter(k=>!phaseSet.has(k)).map(k=>k.split(",").map(Number))
      .sort((a,b)=>code(a)-code(b));
  });
  const closedWords=analysis.named_cycle.rows.flatMap(r=>r.exits.filter(e=>e.closed_acyclic_in_saved_graph).map(e=>e.word))
    .sort((a,b)=>code(a)-code(b));
  const frontier=analysis.named_cycle.unexpanded_exit_obligations.map(e=>e.word).sort((a,b)=>code(a)-code(b));
  if(closedWords.length!==20||frontier.length!==32||
    new Set([...closedWords,...frontier].map(key)).size!==52)throw Error("exit partition mismatch");
  const seen=new Set(),active=new Set(),rank=new Map();
  function visit(k) {
    if(rank.has(k))return rank.get(k);
    if(active.has(k)||phaseSet.has(k))throw Error("cycle in supposedly closed exit cone");
    const n=graph.get(k);if(!n)throw Error("missing successor in closed exit cone: "+k);
    active.add(k);seen.add(k);let r=0;
    for(const q of new Set(n.rows.map(p=>key(p.source))))r=Math.max(r,visit(q)+1);
    active.delete(k);rank.set(k,r);return r;
  }
  for(const p of closedWords)visit(key(p));
  const rows=[...seen].map(k=>({word:k.split(",").map(Number),rank:rank.get(k),
    ports:graph.get(k).rows,origins:graph.get(k).origins})).sort((a,b)=>code(a.word)-code(b.word));
  rows.forEach((r,i)=>r.index=i);
  const closed=closedWords.map(word=>({word,rank:rank.get(key(word))}));
  function tree(a){
    if(!a.length)return null;const m=Math.floor(a.length/2);
    return {row:a[m],left:tree(a.slice(0,m)),right:tree(a.slice(m+1))};
  }
  return {phases,phaseExits,closed,frontier,rows,tree:tree(rows),
    row_count:rows.length,max_rank:Math.max(...rows.map(r=>r.rank)),
    internal_arcs_exactly_named:true,closed_child_rows_complete:true};
}

function cycleExitProposition(data, expanded=false) {
  const ns="P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleExits";
  const lift="P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleSixthLift";
  let s=`    CheckedRows exitRankTree prefixPredecessors ∧
    (∀ (i : Fin 9) (q : List Nat),
      q ∈ prefixPredecessors (cycleWord i) ↔
        q = cycleNext i ∨ q ∈ phaseExits i) ∧
    (∀ (i : Fin 9) (q : List Nat), q ∈ phaseExits i →
      q ∉ cycleWords ∧ (q ∈ closedExitWords ∨ q ∈ frontierWords)) ∧
    (closedExitWords.length = 20 ∧ frontierWords.length = 32 ∧
      (closedExitWords ++ frontierWords).Nodup) ∧
    (∀ q : List Nat, q ∈ closedExitWords ++ frontierWords →
      ∃ i : Fin 9, q ∈ phaseExits i) ∧
    (∀ (p : List Nat) (r : Nat), (p, r) ∈ closedExitTable →
      lookup exitRankTree p = some r ∧ r ≤ 7 ∧
      (∀ (n : Nat) (z : List Nat), BackPath LongCompatible n p z → n ≤ r)) ∧
    (∀ p : List Nat, p ∈ closedExitWords →
      (∀ (n : Nat) (z : List Nat), BackPath LongCompatible n p z → n ≤ 7) ∧
      (∀ z : List Nat, ¬ BackPath LongCompatible 8 p z)) ∧
    (∀ (x : Fin 19) (z : List Nat),
      ¬ BackPath
        (fun p q : List Nat => q ∈ ${lift}.sixCyclePredecessors p)
        10 ([1,4,5,9,15] ++ [x.val]) z)`;
  if(!expanded)return s;
  const word=w=>"["+w.join(",")+"]";
  const words=ws=>"["+ws.map(word).join(",")+"]";
  const match=(xs,render)=>"(match i.val with\n"+xs.map((x,j)=>
    "        | "+(j===xs.length-1?"_":j)+" => "+render(x)).join("\n")+")";
  s=s.replace(/\bcycleWord i\b/g,match(data.phases,word));
  s=s.replace(/\bcycleNext i\b/g,match(data.phases.map((_,i)=>data.phases[(i+1)%9]),word));
  s=s.replace(/\bphaseExits i\b/g,"("+match(data.phaseExits,words)+" : List (List Nat))");
  s=s.replace(/\bcycleWords\b/g,"("+words(data.phases)+" : List (List Nat))");
  s=s.replace(/\bclosedExitWords\b/g,"("+words(data.closed.map(r=>r.word))+" : List (List Nat))");
  s=s.replace(/\bfrontierWords\b/g,"("+words(data.frontier)+" : List (List Nat))");
  s=s.replace(/\bclosedExitTable\b/g,"(["+data.closed.map(r=>"("+word(r.word)+", "+r.rank+")").join(",")+"] : List (List Nat × Nat))");
  s=s.replace(/\bexitRankTree\b/g,ns+".exitRankTree");
  const filter=`((prefixPredecessors p).filter (fun q => decide (
${data.phases.map((p,i)=>"          (p.take 5 = "+word(p)+" ∧ q.take 5 = "+word(data.phases[(i+1)%9])+")").join(" ∨\n")})))`;
  s=s.replace(lift+".sixCyclePredecessors p",filter);
  return s;
}

function renderCycleExitSource(data) {
  const word=w=>"["+w.join(",")+"]";
  const words=ws=>"["+ws.map(word).join(",")+"]";
  const code=w=>w.reduce((n,x)=>19*n+x,1);
  const pad=n=>String(n).padStart(3,"0");
  const match=(name,xs,render,type)=>`def ${name} (i : Fin 9) : ${type} :=\n  match i.val with\n`+
    xs.map((x,j)=>`  | ${j===xs.length-1?"_":j} => ${render(x)}`).join("\n")+"\n";
  function tree(t,indent=0){
    if(t===null)return"RankTree.empty";
    const sp=" ".repeat(indent);
    return `(RankTree.node ${code(t.row.word)} ${word(t.row.word)} ${t.row.rank}\n${sp}  ${tree(t.left,indent+2)}\n${sp}  ${tree(t.right,indent+2)})`;
  }
  function allProof(t){
    return t===null?"True.intro":`⟨${allProof(t.left)}, checked_row_${pad(t.row.index)}, ${allProof(t.right)}⟩`;
  }
  let s=`import P196.Agent104P620Witness.PrefixInverse
import P196.Agent104P620Witness.PrefixCertificate
import P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleSixthLift

/-!
UNCOMPILED partial reduction for the already saved named five-prefix cycle.
Input adjacency snapshot: a2674d053e97a9aa2374280271f9ceca002f6840.
Every target row below is checked against the ORIGINAL prefixPredecessors.
No saved child list is assumed complete by the theorem.

The nine original rows have exactly their named internal successor or the
displayed phase-specific external exits. Their52 distinct exits partition into
20 closed roots and32 explicitly unresolved frontier words.
The20 closed roots share an86-node rank tree containing every cached descendant;
no missing successor is included as an empty or closed row.

The original accepted SixthLift54 no10-edge restricted-phase consequence is
imported unchanged from sourcef66d9a371ebf0039fa22ee6910f2c44d79dca275,
run51712455112, evidencee37ca581684a8b267a10f718a521f71066d6233f.
This theorem does not close the32 exits, the larger S/Q frontier, or a full
six-prefix ancestry relation. It asserts no actual196 membership or P196 verdict.
-/

namespace P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleExits
open SevenColumn SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def cycleWords : List (List Nat) := ${words(data.phases)}

${match("cycleWord",data.phases,word,"List Nat")}
${match("cycleNext",data.phases.map((_,i)=>data.phases[(i+1)%9]),word,"List Nat")}
${match("phaseExits",data.phaseExits,words,"List (List Nat)")}
def closedExitTable : List (List Nat × Nat) :=
  [${data.closed.map(r=>"("+word(r.word)+", "+r.rank+")").join(",\n   ")}]

def closedExitWords : List (List Nat) := closedExitTable.map Prod.fst

def frontierWords : List (List Nat) :=
  ${words(data.frontier)}

def exitRankTree : RankTree :=
${tree(data.tree)}

private def phaseChecked (i : Fin 9) : Prop :=
  ((prefixPredecessors (cycleWord i)).all
    (fun q => decide (q = cycleNext i ∨ q ∈ phaseExits i)) = true) ∧
  ((cycleNext i :: phaseExits i).all
    (fun q => decide (q ∈ prefixPredecessors (cycleWord i))) = true) ∧
  ((phaseExits i).all (fun q =>
    decide (q ∉ cycleWords ∧ (q ∈ closedExitWords ∨ q ∈ frontierWords))) = true)

`;
  for(let i=0;i<9;i++)s+=`private theorem checked_phase_${pad(i)} :
    phaseChecked (⟨${i}, by decide⟩ : Fin 9) := by
  unfold phaseChecked
  decide

`;
  s+=`private theorem checked_phases (i : Fin 9) : phaseChecked i := by
  have hlt : i.val < 9 := i.isLt
  have hcases : ${Array.from({length:9},(_,i)=>"i.val = "+i).join(" ∨ ")} := by omega
  rcases hcases with ${Array.from({length:9},(_,i)=>"h"+i).join(" | ")}
`;
  for(let i=0;i<9;i++)s+=`  · have hi : i = (⟨${i}, by decide⟩ : Fin 9) := Fin.ext h${i}
    exact Eq.mpr (congrArg phaseChecked hi) checked_phase_${pad(i)}
`;
  s+="\n";
  for(const row of data.rows)s+=`private theorem checked_row_${pad(row.index)} :
    checkRow exitRankTree prefixPredecessors ${word(row.word)} ${row.rank} = true := by
  decide

`;
  s+=`private theorem checked_rows :
    CheckedRows exitRankTree prefixPredecessors := by
  exact ${allProof(data.tree)}

private theorem checked_initials :
    closedExitTable.all (fun pr =>
      decide (lookup exitRankTree pr.1 = some pr.2 ∧ pr.2 ≤ 7)) = true := by
  decide

private theorem checked_partition :
    closedExitWords.length = 20 ∧ frontierWords.length = 32 ∧
    (closedExitWords ++ frontierWords).Nodup ∧
    ((closedExitWords ++ frontierWords).all
      (fun q => decide (q ∈ phaseExits (⟨0, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨1, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨2, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨3, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨4, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨5, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨6, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨7, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨8, by decide⟩ : Fin 9))) = true) := by
  decide

private theorem closed_root_bounds (p : List Nat) (r : Nat)
    (hpr : (p, r) ∈ closedExitTable) :
    lookup exitRankTree p = some r ∧ r ≤ 7 ∧
    (∀ (n : Nat) (z : List Nat), BackPath LongCompatible n p z → n ≤ r) := by
  have hp : lookup exitRankTree p = some r ∧ r ≤ 7 :=
    of_decide_eq_true ((List.all_eq_true.mp checked_initials) (p, r) hpr)
  refine ⟨hp.1, hp.2, ?_⟩
  intro n z hpath
  obtain ⟨s, _hs, hlen⟩ := backPath_rank checked_rows
    (fun _ _ hedge => longCompatible_mem_prefixPredecessors hedge) hpath hp.1
  omega

private theorem uniform_closed_bounds (p : List Nat) (hp : p ∈ closedExitWords) :
    (∀ (n : Nat) (z : List Nat), BackPath LongCompatible n p z → n ≤ 7) ∧
    (∀ z : List Nat, ¬ BackPath LongCompatible 8 p z) := by
  change p ∈ closedExitTable.map Prod.fst at hp
  obtain ⟨⟨q, r⟩, hqr, hqp⟩ := List.mem_map.mp hp
  change q = p at hqp
  have hb := closed_root_bounds q r hqr
  have hr7 : r ≤ 7 := hb.2.1
  constructor
  · intro n z hpath
    have hlen := hb.2.2 n z (hqp.symm ▸ hpath)
    omega
  · intro z hpath
    have hlen := hb.2.2 8 z (hqp.symm ▸ hpath)
    omega

/-- Complete original cycle rows, checked closed exits, explicit unresolved
frontier, and the already accepted restricted sixth-column consequence. -/
theorem saved_cycle_exit_certificate :
${cycleExitProposition(data)} := by
  refine ⟨checked_rows, ?_, ?_,
    ⟨checked_partition.1, checked_partition.2.1, checked_partition.2.2.1⟩,
    ?_, closed_root_bounds, uniform_closed_bounds,
    P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleSixthLift.sixth_column_cycle_certificate.2.2⟩
  · intro i q
    constructor
    · intro hq
      exact of_decide_eq_true ((List.all_eq_true.mp (checked_phases i).1) q hq)
    · intro hq
      have hm : q ∈ cycleNext i :: phaseExits i := List.mem_cons.mpr hq
      exact of_decide_eq_true ((List.all_eq_true.mp (checked_phases i).2.1) q hm)
  · intro i q hq
    exact of_decide_eq_true ((List.all_eq_true.mp (checked_phases i).2.2) q hq)
  · intro q hq
    have hm : q ∈ phaseExits (⟨0, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨1, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨2, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨3, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨4, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨5, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨6, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨7, by decide⟩ : Fin 9) ∨
        q ∈ phaseExits (⟨8, by decide⟩ : Fin 9) :=
      of_decide_eq_true ((List.all_eq_true.mp checked_partition.2.2.2) q hq)
    rcases hm with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact ⟨(⟨0, by decide⟩ : Fin 9), h0⟩
    · exact ⟨(⟨1, by decide⟩ : Fin 9), h1⟩
    · exact ⟨(⟨2, by decide⟩ : Fin 9), h2⟩
    · exact ⟨(⟨3, by decide⟩ : Fin 9), h3⟩
    · exact ⟨(⟨4, by decide⟩ : Fin 9), h4⟩
    · exact ⟨(⟨5, by decide⟩ : Fin 9), h5⟩
    · exact ⟨(⟨6, by decide⟩ : Fin 9), h6⟩
    · exact ⟨(⟨7, by decide⟩ : Fin 9), h7⟩
    · exact ⟨(⟨8, by decide⟩ : Fin 9), h8⟩
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleExits.saved_cycle_exit_certificate

end P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleExits
`;
  return s;
}

function renderCycleExitAudit(data) {
  const endpoint="P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleExits.saved_cycle_exit_certificate";
  return `import P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleExits

/-!
Fully expanded intended type for the new partial cycle-exit certificate.
All nine phase words, all52 phase-specific exits, the20 exact rank entries,
the32 unresolved words and the original sixth-column filter are literal.
Only the untrusted checked rank-tree constant is referenced by its full name.
Source remains UNCOMPILED until the root-owned strict gate.
-/
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

#check (${endpoint} :
${cycleExitProposition(data,true)})

#print axioms ${endpoint}
`;
}

export function generateCycleExitCertificate(analysis) {
  const data = prepareCycleExitData(analysis);
  return {data, source: renderCycleExitSource(data), audit: renderCycleExitAudit(data)};
}
