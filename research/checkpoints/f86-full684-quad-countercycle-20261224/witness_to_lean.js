return function buildQuadCertificate(witness,input) {
  if(!witness||witness.rows.length!==684||!witness.actual_closure||witness.physical_cap!==false)
    throw Error("A retained literal closed necessary-graph witness is required.");
  for(const r of witness.rows)if(r.length!==6||r.some((x,i)=>!Number.isInteger(x)||x<0||x>(i===5?1:18)))
    throw Error("Literal row bounds");
  const at=t=>input.phaseWords[t%114][2];
  const badHead=witness.rows.findIndex((r,t)=>r[0]!==at(t));
  const badThree=witness.rows.findIndex((r,t)=>r.slice(0,3).some((v,j)=>v!==input.phaseWords[t%114][(2+j)%3]));
  const root=witness.rows[0].slice(0,4);
  if(![4,13].includes(root[0])||![6,15].includes(root[1]))throw Error("Accepted root-pair filter");
  let source="import P196.PeriodicCapReturn.Full684RetainedPrefix\n\n"+
"/-! A literal closed walk in the necessary four-coefficient prefix graph.\n"+
"Every actual row and the 683-to-0 edge are checked by the Lean kernel.\n"+
"The fifth source coefficient and suffix carry are edge witnesses only.\n"+
"This is not a physical cap or a result about the seed 196. -/\n"+
"namespace PeriodicCapReturn.Full684QuadCountercycle\n"+
"open N152CarrySeparation\n"+
"open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier\n"+
"open N228SpatialThreeBulk PeriodicCapReturn.Full684RetainedPrefix\n"+
"set_option autoImplicit false\nset_option Elab.async false\n"+
"set_option maxRecDepth 100000\nset_option maxHeartbeats 32000000\n\n"+
"def rows : List (List Nat) := [\n"+witness.rows.map(r=>"  ["+r.join(",")+"]").join(",\n")+"\n]\n\n"+
"def row (t : Nat) : List Nat := rows.getD t []\n"+
"def candidate (t : Nat) : List Nat :=\n"+
"  [(row t).getD 0 0,(row t).getD 1 0,(row t).getD 2 0,(row t).getD 3 0]\n\n"+
"private def Check (t : Nat) : Prop :=\n"+
"  let r := row t\n"+
"  let q := candidate ((t+1)%684)\n"+
"  r.length=6 ∧ r.getD 0 0≤18 ∧ r.getD 1 0≤18 ∧ r.getD 2 0≤18 ∧\n"+
"    r.getD 3 0≤18 ∧ r.getD 4 0≤18 ∧ r.getD 5 0≤1 ∧\n"+
"      (prefixFrame (rightFrameAt t 2) ((word t 2++candidate t)++[r.getD 4 0])\n"+
"        (r.getD 5 0)).take (targetPrefix 2 t q).length = targetPrefix 2 t q\n\n"+
"private instance (t : Nat) : Decidable (Check t) := by\n  unfold Check\n  infer_instance\n\n"+
"private theorem checked_rows : ∀ t : Fin 684, Check t.val := by\n  decide +kernel\n\n"+
"theorem abstract_cycle : Cycle684 4 2 candidate := by\n"+
"  constructor\n"+
"  · intro t ht\n"+
"    have hc := checked_rows ⟨t,ht⟩\n"+
"    refine ⟨rfl,?_⟩\n"+
"    intro v hv\n"+
"    change v∈[(row t).getD 0 0,(row t).getD 1 0,(row t).getD 2 0,(row t).getD 3 0] at hv\n"+
"    simp only [List.mem_cons,List.mem_singleton] at hv\n"+
"    have h0 := hc.2.1\n    have h1 := hc.2.2.1\n"+
"    have h2 := hc.2.2.2.1\n    have h3 := hc.2.2.2.2.1\n    omega\n"+
"  · intro t ht\n"+
"    have hs := checked_rows ⟨t,ht⟩\n"+
"    have hd := hs.2.2.2.2.2.1\n"+
"    have he := hs.2.2.2.2.2.2.1\n"+
"    refine ⟨⟨(row t).getD 4 0,by omega⟩,⟨(row t).getD 5 0,by omega⟩,?_⟩\n"+
"    exact hs.2.2.2.2.2.2.2\n\n"+
"theorem accepted_root_pair :\n"+
"    ((candidate 0).getD 0 0=4 ∨ (candidate 0).getD 0 0=13) ∧\n"+
"    ((candidate 0).getD 1 0=6 ∨ (candidate 0).getD 1 0=15) := by\n  decide +kernel\n\n";
  const endpoints=["abstract_cycle","accepted_root_pair"];
  if(badHead>=0){
    source+="theorem nonbulk_head_at_anchor : (candidate "+badHead+").getD 0 0≠cell "+badHead+" 2 := by\n  decide +kernel\n\n";
    source+="theorem filtered_quad_cycle_does_not_force_bulk_heads :\n"+
"    ∃ p : Nat → List Nat, Cycle684 4 2 p ∧\n"+
"      (((p 0).getD 0 0=4 ∨ (p 0).getD 0 0=13) ∧\n"+
"        ((p 0).getD 1 0=6 ∨ (p 0).getD 1 0=15)) ∧\n"+
"      (p "+badHead+").getD 0 0≠cell "+badHead+" 2 :=\n"+
"  ⟨candidate,abstract_cycle,accepted_root_pair,nonbulk_head_at_anchor⟩\n\n";
    endpoints.push("nonbulk_head_at_anchor","filtered_quad_cycle_does_not_force_bulk_heads");
  }
  if(badThree>=0){
    source+="theorem nonbulk_three_at_anchor : (candidate "+badThree+").take 3≠word "+badThree+" 2 := by\n  decide +kernel\n\n";
    source+="theorem filtered_quad_cycle_does_not_force_bulk_three :\n"+
"    ∃ p : Nat → List Nat, Cycle684 4 2 p ∧\n"+
"      (((p 0).getD 0 0=4 ∨ (p 0).getD 0 0=13) ∧\n"+
"        ((p 0).getD 1 0=6 ∨ (p 0).getD 1 0=15)) ∧\n"+
"      (p "+badThree+").take 3≠word "+badThree+" 2 :=\n"+
"  ⟨candidate,abstract_cycle,accepted_root_pair,nonbulk_three_at_anchor⟩\n\n";
    endpoints.push("nonbulk_three_at_anchor","filtered_quad_cycle_does_not_force_bulk_three");
  }
  for(const ep of endpoints)source+="#print axioms "+ep+"\n";
  source+="end PeriodicCapReturn.Full684QuadCountercycle\n";
  return {source,endpoints: endpoints.map(x=>"PeriodicCapReturn.Full684QuadCountercycle."+x),badHead,badThree,root,Lean_compiled:false};
};