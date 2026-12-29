import H3FiniteBackPath
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J K : Nat}

theorem repeat_add_exact (q a b : Nat) :
    List.replicate (a+b) q = List.replicate a q++List.replicate b q := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,List.replicate_succ',ih,List.replicate_succ',List.append_assoc]

theorem run_repeat_cycle_multiple (G : DFA K) (s : Fin K) (q p : Nat)
    (h : G.run s (List.replicate p q)=s) (k : Nat) :
    G.run s (List.replicate (p*k) q)=s := by
  induction k with
  | zero => simp [DFA.run_nil]
  | succ k ih =>
    rw [Nat.mul_succ,repeat_add_exact,DFA.run_append,ih,h]

/-- Arbitrary finite, possibly noninvertible/noncommuting observer.
    Both repeat-segment states are synchronized on one positive even
    period, with an explicitly selected phase of the desired parity.
    No claim about preserving a prescribed pair of states. -/
theorem synchronized_unit_repeat_period (G : DFA K) (s t : Fin K)
    (q o : Nat) (r : Fin 2) :
    ∃ a p : Nat, 0<p ∧ p%2=0 ∧ a%2=r.val ∧
      ∀ k : Nat,
        G.run s (List.replicate (a+p*k) q)=G.run s (List.replicate a q) ∧
        G.run t (List.replicate (a+p*k) o)=G.run t (List.replicate a o) := by
  let L := (List.finRange K).flatMap (fun g => (List.finRange K).map (fun g' => (g,g')))
  let P (v : Fin K × Fin K) (B : Nat) :=
    ∃ n, B≤n ∧ n%2=r.val ∧ G.run s (List.replicate n q)=v.1 ∧ G.run t (List.replicate n o)=v.2
  have hm : ∀ v l m, l≤m → P v m → P v l := by
    intro v l m hle hn
    obtain ⟨n,hn,hr,hs,ht⟩ := hn
    exact ⟨n,Nat.le_trans hle hn,hr,hs,ht⟩
  have H : ∀ B, ∃ v∈L, P v B := by
    intro B
    let n := 2*B+r.val
    let v := (G.run s (List.replicate n q),G.run t (List.replicate n o))
    refine ⟨v,?_,n,?_,?_,rfl,rfl⟩
    · exact List.mem_flatMap.mpr ⟨v.1,List.mem_ofFn.mpr ⟨_,rfl⟩,
        List.mem_map.mpr ⟨v.2,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩
    · dsimp [n]; omega
    · dsimp [n]; have := r.isLt; omega
  obtain ⟨v,_,hv⟩ := finite_cofinal_fiber L P hm H
  obtain ⟨a,_,har,has,hat⟩ := hv 0
  obtain ⟨d,hd,hdr,hds,hdt⟩ := hv (a+1)
  let p := d-a
  have hp : 0<p := by dsimp [p]; omega
  have hpe : p%2=0 := by dsimp [p]; omega
  have hsum : a+p=d := by dsimp [p]; omega
  have hs : G.run (G.run s (List.replicate a q)) (List.replicate p q)=G.run s (List.replicate a q) := by
    rw [←DFA.run_append,←repeat_add_exact,hsum,hds,has]
  have ht : G.run (G.run t (List.replicate a o)) (List.replicate p o)=G.run t (List.replicate a o) := by
    rw [←DFA.run_append,←repeat_add_exact,hsum,hdt,hat]
  refine ⟨a,p,hp,hpe,har,?_⟩
  intro k
  constructor
  · rw [repeat_add_exact,DFA.run_append,run_repeat_cycle_multiple G _ q p hs k]
  · rw [repeat_add_exact,DFA.run_append,run_repeat_cycle_multiple G _ o p ht k]

/-- A generic original unit-loop witness family, including full
    segments and exact literal terminal centers. No transition-group
    axioms whatsoever. -/
def unitPumpWord (xs zs : List Nat) (q n : Nat) (z : Fin 11) : Word :=
  ⟨(xs++List.replicate n q)++zs,slotCenter z.val⟩

/-- For each desired physical source parity, every original unit-loop
    family offers a SYNCHRONIZED cofinal edge for some fixed pair of
    finite observer states. The witnesses have a common positive even
    repeat period and are exact original Links. -/
theorem unit_pump_action_tail (G : DFA K) (x y : FinalCell HCStates)
    (xs zs ys ws : List Nat) (q o : Nat)
    (hf : H3RFamily (fun n => unitPumpWord xs zs q n x.2)
      (fun n => unitPumpWord ys ws o n y.2) x y)
    (r : Fin 2) :
    ∃ a p : Nat, 0<p ∧ p%2=0 ∧ ∃ g g' : Fin K,
      (∀ k : Nat,
        let u := unitPumpWord xs zs q (a+p*k) x.2
        let v := unitPumpWord ys ws o (a+p*k) y.2
        u.pairs.length%2=r.val ∧ G.run G.start u.pairs=g ∧ G.run G.start v.pairs=g') ∧
      ∀ B, ActionTailEdge G B (x,r,g) (y,cellParity r x.2 y.2,g') := by
  let rr := parityOf (r.val+xs.length+zs.length)
  obtain ⟨a,p,hp,hpe,ha,hper⟩ := synchronized_unit_repeat_period G
    (G.run G.start xs) (G.run G.start ys) q o rr
  let g := G.run G.start (unitPumpWord xs zs q a x.2).pairs
  let g' := G.run G.start (unitPumpWord ys ws o a y.2).pairs
  have hrr : rr.val=(r.val+xs.length+zs.length)%2 := rfl
  have hpar : ∀ k : Nat, (a+p*k)%2=a%2 := by
    intro k
    rw [Nat.add_mod,Nat.mul_mod,hpe]
    simp
  have hk : ∀ k : Nat,
      let u := unitPumpWord xs zs q (a+p*k) x.2
      let v := unitPumpWord ys ws o (a+p*k) y.2
      u.pairs.length%2=r.val ∧ G.run G.start u.pairs=g ∧ G.run G.start v.pairs=g' := by
    intro k
    refine ⟨?_,?_,?_⟩
    · change (xs++List.replicate (a+p*k) q++zs).length%2=r.val
      simp only [List.length_append,List.length_replicate]
      rw [Nat.add_mod (xs.length+(a+p*k)) zs.length 2,
        Nat.add_mod xs.length (a+p*k) 2,hpar,ha,hrr]
      have := r.isLt
      omega
    · dsimp [g,unitPumpWord]
      rw [DFA.run_append,DFA.run_append,(hper k).1]
      rw [DFA.run_append,DFA.run_append]
    · dsimp [g',unitPumpWord]
      rw [DFA.run_append,DFA.run_append,(hper k).2]
      rw [DFA.run_append,DFA.run_append]
  refine ⟨a,p,hp,hpe,g,g',hk,?_⟩
  intro B
  let n := a+p*B
  let u := unitPumpWord xs zs q n x.2
  let v := unitPumpWord ys ws o n y.2
  obtain ⟨hl,huq,huc,hvq,hvc⟩ := hf n
  obtain ⟨hur,hug,hvg⟩ := hk B
  have hpB : B≤p*B := by
    simpa using Nat.mul_le_mul_right B (show 1≤p by omega)
  have hu : B≤u.pairs.length := by
    change B≤(xs++List.replicate (a+p*B) q++zs).length
    simp only [List.length_append,List.length_replicate]
    omega
  have hv := Nat.le_trans hu (link_pairs_mono hl)
  have hvr := link_mod_delta hl 2 r.val hur
  rw [huc,hvc] at hvr
  exact ⟨u,v,hl,hu,hv,huq,huc,hvq,hvc,hur,hvr,hug,hvg⟩

/-- A specific original family from HC(36,20,43) reaches its known
    target at a fixed pair of states for any finite observer, for each
    source parity. This does not say all source states are covered. -/
theorem h3c_arbitrary_observer_pump (G : DFA K) (r : Fin 2) :
    ∃ a p : Nat, 0<p ∧ p%2=0 ∧ ∃ g g' : Fin K,
      (∀ k : Nat,
        let u := unitPumpWord [9,9] [14] 9 (a+p*k) h3cPred0.2
        let v := unitPumpWord [10,9] [4,12] 9 (a+p*k) h3fPred.2
        u.pairs.length%2=r.val ∧ G.run G.start u.pairs=g ∧ G.run G.start v.pairs=g') ∧
      ∀ B, ActionTailEdge G B (h3cPred0,r,g) (h3fPred,cellParity r h3cPred0.2 h3fPred.2,g') := by
  apply unit_pump_action_tail G _ _ _ _ _ _ _ _ ?_ r
  intro n
  have hu : unitPumpWord [9,9] [14] 9 n h3cPred0.2=h3cU0 n := rfl
  have hv : unitPumpWord [10,9] [4,12] 9 n h3fPred.2=h3cV0 n := by
    simp only [unitPumpWord,h3cV0,h3cRaw0,h3bRow,Option.toList,List.append_assoc] <;> rfl
  simp only [hu,hv]
  exact h3cFamily0 n

#print axioms repeat_add_exact
#print axioms run_repeat_cycle_multiple
#print axioms synchronized_unit_repeat_period
#print axioms unitPumpWord
#print axioms unit_pump_action_tail
#print axioms h3c_arbitrary_observer_pump
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
