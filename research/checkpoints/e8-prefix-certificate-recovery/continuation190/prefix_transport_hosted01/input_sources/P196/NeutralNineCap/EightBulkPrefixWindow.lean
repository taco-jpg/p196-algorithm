import P196.NeutralNineCap.EightBulkPrefixReturn

/-! Exact periodization of a finite E8 prefix window.
Only endpoint prefix equality is used. Source inlets are copied from
the original window; no equality of endpoint inlets or whole caps is assumed.
This source is pending native Lean 4.19.0 verification. -/
namespace NeutralNineCap.EightBulkPrefixWindow

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkPrefixReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

theorem closed_prefix_window_periodic (depth k : Nat)
    (P : Nat → List Nat) (b : Nat → Nat) (hk : 0<k)
    (hrow : ∀ t, t<304*k →
      (P t).length=depth ∧ bounded (P t) ∧ b t≤1)
    (hstep : ∀ t, t<304*k →
      Step (EightBulkTwoColumnGraph.clock t) (P t) (P (t+1)) (b t))
    (hclose : P (304*k)=P 0) :
    PeriodicPrefixWalk depth k (periodicRow (304*k) P)
      (fun t => b (t%(304*k))) := by
  have hclock (t : Nat) :
      EightBulkTwoColumnGraph.clock (t%(304*k)) =
        EightBulkTwoColumnGraph.clock t := by
    apply Fin.ext
    exact Nat.mod_mod_of_dvd t (show 304∣304*k from ⟨k,rfl⟩)
  refine ⟨?_,?_,?_⟩
  · intro t
    exact hrow (t%(304*k)) (Nat.mod_lt _ (by omega))
  · intro t
    let j := t%(304*k)
    have hj : j<304*k := Nat.mod_lt _ (by omega)
    have he := hstep j hj
    have hc : EightBulkTwoColumnGraph.clock j =
        EightBulkTwoColumnGraph.clock t := hclock t
    have hm : (j+1)%(304*k)=(t+1)%(304*k) := by
      simp only [j,Nat.add_mod,Nat.mod_mod]
    have htarg : P (j+1)=P ((t+1)%(304*k)) := by
      by_cases hlast : j+1=304*k
      · have hz : (t+1)%(304*k)=0 := by
          rw [hlast,Nat.mod_self] at hm
          exact hm.symm
        rw [hlast,hz]
        exact hclose
      · have hlt : j+1<304*k := by omega
        have hh : j+1=(t+1)%(304*k) := by
          simpa only [Nat.mod_eq_of_lt hlt] using hm
        exact congrArg P hh
    rw [hc,htarg] at he
    simpa only [periodicRow,j] using he
  · intro t
    have hm : (t+304*k)%(304*k)=t%(304*k) := by
      simp only [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
    constructor
    · simp only [periodicRow,hm]
    · exact congrArg b hm

theorem closed_prefix_window_heads (depth k : Nat)
    (P : Nat → List Nat) (b : Nat → Nat)
    (hrigid : HeadRigid depth) (hk : 0<k)
    (hrow : ∀ t, t<304*k →
      (P t).length=depth ∧ bounded (P t) ∧ b t≤1)
    (hstep : ∀ t, t<304*k →
      Step (EightBulkTwoColumnGraph.clock t) (P t) (P (t+1)) (b t))
    (hclose : P (304*k)=P 0) :
    ∀ t, t<304*k → (P t).headD 0=(word t).headD 0 := by
  intro t ht
  have hh := hrigid k _ _ hk
    (closed_prefix_window_periodic depth k P b hk hrow hstep hclose) t
  simpa only [periodicRow,Nat.mod_eq_of_lt ht] using hh

theorem aligned_closed_window_heads (depth s k : Nat)
    (P : Nat → List Nat) (b : Nat → Nat)
    (hrigid : HeadRigid depth) (hs : s%304=0) (hk : 0<k)
    (hrow : ∀ t, t<304*k →
      (P (s+t)).length=depth ∧ bounded (P (s+t)) ∧ b (s+t)≤1)
    (hstep : ∀ t, t<304*k →
      Step (EightBulkTwoColumnGraph.clock (s+t))
        (P (s+t)) (P (s+t+1)) (b (s+t)))
    (hclose : P (s+304*k)=P s) :
    ∀ t, t<304*k →
      (P (s+t)).headD 0=(word (s+t)).headD 0 := by
  have hmod (t : Nat) : (s+t)%304=t%304 := by
    simp only [Nat.add_mod,hs,Nat.zero_add,Nat.mod_mod]
  have hclock (t : Nat) :
      EightBulkTwoColumnGraph.clock (s+t) =
        EightBulkTwoColumnGraph.clock t := by
    apply Fin.ext
    exact hmod t
  have hlocal : ∀ t, t<304*k →
      Step (EightBulkTwoColumnGraph.clock t)
        (P (s+t)) (P (s+(t+1))) (b (s+t)) := by
    intro t ht
    have he := hstep t ht
    simpa only [hclock t,Nat.add_assoc] using he
  have hp0 : (fun t => P (s+t)) (304*k) =
      (fun t => P (s+t)) 0 := by
    simpa only [Nat.add_zero] using hclose
  have hh := closed_prefix_window_heads depth k
    (fun t => P (s+t)) (fun t => b (s+t))
    hrigid hk hrow hlocal hp0
  intro t ht
  have hw : word (s+t)=word t := by
    calc
      word (s+t) = word ((s+t)%304) :=
        (existingPrefixWordClock (s+t)).symm
      _ = word (t%304) := congrArg word (hmod t)
      _ = word t := existingPrefixWordClock t
  exact (hh t ht).trans (congrArg (fun W : List Nat => W.headD 0) hw).symm

theorem repeated_aligned_prefix_heads (depth i j : Nat)
    (P : Nat → List Nat) (b : Nat → Nat)
    (hrigid : HeadRigid depth) (hij : i<j)
    (hrow : ∀ t, t<304*j →
      (P t).length=depth ∧ bounded (P t) ∧ b t≤1)
    (hstep : ∀ t, t<304*j →
      Step (EightBulkTwoColumnGraph.clock t) (P t) (P (t+1)) (b t))
    (hclose : P (304*j)=P (304*i)) :
    ∀ t, t<304*(j-i) →
      (P (304*i+t)).headD 0=(word (304*i+t)).headD 0 := by
  refine aligned_closed_window_heads depth (304*i) (j-i) P b
    hrigid ?_ (by omega) ?_ ?_ ?_
  · simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]
  · intro t ht
    exact hrow (304*i+t) (by omega)
  · intro t ht
    exact hstep (304*i+t) (by omega)
  · have hb : 304*i+304*(j-i)=304*j := by omega
    simpa only [hb] using hclose

theorem wrong_head_no_aligned_prefix_return (depth i j : Nat)
    (P : Nat → List Nat) (b : Nat → Nat)
    (hrigid : HeadRigid depth) (hij : i<j)
    (hrow : ∀ t, t<304*j →
      (P t).length=depth ∧ bounded (P t) ∧ b t≤1)
    (hstep : ∀ t, t<304*j →
      Step (EightBulkTwoColumnGraph.clock t) (P t) (P (t+1)) (b t))
    (hbad : (P (304*i)).headD 0≠(word (304*i)).headD 0) :
    P (304*j)≠P (304*i) := by
  intro hclose
  have hh := repeated_aligned_prefix_heads depth i j P b
    hrigid hij hrow hstep hclose 0 (by omega)
  exact hbad (by simpa only [Nat.add_zero] using hh)

#print axioms closed_prefix_window_periodic
#print axioms closed_prefix_window_heads
#print axioms aligned_closed_window_heads
#print axioms repeated_aligned_prefix_heads
#print axioms wrong_head_no_aligned_prefix_return

end NeutralNineCap.EightBulkPrefixWindow
