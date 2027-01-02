import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveCoupledTrace

/-! The complete phase50 terminal16 map is constrained by the genuine
phase51 reverse inlet1 guard. All earlier same-Q traces remain present. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFortySixFiftyComplete PhaseThirtyThreeTwelveCoupledTrace
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiftyHeadExclusion

theorem phase51_sixteen_reverse_guard (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 51) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    exitCarry A.reverse 1=0 := by
  have hex : exitCarry (A++[16,16]).reverse 1=exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 51).prefix0=true := rfl
  have hp1 : (tableFrame 51).prefix1=false := rfl
  have hg : (if exitCarry A.reverse 1=0 then true else false)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  by_cases hz : exitCarry A.reverse 1=0
  · exact hz
  · simp [hz] at hg

private theorem phase50_bad_head_scalar (d r z : Nat)
    (hz : z≤9) (he : z=d%10+1+(d+r)/10) :
    d≠9 ∧ d≠18 := by
  constructor
  · intro hd
    subst d
    have hh : z=10+(9+r)/10 := by
      simpa only [Nat.reduceMod,Nat.reduceAdd] using he
    omega
  · intro hd
    subst d
    have hh : z=9+(18+r)/10 := by
      simpa only [Nat.reduceMod,Nat.reduceAdd] using he
    have hq : 1≤(18+r)/10 := by omega
    omega

/-- The terminal16 equation is retained. The target is nonempty because
its actual reverse inlet1 exits0; an empty source already has head0. -/
theorem phase50_nine_eighteen_exclusion
    (D Z : List Nat) (hZr : exitCarry Z.reverse 1=0)
    (hmap : phase50Prefix D=Z++[16]) :
    D.headD 0≠9 ∧ D.headD 0≠18 := by
  cases D with
  | nil => decide
  | cons d A =>
    cases Z with
    | nil =>
      have hh : (1:Nat)=0 := by
        simpa only [List.reverse_nil,exitCarry] using hZr
      omega
    | cons z B =>
      have hzq : (z+exitCarry B.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hZr
      have hz : z≤9 := by omega
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      have hc : d%10+(1+(d+exitCarry A.reverse 0)/10)=z := by
        simpa only [phase50Prefix,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,Nat.add_zero] using hh
      have he : z=d%10+1+(d+exitCarry A.reverse 0)/10 := by omega
      exact phase50_bad_head_scalar d (exitCarry A.reverse 0) z hz he

private theorem phase49_port_scalar (a c d : Nat)
    (hc : c≤1) (hzero : a+c<10)
    (hfirst : d=(a+1)%10+a+c) (hd9 : d≠9) (hd18 : d≠18) :
    a≠9 ∧ (a=4 → c=1) ∧ (a=8 → c=0) := by
  refine ⟨?_,?_,?_⟩
  · intro ha
    have hc0 : c=0 := by omega
    have hbad : d=9 := by
      simpa only [ha,hc0,Nat.reduceAdd,Nat.reduceMod] using hfirst
    exact hd9 hbad
  · intro ha
    by_cases hc0 : c=0
    · have hbad : d=9 := by
        simpa only [ha,hc0,Nat.reduceAdd,Nat.reduceMod] using hfirst
      exact False.elim (hd9 hbad)
    · omega
  · intro ha
    by_cases hc0 : c=0
    · exact hc0
    · have hc1 : c=1 := by omega
      have hbad : d=18 := by
        simpa only [ha,hc1,Nat.reduceAdd,Nat.reduceMod] using hfirst
      exact False.elim (hd18 hbad)

/-- The following carry is the actual reverse0 outlet of A.tail. -/
theorem phase49_four_eight_following_ports
    (A D : List Nat) (hA : bounded A)
    (hAr : exitCarry A.reverse 0=0)
    (hword : D=N152CarrySeparation.NeutralRunInverse.aligned A 1 0)
    (hD9 : D.headD 0≠9) (hD18 : D.headD 0≠18) :
    A.headD 0≠9 ∧
      (A.headD 0=4 → exitCarry A.tail.reverse 0=1) ∧
      (A.headD 0=8 → exitCarry A.tail.reverse 0=0) := by
  cases A with
  | nil => decide
  | cons a A =>
    have htail : bounded A := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    let c := exitCarry A.reverse 0
    have hc : c≤1 := exit_bound A.reverse 0 (by decide)
      (by simpa [bounded] using htail)
    have hq : (a+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hAr
    have hzero : a+c<10 := by omega
    have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt hzero
    have hfirst : D.headD 0=(a+1)%10+a+c := by
      have hh := congrArg (fun X : List Nat => X.headD 0)
        (hword.trans (aligned_cons a A 1 0))
      change D.headD 0=(a+1)%10+(a+c)%10 at hh
      simpa only [hm,Nat.add_assoc] using hh
    have hs := phase49_port_scalar a c (D.headD 0) hc hzero hfirst hD9 hD18
    simpa only [List.headD_cons,List.tail_cons,c] using hs

abbrev FiftyHeadTrace (Q : Nat → List Nat) : Prop :=
  Accept (leftFrame (tableFrame 51) 1 7 14)
    (Q 51++[16,16]) (Q 52++[14,14]) ∧
    exitCarry (Q 51).reverse 1=0 ∧
    (Q 50).headD 0≠9 ∧ (Q 50).headD 0≠18 ∧
    (Q 49).headD 0≠9 ∧
    ((Q 49).headD 0=4 → exitCarry (Q 49).tail.reverse 0=1) ∧
    ((Q 49).headD 0=8 → exitCarry (Q 49).tail.reverse 0=0)

/-- The entire eleven-predicate coupled trace is retained. No fresh
earlier witness is selected for the phase49/50 consequences. -/
theorem returning_phase50_head_exclusions
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q := by
  have hkeep := returning_phase33_head12_complete_coupling Q h
  have he51 := h 51 (by decide)
  change Accept (leftFrame (tableFrame 51) 1 7 14)
    (Q 51++[16,16]) (Q 52++[14,14]) at he51
  have h51r := phase51_sixteen_reverse_guard (Q 51) (Q 52) he51
  have htrace := hkeep.2.2.2.2.2.1
  obtain ⟨hEdges,U,h45word,hU,hUne,hUr,h45r,h46word,
    h46,h47,h48,h49,h50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := htrace
  have h50heads := phase50_nine_eighteen_exclusion (Q 50) (Q 51) h51r h50map
  have h49ports := phase49_four_eight_following_ports
    (Q 49) (Q 50) h49 h49r h50word h50heads.1 h50heads.2
  exact ⟨hkeep,he51,h51r,h50heads.1,h50heads.2,
    h49ports.1,h49ports.2.1,h49ports.2.2⟩

#print axioms phase51_sixteen_reverse_guard
#print axioms phase50_nine_eighteen_exclusion
#print axioms phase49_four_eight_following_ports
#print axioms returning_phase50_head_exclusions
end PhaseFiftyHeadExclusion
end UniformCapLeftTailDynamics
