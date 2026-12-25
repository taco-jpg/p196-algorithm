import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSixComplete

/-! The phase6 residual and the earlier phase5 aligned image share the
same A and B. Their actual reverse scans exclude residual head16 in the
phase6-head16 branch. No independent source or carry is selected. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiveSevenHeadCoupling

private theorem phase6_sixteen_head_scalar
    (v c : Nat) (hv : v≤18) (hc : c≤1) :
    (v+1)%10+(16+(v+c)/10)%10≤16 ∧
      ((v+1)%10+(16+(v+c)/10)%10=16 →
        v=18 ∧ (v+c)/10=1) := by
  have hq : (v+c)/10≤1 := by omega
  have hm : (16+(v+c)/10)%10=6+(v+c)/10 := by omega
  have hr : (v+1)%10<10 := Nat.mod_lt _ (by decide)
  rw [hm]
  constructor
  · omega
  · intro hs
    have hq1 : (v+c)/10=1 := by omega
    have hr9 : (v+1)%10=9 := by omega
    by_cases hlt : v+1<10
    · have he := Nat.mod_eq_of_lt hlt
      omega
    · have he : (v+1)%10+10=v+1 := by omega
      exact ⟨by omega,hq1⟩

private theorem aligned_head_eighteen_scalar
    (v c : Nat) (hv : v≤18) (hc : c≤1)
    (hs : v%10+(v+c)%10=18) : v=9 ∧ c=0 := by
  have hleft : v%10<10 := Nat.mod_lt _ (by decide)
  have hright : (v+c)%10<10 := Nat.mod_lt _ (by decide)
  have hrem : v%10=9 := by omega
  have hv9 : v=9 := by
    by_cases hlt : v<10
    · have he := Nat.mod_eq_of_lt hlt
      omega
    · have he : v%10+10=v := by omega
      omega
  subst v
  have hc0 : c=0 := by
    have hcases : c=0 ∨ c=1 := by omega
    rcases hcases with hc0|hc1
    · exact hc0
    · subst c
      simp only [Nat.reduceAdd,Nat.reduceMod] at hs
      omega
  exact ⟨rfl,hc0⟩

private theorem residual_sixteen_head_data
    (A U : List Nat) (hA : bounded A) (hAne : A≠[])
    (hfull : PhaseSixSevenComplete.phase6Residual A 16=U++[4]) :
    U.headD 0≤16 ∧
      (U.headD 0=16 →
        A.headD 0=18 ∧ exitCarry A.reverse 0=1) := by
  cases U with
  | nil =>
    constructor
    · decide
    · intro hbad
      change (0 : Nat)=16 at hbad
      omega
  | cons u U =>
    cases A with
    | nil => exact False.elim (hAne rfl)
    | cons v C =>
      have hv : v≤18 := hA v List.mem_cons_self
      have hC : bounded C := by
        intro x hx
        exact hA x (List.mem_cons_of_mem v hx)
      let c := exitCarry C.reverse 0
      have hc : c≤1 := exit_bound C.reverse 0 (by decide)
        (fun x hx => hC x (List.mem_reverse.mp hx))
      have hrev : exitCarry (v::C).reverse 0=(v+c)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,c]
      have hcell :
          (v+1)%10+(16+(v+c)/10)%10=u := by
        have he := congrArg (fun W : List Nat => W.headD 0) hfull
        simpa only [PhaseSixSevenComplete.phase6Residual,Nat.reduceDiv,
          digits,List.cons_append,List.zipWith_cons_cons,List.headD_cons,
          hrev] using he
      obtain ⟨hle,hforce⟩ := phase6_sixteen_head_scalar v c hv hc
      constructor
      · change u≤16
        omega
      · intro hu
        change u=16 at hu
        obtain ⟨hv18,hout⟩ := hforce (hcell.trans hu)
        exact ⟨hv18,hrev.trans hout⟩

private theorem aligned_zero_one_head_eighteen_reverse_zero
    (B : List Nat) (hB : bounded B)
    (hhead :
      (N152CarrySeparation.NeutralRunInverse.aligned B 0 1).headD 0=18) :
    exitCarry B.reverse 1=0 := by
  cases B with
  | nil =>
    change (0 : Nat)=18 at hhead
    omega
  | cons v C =>
    have hv : v≤18 := hB v List.mem_cons_self
    have hC : bounded C := by
      intro x hx
      exact hB x (List.mem_cons_of_mem v hx)
    let c := exitCarry C.reverse 1
    have hc : c≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hcell : v%10+(v+c)%10=18 := by
      simpa only [aligned_cons,List.headD_cons,Nat.add_zero,c] using hhead
    obtain ⟨hv9,hc0⟩ := aligned_head_eighteen_scalar v c hv hc hcell
    have hrev : exitCarry (v::C).reverse 1=(v+c)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,c]
    rw [hrev,hv9,hc0]

/-- In the actual phase6-head16 arm, the phase5 reverse inlet1 exit rules
out the sole residual head16 possibility. Both scans use the original A/B. -/
theorem phase6_sixteen_actual_head_le_fifteen
    (U A B : List Nat)
    (hA : bounded A) (hAne : A≠[]) (hB : bounded B)
    (hBr : exitCarry B.reverse 1=1)
    (hrest : A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1)
    (hfull : PhaseSixSevenComplete.phase6Residual A 16=U++[4]) :
    U.headD 0≤15 := by
  obtain ⟨hle,hforce⟩ := residual_sixteen_head_data A U hA hAne hfull
  have hne : U.headD 0≠16 := by
    intro heq
    obtain ⟨hA18,hAr⟩ := hforce heq
    have himage :
        (N152CarrySeparation.NeutralRunInverse.aligned B 0 1).headD 0=18 := by
      simpa only [hrest] using hA18
    have hBzero := aligned_zero_one_head_eighteen_reverse_zero B hB himage
    exact (by decide : (0 : Nat)≠1) (hBzero.symm.trans hBr)
  omega

/-- Residual head16 selects the correlated phase6-head7 / phase5-head3
arm and its actual reverse-tail inlet1 exit0. -/
theorem phase7_head_sixteen_forces_phase6_seven
    (U A B : List Nat) (a b : Nat)
    (hA : bounded A) (hAne : A≠[]) (hB : bounded B)
    (hfront :
      (a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
      (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1))
    (hrest : A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1)
    (hfull : PhaseSixSevenComplete.phase6Residual A a=U++[4])
    (hhead : U.headD 0=16) :
    a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0 := by
  rcases hfront with hlow|⟨ha,hb,hBr⟩
  · exact hlow
  · subst a
    have hle := phase6_sixteen_actual_head_le_fifteen
      U A B hA hAne hB hBr hrest hfull
    omega

end PhaseFiveSevenHeadCoupling

/-- The original phase5/6/7/8 witness is retained once, with both new
head implications on those same U, A, B and their genuine reverse inlets. -/
theorem returning_phase5_seven_head_coupling
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ U a A b B, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      PhaseSixSevenComplete.phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 ∧
      Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1 ∧
      exitCarry (Q 5) 1=1 ∧ exitCarry (Q 5).reverse 1=0 ∧
      bounded B ∧ B≠[] ∧ Q 5=b::B ∧
      ((a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
       (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1)) ∧
      exitCarry B 0=1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      (U.headD 0=16 → a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∧
      (a=16 → U.headD 0≤15) := by
  obtain ⟨U,a,A,b,B,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
      hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest⟩ :=
    returning_phase5_six_seven_complete_cut Q h
  have hselect : U.headD 0=16 →
      a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0 :=
    PhaseFiveSevenHeadCoupling.phase7_head_sixteen_forces_phase6_seven
      U A B a b hA hAne hB hfront5 hrest hfull6
  have hbound : a=16 → U.headD 0≤15 := by
    intro ha
    have hBr : exitCarry B.reverse 1=1 := by
      rcases hfront5 with hlo|hhi
      · omega
      · exact hhi.2.2
    apply PhaseFiveSevenHeadCoupling.phase6_sixteen_actual_head_le_fifteen
      U A B hA hAne hB hBr hrest
    simpa only [ha] using hfull6
  exact ⟨U,a,A,b,B,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,hselect,hbound⟩

#print axioms PhaseFiveSevenHeadCoupling.phase6_sixteen_actual_head_le_fifteen
#print axioms PhaseFiveSevenHeadCoupling.phase7_head_sixteen_forces_phase6_seven
#print axioms returning_phase5_seven_head_coupling
end UniformCapLeftTailDynamics
