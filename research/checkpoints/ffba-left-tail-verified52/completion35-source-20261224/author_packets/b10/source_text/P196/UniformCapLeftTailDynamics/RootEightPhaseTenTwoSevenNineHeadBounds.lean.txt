import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNextFronts

/-! SAME B10 phase9 source bounds from the complete aligned word.
No original word, terminal cell, or computed reverse carry is replaced.
These are necessary conditions, not an exclusion or a cap witness. -/
namespace UniformCapLeftTailDynamics.PhaseTenTwoSevenNineHeadBounds
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem aligned_length (D : List Nat) (l k : Nat) :
    (N152CarrySeparation.NeutralRunInverse.aligned D l k).length=D.length := by
  induction D generalizing l with
  | nil => rfl
  | cons d D ih =>
    simp only [aligned_cons,List.length_cons,ih]

/-- The reverse outlet of the SAME source bounds its first coefficient
above. The opposite reverse outlet of its complete aligned target bounds
it below. Both heads come from explicit nonempty words. -/
theorem aligned_source_head_four_to_nine
    (A D : List Nat) (z l k : Nat)
    (hA : bounded A) (hAne : A≠[])
    (hD : bounded D) (hDne : D≠[])
    (hl : l≤1) (hk : k≤1)
    (hDr : exitCarry D.reverse 1=0)
    (hAr : exitCarry A.reverse k=1)
    (himage : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D l 1) :
    4≤D.headD 0 ∧ D.headD 0≤9 := by
  cases D with
  | nil => exact False.elim (hDne rfl)
  | cons d P =>
    have hP : bounded P := by
      intro x hx
      exact hD x (List.mem_cons_of_mem d hx)
    let c := exitCarry P.reverse 1
    have hc : c≤1 := exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hdzero : (d+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hDr
    have hd9 : d≤9 := by omega
    cases A with
    | nil => exact False.elim (hAne rfl)
    | cons a C =>
      have hC : bounded C := by
        intro x hx
        exact hA x (List.mem_cons_of_mem a hx)
      let e := exitCarry C.reverse k
      have he : e≤1 := exit_bound C.reverse k hk
        (fun x hx => hC x (List.mem_reverse.mp hx))
      have haone : (a+e)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,e] using hAr
      have ha9 : 9≤a := by omega
      have hh := congrArg (fun W : List Nat => W.headD 0) himage
      have hcell : a=(d+l)%10+(d+c)%10 := by
        simpa only [List.cons_append,List.headD_cons,aligned_cons,c] using hh
      have hd4 : 4≤d := by
        by_cases h : 4≤d
        · exact h
        · have hdl : d+l<10 := by omega
          have hdc : d+c<10 := by omega
          rw [Nat.mod_eq_of_lt hdl,Nat.mod_eq_of_lt hdc] at hcell
          omega
      exact ⟨hd4,hd9⟩

private theorem complete_residual_lengths
    (A D E F : List Nat) (z b x c : Nat)
    (hAne : A≠[])
    (hAimage : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1)
    (hresidual : PhaseTenTwoSevenSource.phase8Residual E x=D++[16])
    (hEimage : E=N152CarrySeparation.NeutralRunInverse.aligned F c 0++[8]) :
    D.length=A.length+2 ∧ F.length=A.length+1 ∧ 2≤F.length := by
  have h1 := congrArg List.length hAimage
  have hDlen : D.length=A.length+2 := by
    simpa only [List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd,aligned_length] using h1.symm
  have hreslen :
      (PhaseTenTwoSevenSource.phase8Residual E x).length=E.length+1 := by
    simp [PhaseTenTwoSevenSource.phase8Residual,List.length_zipWith,digits_length]
  have h2 := congrArg List.length hresidual
  have hED : E.length=D.length := by
    rw [hreslen] at h2
    simp only [List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd] at h2
    omega
  have h3 := congrArg List.length hEimage
  have hEF : E.length=F.length+1 := by
    simpa only [List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd,aligned_length] using h3
  have hFlen : F.length=A.length+1 := by omega
  have hApos : 0<A.length := by
    cases A with
    | nil => exact False.elim (hAne rfl)
    | cons a C => simp only [List.length_cons]; omega
  exact ⟨hDlen,hFlen,by omega⟩

#print axioms aligned_source_head_four_to_nine
end UniformCapLeftTailDynamics.PhaseTenTwoSevenNineHeadBounds

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseEightSixteenPrefix PhaseTenNineElevenSource PhaseNineTwoCellSource
open PhaseSevenTwelveOneSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Preserve the complete previous phase7 producer output, then append the
same D head bounds and exact length relations from its terminal cells. -/
theorem returning_phase10_two_seven_phase9_head_bounds
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R A T : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (htrace : PhaseTenTwoSevenCompleteSourceTrace Q R z A T) :
    PhaseTenTwoSevenCompleteSourceTrace Q R z A T ∧
      ∃ b D a x E U r s F, bounded D ∧ D≠[] ∧ Q 9=11::b::D ∧
        (b=4 ∨ b=9) ∧ exitCarry D.reverse 1=0 ∧
        exitCarry D ((b+1)/10)=1 ∧
        A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1 ∧
        bounded E ∧ E≠[] ∧ Q 8=a::x::E ∧ (a=3 ∨ a=12) ∧
        PhaseTenTwoSevenSource.Phase8TwoSevenFront b x (exitCarry (x::E).reverse 0) ∧
        (x+(a+1)/10)/10=x/10 ∧
        PhaseTenTwoSevenSource.phase8Residual E x=D++[16] ∧
        Q 7=8::U ∧ bounded U ∧ U≠[] ∧ exitCarry U.reverse 0=1 ∧
        exitCarry U 0=0 ∧
        Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
        exitCarry (Q 8) 1=0 ∧ U=r::s::F ∧ bounded F ∧ F≠[] ∧
        ((a=3 ∧ r=11 ∧ exitCarry (s::F).reverse 0=1) ∨
         (a=12 ∧ r=16 ∧ exitCarry (s::F).reverse 0=0)) ∧
        PhaseTenTwoSevenSource.Phase7SecondSource x s (exitCarry F.reverse 0)
          (exitCarry (s::F).reverse 0) ∧
        (s+1)/10=exitCarry (s::F).reverse 0 ∧
        exitCarry F (exitCarry (s::F).reverse 0)=0 ∧
        E=N152CarrySeparation.NeutralRunInverse.aligned F
          (exitCarry (s::F).reverse 0) 0++[8] ∧
        a=3 ∧ r=11 ∧ exitCarry (s::F).reverse 0=1 ∧
        PhaseSevenTwoSevenJoint.FourFronts b x
          (exitCarry (x::E).reverse 0) s (exitCarry F.reverse 0) ∧
        s≤14 ∧ PhaseSevenNextFronts.ThreeB10Fronts b x
          (exitCarry (x::E).reverse 0) s (exitCarry F.reverse 0) ∧
        4≤D.headD 0 ∧ D.headD 0≤9 ∧
        D.length=A.length+2 ∧ F.length=A.length+1 ∧ 2≤F.length := by
  obtain ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
      hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
      h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint,
      hs14,hthree⟩ :=
    returning_phase10_two_seven_phase7_three_fronts Q h R A T z hrow10 htrace
  have hsource := htrace
  rcases hsource with ⟨hA,hAne,hRword,hAr,_⟩
  have hl : (b+1)/10≤1 := by rcases hb with rfl|rfl <;> decide
  have hk : (z+1)/10≤1 := by rcases hz with rfl|rfl <;> decide
  obtain ⟨hD4,hD9⟩ :=
    PhaseTenTwoSevenNineHeadBounds.aligned_source_head_four_to_nine
      A D z ((b+1)/10) ((z+1)/10) hA hAne hD hDne hl hk hDr hAr hAimage
  obtain ⟨hDlen,hFlen,hFtwo⟩ :=
    PhaseTenTwoSevenNineHeadBounds.complete_residual_lengths
      A D E F z b x (exitCarry (s::F).reverse 0) hAne hAimage hresidual hEimage
  exact ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
    hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
    h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint,
    hs14,hthree,hD4,hD9,hDlen,hFlen,hFtwo⟩

/-- The old producer selects B once. Its original common trace and complete
B10 source supplier are preserved literally; the added bounds are on the
same actual Q9 and Q7 tails, not a separately selected word. -/
theorem returning_phase10_two_early_branch_phase9_bounds
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let V := PhaseTwelvePrefix.phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned
        (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
    ∃ B, PhaseTenEarlyTwoBranchTrace Q V B ∧
      (B.headD 0=10 → ∃ A T, PhaseTenTwoSevenCompleteSourceTrace Q R z A T) ∧
      (B.headD 0=10 →
        4≤(Q 9).tail.tail.headD 0 ∧ (Q 9).tail.tail.headD 0≤9 ∧
        2≤(Q 7).tail.tail.tail.length) := by
  let V := PhaseTwelvePrefix.phase12Prefix
    (N152CarrySeparation.NeutralRunInverse.aligned
      (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
  obtain ⟨B,hbase,hsource⟩ :=
    returning_phase10_two_early_branch_complete_sources Q h R z hz hrow10
  refine ⟨B,hbase,hsource,?_⟩
  intro hB10
  obtain ⟨A,T,htrace⟩ := hsource hB10
  obtain ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
      hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
      h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint,
      hs14,hthree,hD4,hD9,hDlen,hFlen,hFtwo⟩ :=
    returning_phase10_two_seven_phase9_head_bounds Q h R A T z hz hrow10 htrace
  constructor
  · simpa only [h9word,List.tail_cons,List.headD_cons] using hD4
  constructor
  · simpa only [h9word,List.tail_cons,List.headD_cons] using hD9
  · simpa only [h7word,hUword,List.tail_cons] using hFtwo

#print axioms returning_phase10_two_seven_phase9_head_bounds
#print axioms returning_phase10_two_early_branch_phase9_bounds
end UniformCapLeftTailDynamics
