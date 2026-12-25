import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenTwoSevenFourthBounds
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenElevenNextLower

/-! Six correlated fourth-cell states in the same B10 third10 arm.
Both complete phase6/8 residuals and the original physical words remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseSevenTwoSevenFourthBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSevenTenSixHeads

abbrev SixHeadRows (f c u d : Nat) : Prop :=
  (f=5 ∧ c=1 ∧ u=12 ∧ d=4) ∨
  (f=6 ∧ c=0 ∧ u=13 ∧ d=5) ∨
  (f=6 ∧ c=1 ∧ u=14 ∧ d=6) ∨
  (f=7 ∧ c=0 ∧ u=15 ∧ d=7) ∨
  (f=7 ∧ c=1 ∧ u=16 ∧ d=8) ∨
  (f=8 ∧ c=0 ∧ u=17 ∧ d=9)

private theorem six_linear_rows (f c u d : Nat)
    (hf5 : 5≤f) (hf8 : f≤8) (hc : c≤1)
    (hu : u=2*f+1+c) (hd : d+8=u) (hd4 : 4≤d) (hd9 : d≤9) :
    SixHeadRows f c u d := by
  have hf : f=5 ∨ f=6 ∨ f=7 ∨ f=8 := by omega
  rcases hf with h5|h6|h7|h8
  · have hc1 : c=1 := by omega
    exact Or.inl ⟨h5,hc1,by omega,by omega⟩
  · have hb : c=0 ∨ c=1 := by omega
    rcases hb with h0|h1
    · exact Or.inr (Or.inl ⟨h6,h0,by omega,by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h6,h1,by omega,by omega⟩))
  · have hb : c=0 ∨ c=1 := by omega
    rcases hb with h0|h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h7,h0,by omega,by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7,h1,by omega,by omega⟩))))
  · have hc0 : c=0 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h8,hc0,by omega,by omega⟩))))

/-- All four row coordinates are read from the same actual F/E/D.
The tail carry is exitCarry F.tail.reverse 0, and terminal8 remains
inside E while its genuine reverse inlet0 outlet is determined. -/
theorem phase8_one_aligned_source_six_heads
    (F E D : List Nat)
    (hF : bounded F) (hE : bounded E) (hFne : F≠[]) (hDne : D≠[])
    (hFzero : exitCarry F.reverse 0=0)
    (hEimage : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hresidual : PhaseTenTwoSevenSource.phase8Residual E 1=D++[16])
    (hDfour : 4≤D.headD 0) (hDnine : D.headD 0≤9)
    (hFfive : 5≤F.headD 0) :
    SixHeadRows (F.headD 0) (exitCarry F.tail.reverse 0)
      (E.headD 0) (D.headD 0) ∧ exitCarry E.reverse 0=1 := by
  have hupper := (phase8_one_aligned_source_bounds F E D hF hE hFne hDne
    hFzero hEimage hresidual hDfour hDnine).2
  cases F with
  | nil => exact False.elim (hFne rfl)
  | cons f G =>
    have hf5 : 5≤f := by simpa only [List.headD_cons] using hFfive
    have hf8 : f≤8 := by simpa only [List.headD_cons] using hupper
    have hG : bounded G := by
      intro x hx
      exact hF x (List.mem_cons_of_mem f hx)
    let c := exitCarry G.reverse 0
    have hc : c≤1 := exit_bound G.reverse 0 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    let u := (f+1)%10+(f+c)%10
    let C := N152CarrySeparation.NeutralRunInverse.aligned G ((f+1)/10) 0++[8]
    have hEword : E=u::C := by
      simpa only [aligned_cons,List.cons_append,c,u,C] using hEimage
    have hlinear : u=2*f+1+c := by
      have h1 : (f+1)%10=f+1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (f+c)%10=f+c := Nat.mod_eq_of_lt (by omega)
      dsimp only [u]
      rw [h1,h2]
      omega
    have hu11 : 11≤u := by omega
    have hu18 : u≤18 := by omega
    have hC : bounded C := by
      intro x hx
      apply hE x
      rw [hEword]
      exact List.mem_cons_of_mem u hx
    let e := exitCarry C.reverse 0
    have he : e≤1 := exit_bound C.reverse 0 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hEr : exitCarry E.reverse 0=1 := by
      rw [hEword,List.reverse_cons,exit_append]
      change (u+e)/10=1
      omega
    have hDcat : (D++[16]).headD 0=D.headD 0 := by
      cases D with
      | nil => exact False.elim (hDne rfl)
      | cons d H => rfl
    have hh := congrArg (fun W : List Nat => W.headD 0) hresidual
    have hhead : u%10+2=D.headD 0 := by
      have hh' : (u+1/10)%10+(1+exitCarry E.reverse 0)%10=D.headD 0 := by
        simpa only [PhaseTenTwoSevenSource.phase8Residual,hEword,digits,
          List.cons_append,List.zipWith_cons_cons,List.headD_cons,hDcat] using hh
      simpa only [hEr,Nat.reduceDiv,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hh'
    have hrelation : D.headD 0+8=u := by omega
    have hrows := six_linear_rows f c u (D.headD 0)
      hf5 hf8 hc hlinear hrelation hDfour hDnine
    refine ⟨?_,hEr⟩
    simpa only [List.headD_cons,List.tail_cons,hEword,c] using hrows

end PhaseSevenTenSixHeads

/-- Preserve the previous same-B conclusion literally, then join the
actual early lower bound with the same phase8 residual and tail carry. -/
theorem returning_phase10_two_seven_third10_six_heads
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
        2≤(Q 7).tail.tail.tail.length) ∧
      (B.headD 0=10 →
        ((Q 7).tail.tail.headD 0=10 →
          1≤(Q 7).tail.tail.tail.headD 0 ∧ (Q 7).tail.tail.tail.headD 0≤8) ∧
        ((Q 7).tail.tail.headD 0=12 →
          9≤(Q 7).tail.tail.tail.headD 0 ∧ (Q 7).tail.tail.tail.headD 0≤15)) ∧
      (B.headD 0=10 → (Q 7).tail.tail.headD 0=10 →
        ∃ A T b D E F a6 m6 n6 K,
          PhaseTenTwoSevenCompleteSourceTrace Q R z A T ∧
          bounded D ∧ D≠[] ∧ Q 9=11::b::D ∧ (b=4 ∨ b=9) ∧
          exitCarry D.reverse 1=0 ∧ exitCarry D ((b+1)/10)=1 ∧
          A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1 ∧
          bounded E ∧ E≠[] ∧ Q 8=3::1::E ∧ exitCarry (Q 8) 1=0 ∧
          bounded F ∧ F≠[] ∧ Q 7=8::11::10::F ∧
          exitCarry F.reverse 0=0 ∧ exitCarry F 1=0 ∧
          E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] ∧
          PhaseTenTwoSevenSource.phase8Residual E 1=D++[16] ∧
          5≤F.headD 0 ∧ F.headD 0≤8 ∧
          PhaseSevenTenSixHeads.SixHeadRows (F.headD 0)
            (exitCarry F.tail.reverse 0) (E.headD 0) (D.headD 0) ∧
          exitCarry E.reverse 0=1 ∧
          Q 6=a6::m6::n6::K ∧ (a6=7 ∨ a6=16) ∧
          (m6=4 ∨ m6=13) ∧ (n6=6 ∨ n6=15) ∧
          bounded K ∧ PhaseSixSevenComplete.phase6Residual K n6=F++[4] ∧
          6≤F.headD 0+1 ∧ (n6=6 → 6≤F.headD 0)) := by
  let V := PhaseTwelvePrefix.phase12Prefix
    (N152CarrySeparation.NeutralRunInverse.aligned
      (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
  obtain ⟨B,hbase,hsource,h9bounds,hfourth⟩ :=
    returning_phase10_two_early_branch_phase7_fourth_bounds Q h R z hz hrow10
  refine ⟨B,hbase,hsource,h9bounds,hfourth,?_⟩
  intro hB10 hs
  obtain ⟨A,T,htrace⟩ := hsource hB10
  obtain ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
      hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
      h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint,
      hs14,hthree,hD4,hD9,hDlen,hFlen,hFtwo⟩ :=
    returning_phase10_two_seven_phase9_head_bounds Q h R A T z hz hrow10 htrace
  have hs10 : s=10 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hxport : x=1 ∧ exitCarry F.reverse 0=0 := by
    rcases hthree with h10|h14|h12
    · exact ⟨h10.2.1,h10.2.2.2.2⟩
    · have he := h14.2.2.2.1
      omega
    · have he := h12.2.2.2.1
      omega
  have hQ7 : Q 7=8::11::10::F := by
    simpa only [hUword,hr11,hs10] using h7word
  have hQ8 : Q 8=3::1::E := by
    simpa only [ha3,hxport.1] using h8word
  have hEF : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hc1] using hEimage
  have hres : PhaseTenTwoSevenSource.phase8Residual E 1=D++[16] := by
    simpa only [hxport.1] using hresidual
  have hFforward : exitCarry F 1=0 := by
    simpa only [hc1] using hFf
  obtain ⟨a6,m6,n6,K,hQ6,ha6,hm6,hn6,hK,hfull6,hlower,hsmall⟩ :=
    returning_phase7_eleven_complete_fourth_lower Q h 6 (by decide) (by decide)
      F hFne (by simpa only [Nat.reduceAdd] using hQ7)
  have hFfive : 5≤F.headD 0 := by omega
  have hFeight : F.headD 0≤8 := by
    have hh := ((hfourth hB10).1 hs).2
    simpa only [hQ7,List.tail_cons] using hh
  obtain ⟨hrows,hEr⟩ := PhaseSevenTenSixHeads.phase8_one_aligned_source_six_heads
    F E D hF hE hFne hDne hxport.2 hEF hres hD4 hD9 hFfive
  exact ⟨A,T,b,D,E,F,a6,m6,n6,K,hold,hD,hDne,h9word,hb,hDr,hDf,hAimage,
    hE,hEne,hQ8,h8f,hF,hFne,hQ7,hxport.2,hFforward,hEF,hres,
    hFfive,hFeight,hrows,hEr,hQ6,ha6,hm6,hn6,hK,hfull6,hlower,hsmall⟩

#print axioms PhaseSevenTenSixHeads.phase8_one_aligned_source_six_heads
#print axioms returning_phase10_two_seven_third10_six_heads
end UniformCapLeftTailDynamics
