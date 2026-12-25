import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNextHeadBounds

/-! The nonneutral phase7 heads11 and13 recover a complete earlier phase5
tail from the same phase6 residual. Accepted non-nine uniqueness is reused.
All original forward/reverse scans and the residual terminal4 remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiveSevenNonneutralFront

abbrev EightFronts (a b d m t c : Nat) : Prop :=
  (a=7 ∧ b=3 ∧ d=4 ∧ m=4 ∧ t=2 ∧ c=0) ∨
  (a=7 ∧ b=3 ∧ d=4 ∧ m=13 ∧ t=6 ∧ c=1) ∨
  (a=7 ∧ b=3 ∧ d=6 ∧ m=6 ∧ t=3 ∧ c=0) ∨
  (a=7 ∧ b=3 ∧ d=6 ∧ m=15 ∧ t=7 ∧ c=1) ∨
  (a=16 ∧ b=7 ∧ d=4 ∧ m=4 ∧ t=12 ∧ c=0) ∨
  (a=16 ∧ b=7 ∧ d=4 ∧ m=13 ∧ t=16 ∧ c=1) ∨
  (a=16 ∧ b=7 ∧ d=6 ∧ m=6 ∧ t=13 ∧ c=0) ∨
  (a=16 ∧ b=7 ∧ d=6 ∧ m=15 ∧ t=17 ∧ c=1)

private theorem aligned_zero_one_first_preimage
    (B G : List Nat) (m t c r : Nat) (hB : bounded B)
    (hf : exitCarry B 0=1) (hr : exitCarry B.reverse 1=r)
    (ht : t≤18) (hc : c≤1) (hout : (t+c)/10=r)
    (hcell : t%10+(t+c)%10=m) (hne : m≠9)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned B 0 1=m::G) :
    ∃ H, bounded H ∧ B=t::H ∧ exitCarry H.reverse 1=c ∧
      exitCarry H (t/10)=1 ∧
      G=N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1 := by
  cases B with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits] at hmap
  | cons x H =>
    have hx : x≤18 := hB x List.mem_cons_self
    have hH : bounded H := by
      intro y hy
      exact hB y (List.mem_cons_of_mem x hy)
    let q := exitCarry H.reverse 1
    have hq : q≤1 := exit_bound H.reverse 1 (by decide)
      (fun y hy => hH y (List.mem_reverse.mp hy))
    have hqr : (x+q)/10=r := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hr
    have hfirst : x%10+(x+q)%10=m := by
      have he := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [aligned_cons,List.headD_cons,Nat.add_zero,q] using he
    have heq : (x+0)%10+(x+q)%10=(t+0)%10+(t+c)%10 := by
      simpa only [Nat.add_zero] using hfirst.trans hcell.symm
    obtain ⟨hxt,hqc⟩ := nonnine_cell_unique x t 0 q c hx ht
      (by decide) hq hc (hqr.trans hout.symm) heq
      (by simpa only [Nat.add_zero,hfirst] using hne)
    subst x
    have hHr : exitCarry H.reverse 1=c := by simpa only [q] using hqc
    have hHf : exitCarry H (t/10)=1 := by
      simpa only [exitCarry,Nat.add_zero] using hf
    have hrest : G=N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1 := by
      have he := congrArg (fun W : List Nat => W.tail) hmap
      have he' : N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1=G := by
        simpa only [aligned_cons,List.tail_cons,Nat.add_zero] using he
      exact he'.symm
    exact ⟨H,hH,rfl,hHr,hHf,hrest⟩

/-- The accepted first-cell uniqueness theorem identifies the actual
phase5 tail head and its actual reverse carry in each retained branch. -/
theorem phase5_nonneutral_complete_preimage
    (B G : List Nat) (a b d m : Nat) (hB : bounded B)
    (hf : exitCarry B 0=1)
    (hfront : (a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
      (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1))
    (hd : d=4 ∨ d=6) (hm : m=d ∨ m=d+9)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned B 0 1=m::G) :
    ∃ t H, bounded H ∧ B=t::H ∧
      EightFronts a b d m t (exitCarry H.reverse 1) ∧
      exitCarry H (t/10)=1 ∧
      G=N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1 := by
  rcases hfront with ⟨rfl,rfl,hr⟩|⟨rfl,rfl,hr⟩ <;>
    rcases hd with rfl|rfl <;> rcases hm with rfl|rfl
  · obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
      aligned_zero_one_first_preimage B G 4 2 0 0 hB hf hr
        (by decide) (by decide) (by decide) (by decide) (by decide) hmap
    have hrow : EightFronts 7 3 4 4 2 (exitCarry H.reverse 1) := by
      rw [hHr]
      decide
    exact ⟨2,H,hH,hword,hrow,hHf,hrest⟩
  · obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
      aligned_zero_one_first_preimage B G 13 6 1 0 hB hf hr
        (by decide) (by decide) (by decide) (by decide) (by decide) hmap
    have hrow : EightFronts 7 3 4 13 6 (exitCarry H.reverse 1) := by
      rw [hHr]
      decide
    exact ⟨6,H,hH,hword,hrow,hHf,hrest⟩
  · obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
      aligned_zero_one_first_preimage B G 6 3 0 0 hB hf hr
        (by decide) (by decide) (by decide) (by decide) (by decide) hmap
    have hrow : EightFronts 7 3 6 6 3 (exitCarry H.reverse 1) := by
      rw [hHr]
      decide
    exact ⟨3,H,hH,hword,hrow,hHf,hrest⟩
  · obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
      aligned_zero_one_first_preimage B G 15 7 1 0 hB hf hr
        (by decide) (by decide) (by decide) (by decide) (by decide) hmap
    have hrow : EightFronts 7 3 6 15 7 (exitCarry H.reverse 1) := by
      rw [hHr]
      decide
    exact ⟨7,H,hH,hword,hrow,hHf,hrest⟩
  · obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
      aligned_zero_one_first_preimage B G 4 12 0 1 hB hf hr
        (by decide) (by decide) (by decide) (by decide) (by decide) hmap
    have hrow : EightFronts 16 7 4 4 12 (exitCarry H.reverse 1) := by
      rw [hHr]
      decide
    exact ⟨12,H,hH,hword,hrow,hHf,hrest⟩
  · obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
      aligned_zero_one_first_preimage B G 13 16 1 1 hB hf hr
        (by decide) (by decide) (by decide) (by decide) (by decide) hmap
    have hrow : EightFronts 16 7 4 13 16 (exitCarry H.reverse 1) := by
      rw [hHr]
      decide
    exact ⟨16,H,hH,hword,hrow,hHf,hrest⟩
  · obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
      aligned_zero_one_first_preimage B G 6 13 0 1 hB hf hr
        (by decide) (by decide) (by decide) (by decide) (by decide) hmap
    have hrow : EightFronts 16 7 6 6 13 (exitCarry H.reverse 1) := by
      rw [hHr]
      decide
    exact ⟨13,H,hH,hword,hrow,hHf,hrest⟩
  · obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
      aligned_zero_one_first_preimage B G 15 17 1 1 hB hf hr
        (by decide) (by decide) (by decide) (by decide) (by decide) hmap
    have hrow : EightFronts 16 7 6 15 17 (exitCarry H.reverse 1) := by
      rw [hHr]
      decide
    exact ⟨17,H,hH,hword,hrow,hHf,hrest⟩

end PhaseFiveSevenNonneutralFront

/-- The full earlier producer remains an exact statement prefix.
The new B=t::H and A=m::G refer to its original existential witnesses. -/
theorem returning_phase5_seven_nonneutral_complete_front
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (d : Nat) (hd : d=4 ∨ d=6)
    (hs : (Q 7).tail.headD 0=d+7) :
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
      ∃ m G t H, bounded G ∧ bounded H ∧ A=m::G ∧ B=t::H ∧
        PhaseFiveSevenNonneutralFront.EightFronts a b d m t
          (exitCarry H.reverse 1) ∧
        exitCarry H (t/10)=1 ∧
        G=N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1 ∧
        PhaseSixSevenComplete.phase6Residual G m=U.tail++[4] ∧
        U.tail.headD 0≤d+10 := by
  obtain ⟨U,a,A,b,B,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6,hfront,hmap6,hfull6,h6f,h6r,
      hmap5,h5f,h5r,hB,hBne,h5,hfront5,hBf,hrest5⟩ :=
    returning_phase5_six_seven_complete_cut Q h
  have hd1 : 1≤d := by rcases hd with rfl|rfl <;> decide
  have hd8 : d≤8 := by rcases hd with rfl|rfl <;> decide
  have hUhead : U.headD 0=d+7 := by
    simpa only [h7,List.tail_cons] using hs
  obtain ⟨m,G,hG,hAword,hm,hres,hnext⟩ :=
    PhaseSevenNextHeadBounds.phase6_head_pair_complete_next_bound
      A U a d hA hAne hfront hd1 hd8 hfull6 hUhead
  have himage : N152CarrySeparation.NeutralRunInverse.aligned B 0 1=m::G :=
    hrest5.symm.trans hAword
  obtain ⟨t,H,hH,hBword,hrow,hHf,hGword⟩ :=
    PhaseFiveSevenNonneutralFront.phase5_nonneutral_complete_preimage
      B G a b d m hB hBf hfront5 hd hm himage
  exact ⟨U,a,A,b,B,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5,hfront5,hBf,hrest5,
    m,G,t,H,hG,hH,hAword,hBword,hrow,hHf,hGword,hres,hnext⟩

#print axioms PhaseFiveSevenNonneutralFront.phase5_nonneutral_complete_preimage
#print axioms returning_phase5_seven_nonneutral_complete_front
end UniformCapLeftTailDynamics
