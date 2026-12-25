import P196.N152CarrySeparation.NeutralRunInverse

/-! A closing prefix with reverse inlet one and outlet zero has one of
three predecessor heads when its aligned image has an actual root head. -/
namespace UniformCapLeftTailDynamics.ClosingPrefixHead
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem aligned_zero_one_root_head
    (S P : List Nat) (hS : ∀ x∈S, x≤18)
    (hreverse : exitCarry S.reverse 1=0)
    (hform : P=N152CarrySeparation.NeutralRunInverse.aligned S 0 1)
    (hhead : P.headD 0=8 ∨ P.headD 0=17 ∨ P.headD 0=18) :
    ∃ T : List Nat, (∀ x∈T, x≤18) ∧
      ((P.headD 0=8 ∧ S=4::T ∧ exitCarry T.reverse 1=0) ∨
       (P.headD 0=17 ∧ S=8::T ∧ exitCarry T.reverse 1=1) ∨
       (P.headD 0=18 ∧ S=9::T ∧ exitCarry T.reverse 1=0)) := by
  cases S with
  | nil =>
      have hp : P=[] := by
        simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits] using hform
      rw [hp] at hhead
      change (0=8 ∨ 0=17 ∨ 0=18) at hhead
      omega
  | cons s T =>
      let j := exitCarry T.reverse 1
      have hs : s≤18 := hS s (by simp)
      have hT : ∀ x∈T, x≤18 := by
        intro x hx
        exact hS x (by simp [hx])
      have hj : j≤1 :=
        exit_bound T.reverse 1 (by decide) (by simpa using hT)
      have hout : (s+j)/10=0 := by
        simpa [List.reverse_cons,exit_append,exitCarry,j] using hreverse
      have hd : (s+0)%10+(s+j)%10=P.headD 0 := by
        have he := congrArg (fun L : List Nat => L.headD 0) hform
        simpa only [aligned_cons,List.headD_cons,j] using he.symm
      rcases hhead with hp8|hp17|hp18
      · have hcell : (s+0)%10+(s+j)%10=8 := hd.trans hp8
        obtain ⟨hs4,hj0⟩ := nonnine_cell_unique s 4 0 j 0
          hs (by decide) (by decide) hj (by decide)
          (by simpa using hout) (by simpa using hcell)
          (by rw [hcell]; decide)
        exact ⟨T,hT,Or.inl ⟨hp8,by simp only [hs4],hj0⟩⟩
      · have hcell : (s+0)%10+(s+j)%10=17 := hd.trans hp17
        obtain ⟨hs8,hj1⟩ := nonnine_cell_unique s 8 0 j 1
          hs (by decide) (by decide) hj (by decide)
          (by simpa using hout) (by simpa using hcell)
          (by rw [hcell]; decide)
        exact ⟨T,hT,Or.inr (Or.inl ⟨hp17,by simp only [hs8],hj1⟩)⟩
      · have hcell : (s+0)%10+(s+j)%10=18 := hd.trans hp18
        obtain ⟨hs9,hj0⟩ := nonnine_cell_unique s 9 0 j 0
          hs (by decide) (by decide) hj (by decide)
          (by simpa using hout) (by simpa using hcell)
          (by rw [hcell]; decide)
        exact ⟨T,hT,Or.inr (Or.inr ⟨hp18,by simp only [hs9],hj0⟩)⟩

#print axioms aligned_zero_one_root_head
end UniformCapLeftTailDynamics.ClosingPrefixHead
