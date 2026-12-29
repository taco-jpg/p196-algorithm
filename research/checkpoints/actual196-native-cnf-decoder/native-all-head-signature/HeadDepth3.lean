import HeadAlias
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def obs3 := preObs obs2

theorem third_head_exact (w : Word) (h : Option Nat) :
    h ∈ Heads obs3 w ↔ ∃ v z t, Link w v ∧ Link v z ∧ Link z t ∧ t.pairs.head? = h := by
  unfold Heads obs3
  rw [pre_exact]
  simp only [second_head_exact]
  constructor
  · rintro ⟨v,hv,z,t,hz,ht,he⟩
    exact ⟨v,z,t,hv,hz,ht,he⟩
  · rintro ⟨v,z,t,hv,hz,ht,he⟩
    exact ⟨v,hv,z,t,hz,ht,he⟩

theorem mask5_separates75 :
    allMask (Heads obs2 ⟨[7],some 18⟩) (· ≠ some 5) ∧
    ¬ allMask (Heads obs2 ⟨[7,5],some 18⟩) (· ≠ some 5) := by
  have ha : some 5 ∈ Heads obs2 ⟨[7,5],some 18⟩ := by decide +kernel
  have hb : some 5 ∉ Heads obs2 ⟨[7],some 18⟩ := by decide +kernel
  refine ⟨?_,fun H => H _ ha rfl⟩
  intro h hh he
  exact hb (he ▸ hh)

theorem mask2_separates_actual :
    allMask (Heads obs2 ⟨[15],some 16⟩) (· ≠ some 2) ∧
    ¬ allMask (Heads obs2 ⟨[10,3,15],some 16⟩) (· ≠ some 2) := by
  have ha : some 2 ∈ Heads obs2 ⟨[10,3,15],some 16⟩ := by decide +kernel
  have hb : some 2 ∉ Heads obs2 ⟨[15],some 16⟩ := by decide +kernel
  refine ⟨?_,fun H => H _ ha rfl⟩
  intro h hh he
  exact hb (he ▸ hh)

/-- The exact obstruction of depth two disappears at the next depth:
    actual three-step output heads are 13 and 12 respectively. -/
theorem depth3_seed_head : Heads obs3 ⟨[7],some 18⟩ = [some 13] := by decide +kernel

theorem depth3_other_head : Heads obs3 ⟨[7,9],some 18⟩ = [some 12] := by decide +kernel

theorem third_mask_split :
    allMask (Heads obs3 ⟨[7],some 18⟩) (· ≠ some 12) ∧
    ¬ allMask (Heads obs3 ⟨[7,9],some 18⟩) (· ≠ some 12) := by
  rw [depth3_seed_head,depth3_other_head]
  simp [allMask]

theorem third_residual_split : ¬ HeadResidual obs3 [7,9] [7] := by
  intro H
  have h := H [] (some 18) (some 12)
  have ha : some 12 ∈ Heads obs3 ⟨[7,9],some 18⟩ := by rw [depth3_other_head]; simp
  have hb : some 12 ∉ Heads obs3 ⟨[7],some 18⟩ := by rw [depth3_seed_head]; decide
  exact hb (h.mp ha)

#print axioms third_head_exact
#print axioms mask5_separates75
#print axioms mask2_separates_actual
#print axioms depth3_seed_head
#print axioms depth3_other_head
#print axioms third_mask_split
#print axioms third_residual_split
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
