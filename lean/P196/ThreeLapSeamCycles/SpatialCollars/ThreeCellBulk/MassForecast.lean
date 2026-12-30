import P196.ThreeLapSeamCycles.SpatialCollars.ThreeCellBulk.MassArithmetic

/-! The exact original-clock mass recurrence has no 228-step return.

The finite kernel calculation is split into eighteen zero-input blocks of
38 steps. The established affine recurrence theorem supplies arbitrary
inputs, and a six-step model composes the blocks. No cap rows separated
by 38 or 114 steps are identified. Physical soundness is supplied by
Mass.lean, independently of this arithmetic calculation.
-/
namespace N228SpatialThreeBulk
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def massBlockBias (j s : Nat) : Int :=
  (([[8,8,2],[2,2,5],[5,5,8]] : List (List Int)).getD (j%3) []).getD (s%3) 0

/-- All six original-clock blocks are checked separately at all three cuts. -/
theorem mass_block_zero : ∀ j : Fin 6, ∀ s : Fin 3,
    massAdvance 0 s.val (38*j.val) 38=massBlockBias j.val s.val := by
  decide +kernel

theorem mass_block_advance (x : Int) (j : Fin 6) (s : Fin 3) :
    massAdvance x s.val (38*j.val) 38=
      (4*x+massBlockBias j.val s.val)%9 := by
  rw [massAdvance_affine,mass_block_zero j s]
  have hp : (2:Int)^38=274877906944 := by decide
  rw [hp]
  omega

def massBlockModel (x : Int) (s : Nat) : Nat → Int
  | 0 => x
  | j+1 => (4*massBlockModel x s j+massBlockBias j s)%9

theorem mass_block_return6 : ∀ s : Fin 3, ∀ x : Fin 9,
    massBlockModel (x.val:Int) s.val 6=((x.val:Int)+3)%9 := by
  decide +kernel

theorem mass_block_no_fixed_point (s : Fin 3) (x : Int)
    (hx0 : 0≤x) (hx9 : x<9) : massBlockModel x s.val 6≠x := by
  have hn : x.toNat<9 := by omega
  have he := mass_block_return6 s ⟨x.toNat,hn⟩
  have hc : (x.toNat:Int)=x := by omega
  rw [hc] at he
  omega

/-- Each of the 228 physical recurrence edges occurs in exactly one block.
This theorem assumes only the arithmetic recurrence and an exact return. -/
theorem mass_recurrence_no_return (s : Fin 3) (M : Nat → Int)
    (hstep : ∀ t, t<228 →
      M (t+1)%9=(2*M t+rightMassOffset t s.val)%9)
    (hreturn : M 228=M 0) : False := by
  have hforecast : ∀ j, j≤6 →
      M (38*j)%9=massBlockModel (M 0%9) s.val j := by
    intro j
    induction j with
    | zero => intro hj; rfl
    | succ j ih =>
      intro hj
      have hjlt : j<6 := by omega
      have hm := ih (by omega)
      have ha := massAdvance_actual M s.val (38*j) 38 (by
        intro k hk
        exact hstep (38*j+k) (by omega))
      have hb := mass_block_advance (M (38*j)%9) ⟨j,hjlt⟩ s
      have hend : 38*j+38=38*(j+1) := by omega
      rw [hend,hb,hm] at ha
      simpa only [massBlockModel] using ha
  have he := hforecast 6 (by decide)
  change M 228%9=massBlockModel (M 0%9) s.val 6 at he
  rw [hreturn] at he
  exact mass_block_no_fixed_point s (M 0%9)
    (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) he.symm

#print axioms mass_block_zero
#print axioms mass_block_advance
#print axioms mass_block_return6
#print axioms mass_recurrence_no_return
end N228SpatialThreeBulk
