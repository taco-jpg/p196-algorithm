import P196.Direct196Overflow.AZeroForkPB4Four
import P196.Direct196Overflow.AZeroForkPB4Nine
import P196.Direct196Overflow.AZeroForkBareHighCover

/-! Complete G4/G6/G9 cover at the PB4 follower. The existing G6 trap
argument is reused through its shared tail interface. Physical full-row
maps remove that trap and leave exactly the two PB3 continuations. -/
namespace Direct196Overflow.AZeroForkPB4Cover
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroForkBareHighNineNext
open Direct196Overflow.AZeroForkBareHighCover
open Direct196Overflow.AZeroForkPB4Four
open Direct196Overflow.AZeroForkPB4Nine
set_option autoImplicit false
set_option Elab.async false

def ForkPB4Continuation (s t : Nat → State) (a : Nat → Nat) : Prop :=
  (s 6).high = 0 ∧ (t 1).low = (s 1).high ∧
  ((ForkPB4FourColumn s a ∧ ForkPB4FourFollower t) ∨
    (ForkPB4NineColumn s a ∧ ForkPB4NineFollower t))

theorem fork_pb4_three_columns_cover :
    ∀ (s t u v : Nat → State) (a b c : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_ht2 : ∀ r, 1 ≤ r → r < 10 → Transition (u r) (c r) (v r))
    (_he2 : ∀ r, 1 ≤ r → r < 10 → emit (u r) (c r) (v r).high = c (r+1))
    (_hs : ForkBareHighNineNextFollower s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11)
    (_hb1 : b 10 = 0 ∨ b 10 = 11) (_hb2 : c 10 = 0 ∨ c 10 = 11),
    HighTrapped (u 6) (u 7) ∨ ForkPB4Continuation s t a := by
  intro s t u v a b c ht0 he0 ht1 he1 ht2 he2 hs hb0 hb1 hb2
  have original := hs
  rcases hs with ⟨_p,_l,_k,_j,_i,h,g,f,e⟩
  have tails := tail_cases
    (fun r => s (r+7)) (fun r => t (r+7)) (fun r => a (r+7))
    (by intro r hr; exact ht0 (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he0 (r+7) (by omega) (by omega))
    g f e hb0
  rcases tails with four | six | nine
  · obtain ⟨eta,column,next,plow⟩ :=
      fork_pb4_first_four_two_columns s t u a b
        ht0 he0 ht1 he1 original hb0 four.1
    exact Or.inr ⟨eta,plow,Or.inl ⟨column,next⟩⟩
  · exact Or.inl (balance_four_six_two_columns_high_trap s t u a b
      ht0 he0 ht1 he1 h.1 (by have hl := h.2.1; omega) h.2.2.2
      g f e hb0 hb1 six.1)
  · obtain ⟨eta,column,next,plow⟩ :=
      fork_pb4_first_nine_three_columns s t u v a b c
        ht0 he0 ht1 he1 ht2 he2 original hb0 hb1 hb2 nine.1
    exact Or.inr ⟨eta,plow,Or.inr ⟨column,next⟩⟩

theorem physical_fork_pb4_three_columns_cover :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hwidthHG : W 6 ≤ W 7)
    (_hs : ForkBareHighNineNextFollower (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11)
    (_hb2 : q 10 (j+2) = 0 ∨ q 10 (j+2) = 11),
    ForkPB4Continuation
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1)) (fun r => q r j) := by
  intro W q j ha hcols hfit hwidthHG hs hb0 hb1 hb2
  have z := fork_pb4_three_columns_cover
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => actualState (W r) (q r) (j+2))
    (fun r => actualState (W r) (q r) (j+3))
    (fun r => q r j) (fun r => q r (j+1)) (fun r => q r (j+2))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) j
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) j
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl j
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) (j+1)
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) (j+1)
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl (j+1)
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) (j+2)
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) (j+2)
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl (j+2)
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    hs hb0 hb1 hb2
  have mapHG : ∀ i, i < W 6 → nextColumns (q 6) (W 6) i = q 7 i := by
    intro i hi
    exact (hcols 6 (by decide) i
      (by change i < W 7; exact Nat.lt_of_lt_of_le hi hwidthHG)).symm
  rcases z with trapped | kept
  · exact ((Direct196Overflow.AZeroFullHighTrap.physical_successor_avoids_high_trap_full
      (q 6) (q 7) (W 6) (W 7) (j+2)
      (ha 6 (by decide)) (ha 7 (by decide)) hwidthHG mapHG) trapped).elim
  · exact kept

#print axioms Direct196Overflow.AZeroForkPB4Cover.fork_pb4_three_columns_cover
#print axioms Direct196Overflow.AZeroForkPB4Cover.physical_fork_pb4_three_columns_cover

end Direct196Overflow.AZeroForkPB4Cover
