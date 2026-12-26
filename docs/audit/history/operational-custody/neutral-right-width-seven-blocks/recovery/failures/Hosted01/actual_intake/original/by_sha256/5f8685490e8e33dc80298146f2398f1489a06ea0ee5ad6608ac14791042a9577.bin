import P196.NeutralNineCap.Dynamics

/-! Source-only scope clarification. These symbolic identities do not
assert a returning cap, a failed root, or persistence over 228 edges. -/
namespace NeutralNineRightPrefixScope
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing NeutralNineCap

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem extra_pair_exit (Q : List Nat) (hi : Nat)
    (hh : exitCarry Q.reverse hi≤1) :
    exitCarry (9::9::Q).reverse hi=exitCarry Q.reverse hi := by
  simp only [List.reverse_cons,exit_append,exitCarry,nine_carry _ hh]

theorem extra_pair_inlet (Q : List Nat) (hi : Nat)
    (hh : exitCarry Q.reverse hi≤1) :
    1-exitCarry (9::9::Q).reverse hi=1-exitCarry Q.reverse hi :=
  congrArg (fun k : Nat => 1-k) (extra_pair_exit Q hi hh)

theorem unshifted_neutral_prefix_window (f : CapFrame) (c : Nat)
    (Q : List Nat) (hc : c≤1) (hH : f.highLeft0.length=0)
    (hopp : c+exitCarry Q.reverse f.highIn=1) :
    frameWindow (rightFrame f c (9*c) 9) (9::Q) =
      9::frameWindow (rightFrame f c (9*c) 9) Q := by
  let h := exitCarry Q.reverse f.highIn
  have hh : h≤1 := by dsimp [h]; omega
  have hnc := nine_carry c hc
  have hpair : (9+c)%10+(9+h)%10=9 := by
    have hb : c=0 ∨ c=1 := by omega
    rcases hb with rfl|rfl
    · have he : h=1 := by dsimp [h]; omega
      rw [he]
      decide
    · have he : h=0 := by dsimp [h]; omega
      rw [he]
      decide
  have hhi : (digits (9::Q).reverse f.highIn).reverse =
      (9+h)%10 :: (digits Q.reverse f.highIn).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,h]
  have hlo : exitCarry (9::Q) c=exitCarry Q c := by
    simp only [exitCarry,hnc]
  simp only [frameWindow,rightFrame,window,ite_self,hH,
    List.replicate_zero,List.nil_append,hhi,hlo,digits,hnc,
    List.cons_append,List.zipWith_cons_cons,hpair]

theorem unshifted_two_neutral_prefix_window (f : CapFrame) (c : Nat)
    (Q : List Nat) (hc : c≤1) (hH : f.highLeft0.length=0)
    (hopp : c+exitCarry Q.reverse f.highIn=1) :
    frameWindow (rightFrame f c (9*c) 9) (9::9::Q) =
      9::9::frameWindow (rightFrame f c (9*c) 9) Q := by
  have hh : exitCarry Q.reverse f.highIn≤1 := by omega
  have he : exitCarry (9::Q).reverse f.highIn=
      exitCarry Q.reverse f.highIn := by
    simp only [List.reverse_cons,exit_append,exitCarry,
      nine_carry _ hh]
  have hp : c+exitCarry (9::Q).reverse f.highIn=1 := by
    rw [he]
    exact hopp
  rw [unshifted_neutral_prefix_window f c (9::Q) hc hH hp,
      unshifted_neutral_prefix_window f c Q hc hH hopp]

/-- The larger moving crop sees W.drop 1; the smaller free crop would
see W.drop 3. The two extra source nines alone do not supply the two
extra target nines needed to strip a complete cap trace. -/
theorem moving_extra_pair_crop (f : CapFrame) (c width : Nat)
    (Q : List Nat) (hc : c≤1) (hH : f.highLeft0.length=0)
    (hm : f.targetLeft.length=1)
    (hopp : c+exitCarry Q.reverse f.highIn=1) :
    (((frameWindow (rightFrame f c (9*c) 9) (9::9::Q)).drop
       f.targetLeft.length).drop 2).take (width+2) =
      ((frameWindow (rightFrame f c (9*c) 9) Q).drop 1).take (width+2) := by
  rw [unshifted_two_neutral_prefix_window f c Q hc hH hopp,hm]
  cases frameWindow (rightFrame f c (9*c) 9) Q <;> rfl

theorem moving_crop_prefix (x : Nat) (T : List Nat) :
    (((9::9::9::9::x::T).drop 1).drop 2).take 7 =
      9::x::T.take 5 := rfl

theorem moving_crop_preserves_pair_iff (x : Nat) (T : List Nat) :
    ((((9::9::9::9::x::T).drop 1).drop 2).take 7).take 2=[9,9] ↔ x=9 := by
  change [9,x]=[9,9] ↔ x=9
  constructor
  · intro h
    exact (List.cons.inj (List.cons.inj h).2).1
  · intro h
    rw [h]

/-- Reuse the existing scalar classification, retaining its real suffix
carry. This does not assert that any of the cases occurs in a return. -/
theorem unshifted_cell_is_nine_iff (x c b : Nat)
    (hx : x≤18) (hc : c≤1) (hb : b≤1) (hopp : c+(x+b)/10=1) :
    (x+c)%10+(x+b)%10=9 ↔
      x=9 ∨ (x=4 ∧ b=0) ∨ (x=14 ∧ b=1) :=
  (shifted_head_iff x c b hx hc hb hopp).2

#print axioms extra_pair_exit
#print axioms extra_pair_inlet
#print axioms unshifted_neutral_prefix_window
#print axioms unshifted_two_neutral_prefix_window
#print axioms moving_extra_pair_crop
#print axioms moving_crop_prefix
#print axioms moving_crop_preserves_pair_iff
#print axioms unshifted_cell_is_nine_iff
end NeutralNineRightPrefixScope
