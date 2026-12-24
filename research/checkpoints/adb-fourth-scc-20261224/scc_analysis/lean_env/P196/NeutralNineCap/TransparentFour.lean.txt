import P196.MovingWall.NineWireCore
import P196.Agent2SaturatedProfile.ExteriorCharge

/-! A fixed-cut converter with left clock10 and right clock1001 cannot
close after four rows. Words and widths remain arbitrary. The interface
includes the first neutral9 beyond the right cut, actual exit carries,
and the complete shifted output. Moving cuts, longer returns, original76
frame acceptance, and compatible physical caps are outside this scope. -/
namespace NeutralNineCap.TransparentFour
open Agent120.Neutral Agent2Exterior MovingWall.NineWire
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem exterior_norm (W : List Nat) (e : Nat) :
    Agent2Exterior.normalize W e = norm 10 W e := by
  induction W generalizing e with
  | nil => rfl
  | cons a W ih => simp only [Agent2Exterior.normalize,norm,ih]

private theorem low_norm (W : List Nat) (e : Nat) :
    loDigits W e = (norm 10 W e).1 := by
  induction W generalizing e with
  | nil => rfl
  | cons a W ih => simp only [loDigits,norm,ih]

private theorem high_norm (W : List Nat) (e : Nat) :
    hiDigits W e = ((norm 10 W.reverse e).1.reverse,
      (norm 10 W.reverse e).2) := by
  induction W generalizing e with
  | nil => rfl
  | cons a W ih =>
    simp only [hiDigits,ih,List.reverse_cons,norm_append,norm,
      List.append_nil,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append]

private theorem high_append_nine (W : List Nat) (c : Nat) (hc : c≤1) :
    hiDigits (W++[9]) (1-c) =
      ((hiDigits W (1-c)).1++[9*c],(hiDigits W (1-c)).2) := by
  have hcases : c=0 ∨ c=1 := by omega
  rcases hcases with rfl | rfl <;>
    simp only [high_norm,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,norm,List.reverse_cons] <;> rfl

/-- One source and target neutral9 enforce the complete right border,
including the shifted high digit when g is nonzero. -/
def TransparentStep (g e c : Nat) (W Z : List Nat) : Prop :=
  e≤1 ∧ c≤1 ∧
  (norm 10 W e).2=c ∧
  (hiDigits W (1-c)).2=1-e ∧
  wireNextRow g e (loDigits (W++[9]) e)
    (hiDigits (W++[9]) (1-c)).1=Z++[9]

/-- Reuse the established normalization mass congruence for the complete
interface, with both carries supplied by the actual normalizations. -/
theorem transparent_step_mass (g e c : Nat) (W Z : List Nat)
    (h : TransparentStep g e c W Z) :
    (Z.sum+2*c)%9=(2*W.sum+2*e)%9 := by
  rcases h with ⟨he,hc,hl,hh,hs⟩
  have hlexit : (norm 10 (W++[9]) e).2=c := by
    rw [norm_append,hl]
    have hcases : c=0 ∨ c=1 := by omega
    rcases hcases with rfl | rfl <;> rfl
  have hha := high_append_nine W c hc
  have hlow := Agent2Exterior.normalize_sum_mod9 (W++[9]) e
  simp only [exterior_norm,←low_norm,hlexit] at hlow
  have hhigh :
      ((hiDigits (W++[9]) (1-c)).1.sum+
        (hiDigits (W++[9]) (1-c)).2)%9=
      ((W++[9]).sum+(1-c))%9 := by
    rw [high_norm]
    simp only [Agent2Exterior.sum_reverse]
    have hn := Agent2Exterior.normalize_sum_mod9 (W++[9]).reverse (1-c)
    rw [exterior_norm,Agent2Exterior.sum_reverse] at hn
    exact hn
  rw [hha,hh] at hhigh
  rw [hha] at hs
  have hsum := congrArg List.sum hs
  by_cases hg : g=0
  · simp [wireNextRow,hg] at hsum
    rw [Agent2Exterior.sum_zipWith_add] at hsum
    · simp only [Agent2Exterior.sum_append,List.sum_cons,List.sum_nil,
        Nat.add_zero] at hsum hlow hhigh
      omega
    · simp only [length_loDigits,length_hiDigits,List.length_append,
        List.length_cons,List.length_nil]
  · simp [wireNextRow,hg] at hsum
    rw [Agent2Exterior.sum_zipWith_add] at hsum
    · simp only [Agent2Exterior.sum_append,List.sum_cons,List.sum_nil,
        Nat.add_zero] at hsum hlow hhigh
      omega
    · simp only [length_loDigits,length_hiDigits,List.length_append,
        List.length_cons,List.length_nil]

/-- No finite boundary correction can retain the complete fixed-cut
ports and four-row closure. No width or prescribed-prefix premise occurs. -/
theorem no_four_row_converter (W0 W1 W2 W3 : List Nat)
    (h0 : TransparentStep 1 1 1 W0 W1)
    (h1 : TransparentStep 0 0 0 W1 W2)
    (h2 : TransparentStep 1 1 0 W2 W3)
    (h3 : TransparentStep 0 0 1 W3 W0) : False := by
  have hm0 := transparent_step_mass 1 1 1 W0 W1 h0
  have hm1 := transparent_step_mass 0 0 0 W1 W2 h1
  have hm2 := transparent_step_mass 1 1 0 W2 W3 h2
  have hm3 := transparent_step_mass 0 0 1 W3 W0 h3
  omega

#print axioms transparent_step_mass
#print axioms no_four_row_converter
end NeutralNineCap.TransparentFour
