import P196.Boundaries.V3Junctions.RefillSupply.LateFrames

/-! Source-derived fixed core facts used to align arbitrary late cuts.
The quotient conditions are actual cap carries, not selected controls. -/
namespace V3RefillSupply.LateCore
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources
open V3RefillCompatibility.PostRefill
open V3RefillSupply.LateFrames
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def third (t a : Nat) : List Nat := capNext t (second a)
def fourth (t a : Nat) : List Nat := capNext (t+1) (third t a)

private theorem second_bounded (a : Nat) (ha : a≤7) :
    ∀ w ∈ second a, w≤18 := by
  have hu : u a≤1 := by dsimp [u]; omega
  intro w hw
  simp only [second,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals omega

private theorem cap_bounded (t : Nat) (R : List Nat) : ∀ w ∈ capNext t R, w≤18 := by
  by_cases ho : t%2=1
  · simp only [capNext,if_pos ho,capOdd]
    apply Agent2Exterior.zip_digit_bound
    · intro w hw; have h := norm_digit_lt 10 (by decide) R (capIn t R) w hw; omega
    · intro w hw; have h := norm_digit_lt 10 (by decide) R.reverse (rightCarry t) w (List.mem_reverse.mp hw); omega
  · rw [even_cap_whole t R (by omega)]
    apply Agent2Exterior.zip_digit_bound
    · intro w hw; have h := norm_digit_lt 10 (by decide) R (capIn t R) w hw; omega
    · intro w hw
      simp only [List.mem_cons,List.mem_reverse] at hw
      rcases hw with rfl | hw
      · omega
      · have h := norm_digit_lt 10 (by decide) R.reverse (rightCarry t) w hw; omega

/-- The six-coefficient core remains complete under the even update.
Its terminal6 is outside the phase-five tile alphabet. -/
theorem core_data (t a : Nat) (ht : t%6=4) (ha : a≤7) :
    (∀ w ∈ second a, w≤18) ∧ (∀ w ∈ third t a, w≤18) ∧
    (third t a).length=6 ∧ (third t a).getLast?=some 6 ∧ (fourth t a).length=6 := by
  have hb := second_bounded a ha
  have heven : t%2=0 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  refine ⟨hb,cap_bounded t _,?_,?_,?_⟩
  · simp [third,cap_length,second]
  · let e := capIn t (second a)
    have he : e≤1 := by dsimp [e,capIn]; omega
    let P := (second a).take 4
    have hP : ∀ w ∈ P, w≤18 := by
      intro w hw
      exact hb w (List.mem_of_mem_take hw)
    have hc : (norm 10 P e).2≤1 := norm_carry_le_one 10 (by decide) P e hP he
    have q : (5+(norm 10 P e).2)/10=0 := by omega
    simp only [P,second,List.take_succ_cons,List.take_zero,norm_cons,norm_nil] at q
    unfold third
    rw [even_cap_whole t _ heven]
    change (List.zipWith (·+·) (norm 10 (second a) e).1
      (9*(1-highCarry t (second a))::(norm 10 (second a).reverse (rightCarry t)).1.reverse)).getLast?=some 6
    simp [second,norm_cons,hd,q]
  · simp [fourth,third,cap_length,second]

#print axioms core_data
end V3RefillSupply.LateCore
