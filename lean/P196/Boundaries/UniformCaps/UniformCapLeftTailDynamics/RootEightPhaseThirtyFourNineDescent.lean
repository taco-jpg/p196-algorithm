import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTenFollowing
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.ShiftedZeroPrefix
import Init.Data.List.Nat.TakeDrop

/-! The complete phase34 pad4 residual is an accepted shifted-zero word
after reversal and an actual leading14 attachment. Both terminal10 cells
are retained, so the accepted carry obstruction applies at every width. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyThreeTenSources PhaseThirtyThreeTenFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourNineDescent

/-- The true inlet-zero residual, including its complete terminal10,
is retained in the full shifted-prefix attachment. No nonempty premise
is needed for either source or target word. -/
theorem phase34_nine_shifted_zero_word
    (L W : List Nat) (hL : bounded L)
    (hLr : exitCarry L.reverse 1=1)
    (hcut : phase34AfterSecond L 9=W++[10]) :
    ShiftedZeroPrefix.word (14::L.reverse) 6=10::10::W.reverse := by
  have hc : exitCarry L 0≤1 := exit_bound L 0 (by decide) hL
  have hm : (14+exitCarry L 0)%10=4+exitCarry L 0 := by omega
  have hhi : (digits (14::L.reverse).reverse 0).reverse=
      (4+exitCarry L 0)::(digits L 0).reverse := by
    have hh := ffba_twelve_nine_nine_reverse_digits_cons 14 L.reverse 0
    simp only [List.reverse_reverse] at hh
    rw [hm] at hh
    exact hh
  have hword : ShiftedZeroPrefix.word (14::L.reverse) 6=
      10::List.zipWith (fun a b : Nat => a+b)
        (digits L.reverse 1++[0])
        ((4+exitCarry L 0)::(digits L 0).reverse) := by
    unfold ShiftedZeroPrefix.word
    rw [hhi] <;> rfl
  have hbase : phase34AfterSecond L 9=
      List.zipWith (fun a b : Nat => a+b)
        (digits L 0++[4+exitCarry L 0])
        (0::(digits L.reverse 1).reverse) := by
    unfold phase34AfterSecond
    rw [hLr] <;> rfl
  have hlen : (digits L 0++[4+exitCarry L 0]).length=
      (0::(digits L.reverse 1).reverse).length := by
    simp [digits_length]
  have hreverse : (phase34AfterSecond L 9).reverse=
      List.zipWith (fun a b : Nat => a+b)
        (digits L.reverse 1++[0])
        ((4+exitCarry L 0)::(digits L 0).reverse) := by
    rw [hbase]
    rw [List.reverse_zipWith (f := fun a b : Nat => a+b) hlen]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.reverse_reverse,List.cons_append,List.nil_append]
    exact List.zipWith_comm_of_comm Nat.add_comm
  rw [hword,← hreverse,hcut]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.cons_append,List.nil_append]

/-- The double-high obstruction reuses the accepted shifted-zero theorem
on the bounded complete attached word, without a new carry induction. -/
theorem phase34_nine_no_double_high (L : List Nat) :
    ∀ (W : List Nat), bounded L → bounded W →
      exitCarry L.reverse 1=1 →
      phase34AfterSecond L 9=W++[10] →
      exitCarry W.reverse 1=1 → False := by
  intro W hL hW hLr hcut hWr
  have hsource : bounded (14::L.reverse) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · decide
    · exact hL x (List.mem_reverse.mp hx)
  have hsourceExit : exitCarry (14::L.reverse) 0=1 := by
    change exitCarry L.reverse 1=1
    exact hLr
  have hword := phase34_nine_shifted_zero_word L W hL hLr hcut
  have htarget : bounded (ShiftedZeroPrefix.word (14::L.reverse) 6) := by
    intro x hx
    rw [hword] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · decide
    · decide
    · exact hW x (List.mem_reverse.mp hx)
  have hz := ShiftedZeroPrefix.source_one_target_zero
    (14::L.reverse) 6 hsource hsourceExit htarget
  rw [hword] at hz
  change exitCarry W.reverse 1=0 at hz
  exact Nat.zero_ne_one (hz.symm.trans hWr)

theorem phase34_nine_target_reverse_zero
    (L W : List Nat) (hL : bounded L) (hW : bounded W)
    (hLr : exitCarry L.reverse 1=1)
    (hcut : phase34AfterSecond L 9=W++[10]) :
    exitCarry W.reverse 1=0 := by
  have hw : exitCarry W.reverse 1≤1 := exit_bound W.reverse 1 (by decide)
    (fun y hy => hW y (List.mem_reverse.mp hy))
  by_cases hz : exitCarry W.reverse 1=0
  · exact hz
  · have ho : exitCarry W.reverse 1=1 := by omega
    exact False.elim (phase34_nine_no_double_high L W hL hW hLr hcut ho)

/-- The producer's original words remain existentially available in the
retained TenFollowingTrace. The new outlet belongs to the literal Q35 tail. -/
theorem returning_phase33_ten_following_reverse_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h10 : (Q 33).headD 0=10) :
    PhaseThirtyOneThirtyEightTrace Q ∧ TenFollowingTrace Q ∧
      exitCarry (Q 35).tail.tail.reverse 1=0 := by
  obtain ⟨h31,hfollow⟩ := returning_phase33_ten_following Q h h10
  have hkeep := hfollow
  obtain ⟨b,S,L,W,h33,hS,hSne,hb,hSr,hLdef,hL,h34,hLr,h35,
      hW,hWne,hcut,hlen,h36,hg⟩ := hfollow
  have hz := phase34_nine_target_reverse_zero L W hL hW hLr hcut
  have hactual : exitCarry (Q 35).tail.tail.reverse 1=0 := by
    simpa only [h35,List.tail_cons] using hz
  exact ⟨h31,hkeep,hactual⟩

#print axioms phase34_nine_shifted_zero_word
#print axioms phase34_nine_no_double_high
#print axioms phase34_nine_target_reverse_zero
#print axioms returning_phase33_ten_following_reverse_zero
end PhaseThirtyFourNineDescent
end UniformCapLeftTailDynamics
