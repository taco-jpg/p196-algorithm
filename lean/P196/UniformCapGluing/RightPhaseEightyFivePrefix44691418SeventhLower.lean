import P196.UniformCapGluing.RightPhaseEightySixPrefix881399Sixth121617Cut
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual85[4,4,6,9,14,18] has positive actual drop6 reverse carry.
The original frame9 inlet is0, so that suffix cannot be empty.
Its first coefficient is at least9 because the remaining carry is at most1.
Actual width conservation transports the resulting local width7 globally.
No width premise, fixed-six prefix API, or new finite graph is assumed.
-/
namespace N76RightPhaseEightyFivePrefix44691418SeventhLower
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem positive_reverse_exit_head
    (Q : List Nat) (hQ : bounded Q)
    (hone : exitCarry Q.reverse 0=1) :
    0<Q.length ∧ 9≤Q.headD 0 := by
  cases Q with
  | nil => simp [exitCarry] at hone
  | cons a T =>
      have hT : bounded T.reverse := by
        intro x hx
        exact hQ x (by simp [List.mem_reverse.mp hx])
      have tailBound : exitCarry T.reverse 0≤1 :=
        exit_bound T.reverse 0 (by decide) hT
      rw [reverse_exit] at hone
      constructor
      · simp
      · change 9≤a
        omega

theorem right228_phase85_prefix44691418_seventh_lower
    (R : Nat → List Nat) (h : Right228 R 0)
    (a85 : coeff (R 85) 0=4) (b85 : coeff (R 85) 1=4)
    (c85 : coeff (R 85) 2=6) (d85 : coeff (R 85) 3=9)
    (f85 : coeff (R 85) 4=14) (s85 : coeff (R 85) 5=18) :
    (∀ t : Fin 228,7≤(R t).length) ∧ 9≤coeff (R 85) 6 := by
  have carry85 :=
    (N76RightPhaseEightySixPrefix881399Sixth121617Cut.right228_phase85_prefix446914_sixth151718_carries
      R h a85 b85 c85 d85 f85).2.2 s85
  change exitCarry ((R 85).drop 6).reverse 0=1 at carry85
  have boundedTail : bounded ((R 85).drop 6) := by
    intro x hx
    have hm : x∈R 85 := List.mem_of_mem_drop hx
    exact (h 85 (by decide)).1 x (by simp [hm])
  obtain ⟨positive,seventh⟩ :=
    positive_reverse_exit_head ((R 85).drop 6) boundedTail carry85
  have local7 : 7≤(R 85).length := by
    simp only [List.length_drop] at positive
    omega
  refine ⟨N76RightWidthConservation.right228_width_lower_of_phase
    R 0 h (85 : Fin 228) 7 local7,?_⟩
  change 9≤((R 85).drop 6).headD 0
  exact seventh

#print axioms right228_phase85_prefix44691418_seventh_lower
end N76RightPhaseEightyFivePrefix44691418SeventhLower
