import P196.Actual196FiveFamilyFinalFZeroLastBlock

/-!
Full SAME-witness composition of the nine-step F-zero ancestry.
Every source map and original intermediate alternative remains in the three
retained block records. The final reflection excludes width6; this derives
the stronger time and width bounds without adding an entrance hypothesis.
-/
namespace Actual196FiveFamilyFinalFZeroHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FinalFZeroQAncestry
    (t L : Nat) (digits : Nat → Nat) : Prop :=
  ∃ e4 e6 e9 H J C D,
    FinalFZeroFirstBlock t L digits e4 ∧
    FinalFZeroMiddleBlock (t-4) L H e4 e6 ∧
    FinalFZeroLastBlock (t-6) H C D J e6 e9 ∧
    J+3 = L ∧ 7 ≤ J ∧ 13 ≤ t ∧
    Canonical (orbit 196 (t-9)) e9 J

theorem actual_final_f_zero_q_ancestry
    (t L : Nat) (digits : Nat → Nat) (hL : 9 ≤ L)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [16,10,14,4,0]) :
    FinalFZeroQAncestry t L digits := by
  obtain ⟨e4,hfirst⟩ := actual_final_f_zero_first_block t L digits hL hd hp
  have hfirstCopy := hfirst
  rcases hfirstCopy with ⟨_hd0,_hp0,e1,e2,e3,E3,E4,_hE3,hE4,
    _step1,_step2,_step3,_step4,he4,_hp1,_hp2,_hp3,hp4,_no1,_no2,_no3,_no4⟩
  obtain ⟨e6,H,hmiddle⟩ :=
    actual_final_f_zero_middle_block (t-4) L E4 e4 hL hE4 he4 hp4
  have hmiddleCopy := hmiddle
  rcases hmiddleCopy with ⟨_he4,_hp4,e5,K,p,q,C,D,hKL,hHK,hH,
    _hpbit,_hqbit,_hqp,hcases,_step5,_step6,he6,_hp5,hp6,_tail5,_tail6⟩
  have he6' : Canonical (orbit 196 (t-6)) e6 H := by
    simpa only [Nat.sub_sub] using he6
  have hcase6 : (C = 0 ∧ D = 0) ∨ (C = 9 ∧ D = 9) ∨
      (C = 18 ∧ D = 0) ∨ (C = 18 ∧ D = 9) := by
    rcases hcases with ⟨_hp,_hq,hC,hD⟩ | ⟨_hp,_hq,hC,hD⟩ |
      ⟨_hp,_hq,hC,hD⟩ | ⟨_hp,_hq,hC,hD⟩ <;> omega
  obtain ⟨e9,J,hlast⟩ := actual_final_f_zero_last_block
    (t-6) H C D e6 hH hcase6 he6' hp6
  have hlastCopy := hlast
  rcases hlastCopy with ⟨_he6,_hp6,e7,e8,B,F,E,a,b,c,d,hJH,hJ,
    _hcase7,hE,_ha,_hb,hc,hdbit,_ha0,_hb1,
    _step7,_step8,_step9,he9,_hp7,_hp8,_hp9,hp9fixed,_no7,_no8,_tail9⟩
  have he9' : Canonical (orbit 196 (t-9)) e9 J := by
    simpa only [Nat.sub_sub] using he9
  have hJL : J+3 = L := by omega
  have hJ7 : 7 ≤ J := by
    by_cases hJ6 : J = 6
    · let r := columnSum e9 J
      have hr : Admissible J r := canonical_admissible _ _ _ he9'
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp9fixed
      have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp9fixed
      change r 1 = 5 at h1
      change r 4 = E-1+9*d at h4
      have hsym := hr.2.2.2.1 1 (by omega)
      have hidx : J-1-1 = 4 := by omega
      rw [hidx] at hsym
      have hneq : E-1+9*d ≠ 5 := by
        rcases hE with rfl | rfl | rfl | rfl <;> omega
      omega
    · omega
  have ht9 := Actual196FiveFamilyFinalFReuse.actual_width_seven_time
    (t-9) J e9 hJ7 he9'
  have ht : 13 ≤ t := by omega
  exact ⟨e4,e6,e9,H,J,C,D,hfirst,hmiddle,hlast,hJL,hJ7,ht,he9'⟩

end Actual196FiveFamilyFinalFZeroHistory

#print axioms Actual196FiveFamilyFinalFZeroHistory.actual_final_f_zero_q_ancestry
