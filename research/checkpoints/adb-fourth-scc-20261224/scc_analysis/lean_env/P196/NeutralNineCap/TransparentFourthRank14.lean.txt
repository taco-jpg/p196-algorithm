import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block14_0 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 0 w.val R.val T.val = true := by decide
private theorem block14_1 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 1 w.val R.val T.val = true := by decide
private theorem block14_2 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 2 w.val R.val T.val = true := by decide
private theorem block14_3 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 3 w.val R.val T.val = true := by decide
private theorem block14_4 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 4 w.val R.val T.val = true := by decide
private theorem block14_5 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 5 w.val R.val T.val = true := by decide
private theorem block14_6 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 6 w.val R.val T.val = true := by decide
private theorem block14_7 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 7 w.val R.val T.val = true := by decide
private theorem block14_8 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 8 w.val R.val T.val = true := by decide
private theorem block14_9 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 9 w.val R.val T.val = true := by decide
private theorem block14_10 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 10 w.val R.val T.val = true := by decide
private theorem block14_11 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 11 w.val R.val T.val = true := by decide
private theorem block14_12 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 12 w.val R.val T.val = true := by decide
private theorem block14_13 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 14 13 w.val R.val T.val = true := by decide
theorem check14 (x w R T : Nat) (hx : keep1 14 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 14 x w R T=true := by
  have hx' : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  rcases hx' with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x
  · exact block14_0 W RR TT
  · exact block14_1 W RR TT
  · exact block14_2 W RR TT
  · exact block14_3 W RR TT
  · exact block14_4 W RR TT
  · exact block14_5 W RR TT
  · exact block14_6 W RR TT
  · exact block14_7 W RR TT
  · exact block14_8 W RR TT
  · exact block14_9 W RR TT
  · exact block14_10 W RR TT
  · exact block14_11 W RR TT
  · exact block14_12 W RR TT
  · exact block14_13 W RR TT
#print axioms check14
end NeutralNineCap.TransparentFourthRanks
