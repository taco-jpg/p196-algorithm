import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block3_0 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 0 w.val R.val T.val = true := by decide
private theorem block3_1 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 1 w.val R.val T.val = true := by decide
private theorem block3_2 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 2 w.val R.val T.val = true := by decide
private theorem block3_3 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 3 w.val R.val T.val = true := by decide
private theorem block3_4 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 4 w.val R.val T.val = true := by decide
private theorem block3_5 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 5 w.val R.val T.val = true := by decide
private theorem block3_6 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 6 w.val R.val T.val = true := by decide
private theorem block3_10 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 10 w.val R.val T.val = true := by decide
private theorem block3_11 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 11 w.val R.val T.val = true := by decide
private theorem block3_12 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 12 w.val R.val T.val = true := by decide
private theorem block3_13 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 13 w.val R.val T.val = true := by decide
private theorem block3_14 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 14 w.val R.val T.val = true := by decide
private theorem block3_15 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 3 15 w.val R.val T.val = true := by decide
theorem check3 (x w R T : Nat) (hx : keep1 3 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 3 x w R T=true := by
  have hx' : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  rcases hx' with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x
  · exact block3_0 W RR TT
  · exact block3_1 W RR TT
  · exact block3_2 W RR TT
  · exact block3_3 W RR TT
  · exact block3_4 W RR TT
  · exact block3_5 W RR TT
  · exact block3_6 W RR TT
  · exact block3_10 W RR TT
  · exact block3_11 W RR TT
  · exact block3_12 W RR TT
  · exact block3_13 W RR TT
  · exact block3_14 W RR TT
  · exact block3_15 W RR TT
#print axioms check3
end NeutralNineCap.TransparentFourthRanks
