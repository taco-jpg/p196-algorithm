import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block5_2 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 2 w.val R.val T.val = true := by decide
private theorem block5_3 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 3 w.val R.val T.val = true := by decide
private theorem block5_4 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 4 w.val R.val T.val = true := by decide
private theorem block5_5 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 5 w.val R.val T.val = true := by decide
private theorem block5_6 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 6 w.val R.val T.val = true := by decide
private theorem block5_7 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 7 w.val R.val T.val = true := by decide
private theorem block5_8 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 8 w.val R.val T.val = true := by decide
private theorem block5_9 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 9 w.val R.val T.val = true := by decide
private theorem block5_10 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 10 w.val R.val T.val = true := by decide
private theorem block5_11 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 11 w.val R.val T.val = true := by decide
private theorem block5_12 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 12 w.val R.val T.val = true := by decide
private theorem block5_13 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 13 w.val R.val T.val = true := by decide
private theorem block5_14 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 14 w.val R.val T.val = true := by decide
private theorem block5_15 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 15 w.val R.val T.val = true := by decide
private theorem block5_16 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 16 w.val R.val T.val = true := by decide
private theorem block5_17 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 17 w.val R.val T.val = true := by decide
private theorem block5_18 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 5 18 w.val R.val T.val = true := by decide
theorem check5 (x w R T : Nat) (hx : keep1 5 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 5 x w R T=true := by
  have hx' : x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  rcases hx' with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x
  · exact block5_2 W RR TT
  · exact block5_3 W RR TT
  · exact block5_4 W RR TT
  · exact block5_5 W RR TT
  · exact block5_6 W RR TT
  · exact block5_7 W RR TT
  · exact block5_8 W RR TT
  · exact block5_9 W RR TT
  · exact block5_10 W RR TT
  · exact block5_11 W RR TT
  · exact block5_12 W RR TT
  · exact block5_13 W RR TT
  · exact block5_14 W RR TT
  · exact block5_15 W RR TT
  · exact block5_16 W RR TT
  · exact block5_17 W RR TT
  · exact block5_18 W RR TT
#print axioms check5
end NeutralNineCap.TransparentFourthRanks
