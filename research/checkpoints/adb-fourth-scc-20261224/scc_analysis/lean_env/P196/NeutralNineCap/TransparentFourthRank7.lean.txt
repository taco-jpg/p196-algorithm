import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block7_4 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 4 w.val R.val T.val = true := by decide
private theorem block7_5 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 5 w.val R.val T.val = true := by decide
private theorem block7_6 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 6 w.val R.val T.val = true := by decide
private theorem block7_7 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 7 w.val R.val T.val = true := by decide
private theorem block7_8 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 8 w.val R.val T.val = true := by decide
private theorem block7_9 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 9 w.val R.val T.val = true := by decide
private theorem block7_10 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 10 w.val R.val T.val = true := by decide
private theorem block7_11 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 11 w.val R.val T.val = true := by decide
private theorem block7_12 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 12 w.val R.val T.val = true := by decide
private theorem block7_13 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 13 w.val R.val T.val = true := by decide
private theorem block7_14 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 14 w.val R.val T.val = true := by decide
private theorem block7_15 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 15 w.val R.val T.val = true := by decide
private theorem block7_16 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 16 w.val R.val T.val = true := by decide
private theorem block7_17 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 17 w.val R.val T.val = true := by decide
private theorem block7_18 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 7 18 w.val R.val T.val = true := by decide
theorem check7 (x w R T : Nat) (hx : keep1 7 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 7 x w R T=true := by
  have hx' : x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  rcases hx' with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x
  · exact block7_4 W RR TT
  · exact block7_5 W RR TT
  · exact block7_6 W RR TT
  · exact block7_7 W RR TT
  · exact block7_8 W RR TT
  · exact block7_9 W RR TT
  · exact block7_10 W RR TT
  · exact block7_11 W RR TT
  · exact block7_12 W RR TT
  · exact block7_13 W RR TT
  · exact block7_14 W RR TT
  · exact block7_15 W RR TT
  · exact block7_16 W RR TT
  · exact block7_17 W RR TT
  · exact block7_18 W RR TT
#print axioms check7
end NeutralNineCap.TransparentFourthRanks
