import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block16_0 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 0 w.val R.val T.val = true := by decide
private theorem block16_1 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 1 w.val R.val T.val = true := by decide
private theorem block16_2 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 2 w.val R.val T.val = true := by decide
private theorem block16_3 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 3 w.val R.val T.val = true := by decide
private theorem block16_4 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 4 w.val R.val T.val = true := by decide
private theorem block16_5 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 5 w.val R.val T.val = true := by decide
private theorem block16_6 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 6 w.val R.val T.val = true := by decide
private theorem block16_7 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 7 w.val R.val T.val = true := by decide
private theorem block16_8 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 8 w.val R.val T.val = true := by decide
private theorem block16_9 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 9 w.val R.val T.val = true := by decide
private theorem block16_10 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 10 w.val R.val T.val = true := by decide
private theorem block16_11 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 11 w.val R.val T.val = true := by decide
private theorem block16_12 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 12 w.val R.val T.val = true := by decide
private theorem block16_13 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 13 w.val R.val T.val = true := by decide
private theorem block16_14 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 14 w.val R.val T.val = true := by decide
private theorem block16_15 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 16 15 w.val R.val T.val = true := by decide
theorem check16 (x w R T : Nat) (hx : keep1 16 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 16 x w R T=true := by
  have hx' : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  rcases hx' with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x
  · exact block16_0 W RR TT
  · exact block16_1 W RR TT
  · exact block16_2 W RR TT
  · exact block16_3 W RR TT
  · exact block16_4 W RR TT
  · exact block16_5 W RR TT
  · exact block16_6 W RR TT
  · exact block16_7 W RR TT
  · exact block16_8 W RR TT
  · exact block16_9 W RR TT
  · exact block16_10 W RR TT
  · exact block16_11 W RR TT
  · exact block16_12 W RR TT
  · exact block16_13 W RR TT
  · exact block16_14 W RR TT
  · exact block16_15 W RR TT
#print axioms check16
end NeutralNineCap.TransparentFourthRanks
