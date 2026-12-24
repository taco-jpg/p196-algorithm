import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block11_8 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 11 8 w.val R.val T.val = true := by decide
private theorem block11_9 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 11 9 w.val R.val T.val = true := by decide
private theorem block11_10 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 11 10 w.val R.val T.val = true := by decide
private theorem block11_11 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 11 11 w.val R.val T.val = true := by decide
private theorem block11_12 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 11 12 w.val R.val T.val = true := by decide
private theorem block11_13 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 11 13 w.val R.val T.val = true := by decide
private theorem block11_14 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 11 14 w.val R.val T.val = true := by decide
private theorem block11_15 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 11 15 w.val R.val T.val = true := by decide
private theorem block11_16 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 11 16 w.val R.val T.val = true := by decide
private theorem block11_17 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 11 17 w.val R.val T.val = true := by decide
private theorem block11_18 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 11 18 w.val R.val T.val = true := by decide
theorem check11 (x w R T : Nat) (hx : keep1 11 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 11 x w R T=true := by
  have hx' : x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  rcases hx' with h|h|h|h|h|h|h|h|h|h|h <;> subst x
  · exact block11_8 W RR TT
  · exact block11_9 W RR TT
  · exact block11_10 W RR TT
  · exact block11_11 W RR TT
  · exact block11_12 W RR TT
  · exact block11_13 W RR TT
  · exact block11_14 W RR TT
  · exact block11_15 W RR TT
  · exact block11_16 W RR TT
  · exact block11_17 W RR TT
  · exact block11_18 W RR TT
#print axioms check11
end NeutralNineCap.TransparentFourthRanks
