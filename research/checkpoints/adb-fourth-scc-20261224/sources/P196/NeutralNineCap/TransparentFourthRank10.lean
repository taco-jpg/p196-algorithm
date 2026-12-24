import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block10_0 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 10 0 w.val R.val T.val = true := by decide
private theorem block10_1 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 10 1 w.val R.val T.val = true := by decide
private theorem block10_2 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 10 2 w.val R.val T.val = true := by decide
private theorem block10_4 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 10 4 w.val R.val T.val = true := by decide
private theorem block10_5 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 10 5 w.val R.val T.val = true := by decide
private theorem block10_6 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 10 6 w.val R.val T.val = true := by decide
private theorem block10_8 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 10 8 w.val R.val T.val = true := by decide
private theorem block10_9 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 10 9 w.val R.val T.val = true := by decide
theorem check10 (x w R T : Nat) (hx : keep1 10 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 10 x w R T=true := by
  have hx' : x=0 ∨ x=1 ∨ x=2 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=8 ∨ x=9 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  rcases hx' with h|h|h|h|h|h|h|h <;> subst x
  · exact block10_0 W RR TT
  · exact block10_1 W RR TT
  · exact block10_2 W RR TT
  · exact block10_4 W RR TT
  · exact block10_5 W RR TT
  · exact block10_6 W RR TT
  · exact block10_8 W RR TT
  · exact block10_9 W RR TT
#print axioms check10
end NeutralNineCap.TransparentFourthRanks
