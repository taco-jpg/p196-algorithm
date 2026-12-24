import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block15_12 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 15 12 w.val R.val T.val = true := by decide
private theorem block15_13 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 15 13 w.val R.val T.val = true := by decide
private theorem block15_14 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 15 14 w.val R.val T.val = true := by decide
private theorem block15_15 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 15 15 w.val R.val T.val = true := by decide
private theorem block15_16 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 15 16 w.val R.val T.val = true := by decide
private theorem block15_17 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 15 17 w.val R.val T.val = true := by decide
private theorem block15_18 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 15 18 w.val R.val T.val = true := by decide
theorem check15 (x w R T : Nat) (hx : keep1 15 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 15 x w R T=true := by
  have hx' : x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  rcases hx' with h|h|h|h|h|h|h <;> subst x
  · exact block15_12 W RR TT
  · exact block15_13 W RR TT
  · exact block15_14 W RR TT
  · exact block15_15 W RR TT
  · exact block15_16 W RR TT
  · exact block15_17 W RR TT
  · exact block15_18 W RR TT
#print axioms check15
end NeutralNineCap.TransparentFourthRanks
