import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block13_14 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 13 14 w.val R.val T.val = true := by decide
private theorem block13_15 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 13 15 w.val R.val T.val = true := by decide
private theorem block13_16 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 13 16 w.val R.val T.val = true := by decide
private theorem block13_17 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 13 17 w.val R.val T.val = true := by decide
private theorem block13_18 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 13 18 w.val R.val T.val = true := by decide
theorem check13 (x w R T : Nat) (hx : keep1 13 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 13 x w R T=true := by
  have hx' : x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  rcases hx' with h|h|h|h|h <;> subst x
  · exact block13_14 W RR TT
  · exact block13_15 W RR TT
  · exact block13_16 W RR TT
  · exact block13_17 W RR TT
  · exact block13_18 W RR TT
#print axioms check13
end NeutralNineCap.TransparentFourthRanks
