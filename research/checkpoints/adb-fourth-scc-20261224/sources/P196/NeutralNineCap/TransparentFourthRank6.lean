import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block6_1 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 6 1 w.val R.val T.val = true := by decide
private theorem block6_2 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 6 2 w.val R.val T.val = true := by decide
private theorem block6_3 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 6 3 w.val R.val T.val = true := by decide
private theorem block6_9 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 6 9 w.val R.val T.val = true := by decide
theorem check6 (x w R T : Nat) (hx : keep1 6 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 6 x w R T=true := by
  have hx' : x=1 ∨ x=2 ∨ x=3 ∨ x=9 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  rcases hx' with h|h|h|h <;> subst x
  · exact block6_1 W RR TT
  · exact block6_2 W RR TT
  · exact block6_3 W RR TT
  · exact block6_9 W RR TT
#print axioms check6
end NeutralNineCap.TransparentFourthRanks
