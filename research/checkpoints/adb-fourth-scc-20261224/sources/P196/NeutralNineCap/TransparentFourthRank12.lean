import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block12_0 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 12 0 w.val R.val T.val = true := by decide
private theorem block12_1 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 12 1 w.val R.val T.val = true := by decide
private theorem block12_2 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 12 2 w.val R.val T.val = true := by decide
private theorem block12_3 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 12 3 w.val R.val T.val = true := by decide
private theorem block12_4 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 12 4 w.val R.val T.val = true := by decide
private theorem block12_5 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 12 5 w.val R.val T.val = true := by decide
private theorem block12_6 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 12 6 w.val R.val T.val = true := by decide
private theorem block12_9 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 12 9 w.val R.val T.val = true := by decide
private theorem block12_10 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 12 10 w.val R.val T.val = true := by decide
private theorem block12_11 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 12 11 w.val R.val T.val = true := by decide
theorem check12 (x w R T : Nat) (hx : keep1 12 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 12 x w R T=true := by
  have hx' : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=9 ∨ x=10 ∨ x=11 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  rcases hx' with h|h|h|h|h|h|h|h|h|h <;> subst x
  · exact block12_0 W RR TT
  · exact block12_1 W RR TT
  · exact block12_2 W RR TT
  · exact block12_3 W RR TT
  · exact block12_4 W RR TT
  · exact block12_5 W RR TT
  · exact block12_6 W RR TT
  · exact block12_9 W RR TT
  · exact block12_10 W RR TT
  · exact block12_11 W RR TT
#print axioms check12
end NeutralNineCap.TransparentFourthRanks
