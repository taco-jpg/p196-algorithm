import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthRanks
open NeutralNineCap.TransparentThirdCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem block4_9 : ∀ (w : Fin 19) (R T : Fin 2), fourthCheck 4 9 w.val R.val T.val = true := by decide
theorem check4 (x w R T : Nat) (hx : keep1 4 x=true) (hw : w≤18) (hR : R≤1) (hT : T≤1) : fourthCheck 4 x w R T=true := by
  have hx' : x=9 := by
    simp [keep1,keep0,hasOut,hasIn,hasOutAfter] at hx
    omega
  let W : Fin 19 := ⟨w, by omega⟩
  let RR : Fin 2 := ⟨R, by omega⟩
  let TT : Fin 2 := ⟨T, by omega⟩
  subst x
  exact block4_9 W RR TT
#print axioms check4
end NeutralNineCap.TransparentFourthRanks
