import P196.NeutralNineForwardSearch.BoxPartition
import P196.NeutralNineLeftCharge.Main

namespace NeutralNineForwardSearch.HeldQ0
open NeutralNineLeftCharge
open N76LiteralBridge.AlternatingCharge Agent2Exterior PaperMod11
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The root mass is the explicit saved branch hypothesis; the root charge
is an existing necessary condition for every actual width20 LEFT cap. -/
def rootResidues (Q : List Nat) : Bool :=
  decide (Q.sum % 9 = 3 ∧ alternatingSum Q % 11 = 3)

def residueBoxRejected (Ds : List (List Nat)) : Bool :=
  (boxWords Ds).all (fun Q => !(rootResidues Q) || !(returns228 Q))

theorem rejected_split (pre : List (List Nat))
    (A B : List Nat) (post : List (List Nat))
    (hA : residueBoxRejected (pre ++ A::post)=true)
    (hB : residueBoxRejected (pre ++ B::post)=true) :
    residueBoxRejected (pre ++ (A++B)::post)=true := by
  unfold residueBoxRejected
  apply List.all_eq_true.mpr
  intro Q hQ
  have hf := (mem_boxWords Q (pre ++ (A++B)::post)).mp hQ
  rcases BoxPartition.fits_split Q pre A B post hf with ha | hb
  · exact (List.all_eq_true.mp hA) Q
      ((mem_boxWords Q (pre ++ A::post)).mpr ha)
  · exact (List.all_eq_true.mp hB) Q
      ((mem_boxWords Q (pre ++ B::post)).mpr hb)

theorem no_cap_of_residueBoxRejected (Ds : List (List Nat))
    (hreject : residueBoxRejected Ds=true) (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hmass : (P 0).sum % 9 = 3) (hbox : FitsBox (P 0) Ds) : False := by
  have hm : P 0∈boxWords Ds := (mem_boxWords (P 0) Ds).mpr hbox
  have hb : (!(rootResidues (P 0)) || !(returns228 (P 0)))=true :=
    (List.all_eq_true.mp hreject) (P 0) hm
  have hc : rootResidues (P 0)=true := by
    unfold rootResidues
    apply decide_eq_true
    exact ⟨hmass,left20_root_charge P hw hL⟩
  have hr := returns228_of_cap P hw hL
  rw [hc,hr] at hb
  cases hb

#print axioms rejected_split
#print axioms no_cap_of_residueBoxRejected
end NeutralNineForwardSearch.HeldQ0
