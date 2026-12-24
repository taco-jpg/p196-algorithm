import Lean.PrivateName
import P196.NeutralNineCap.EightBulkOpeningThirdTen
import P196.NeutralNineCap.EightBulkFourThirteenCorridor

/-! Transfer the existing complete opening corridor to the two remaining
nonexceptional third-ten roots. The auxiliary row0 is used only in the
OpeningWindows certificate. Actual rows1 through6 remain unchanged. -/
namespace NeutralNineCap.EightBulkTenCorridorTransport
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "tenCorridorOpeningTransport" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkOpeningThirdTen
    `NeutralNineCap.EightBulkOpeningThirdTen.one_opening_windows))

/-- Both actual later rows and their actual prefix carries are retained. -/
theorem opening_third_ten_corridor
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (P : List Nat) (e : Nat) (he : e≤1)
    (hroot : X 0=P++[13+e,10,1,4]) :
    EightBulkFourThirteenCorridor.CorridorAt X C e := by
  have h9 : 13+e≠9 := by omega
  let Y : Nat → List Nat := fun t =>
    if t=0 then P++[13+e,1,1,4] else X t
  have hY : OpeningWindows Y C J :=
    tenCorridorOpeningTransport X C J h P (13+e) h9 hroot
  have hc := EightBulkFourThirteenCorridor.opening_remaining_fourth_corridor
    Y C J hY P (13+e) e he (Or.inr rfl) (by simp [Y])
  refine ⟨?_⟩
  simpa [Y] using hc.route

theorem returning_full_third_ten_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (e : Nat) (he : e≤1)
    (hroot : word 0++R 0=P++[13+e,10,1,4]) :
    EightBulkFourThirteenCorridor.CorridorAt
      (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) e :=
  opening_third_ten_corridor (fun t => word t++R t)
    (fun t => if t%2=0 then 1 else 0) (fun _ => 9)
    (existingSevenTailOpeningWindows k R hk h) P e he hroot

theorem returning_cap_third_ten_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (e : Nat) (he : e≤1)
    (hroot : R 0=P++[13+e,10,1,4]) :
    EightBulkFourThirteenCorridor.CorridorAt
      (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) e := by
  apply returning_full_third_ten_corridor k R hk h (word 0++P) e he
  simp only [hroot,List.append_assoc]

#print axioms opening_third_ten_corridor
#print axioms returning_full_third_ten_corridor
#print axioms returning_cap_third_ten_corridor
end NeutralNineCap.EightBulkTenCorridorTransport
