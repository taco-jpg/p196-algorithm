import P196.PeriodicCapReturn.SpatialThreeCharge
import Lean

/-! Spatial-three RIGHT charge at every completed physical lap, for an
arbitrary positive return period divisible by 228. The last two actual
edges of each lap reset the charge. Cap rows stay independently indexed;
no equality between different lap boundaries is assumed. The original
six-case closing certificate is imported without another finite check. -/
namespace PeriodicCapReturn.SpatialThreeChargePeriods

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N228SpatialThreeBulk Agent2Exterior PaperMod11
open PeriodicCapReturn.SpatialThreeCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Ordinary elaboration of the already accepted private spatial-cut
identity. This references its proof term and reruns no enumeration. -/
private theorem saved_offset_mod_cut :
    ∀ t s : Nat, ∀ sign : Int,
      rightOffset t (s%3) sign = rightOffset t s sign := by
  run_tac
    let name := Lean.mkPrivateNameCore
      `P196.PeriodicCapReturn.SpatialThreeCharge
      `PeriodicCapReturn.SpatialThreeCharge.offset_mod_cut
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent name)))

/-- Reuse the exact six previously checked closing residues. -/
private theorem saved_closing_table : ∀ s : Fin 3, ∀ p : Fin 2,
    ((-2)*rightOffset 682 s.val (if p.val=0 then 1 else -1)+
      rightOffset 683 s.val (if p.val=0 then 1 else -1))%11 =
        rootResidue p.val s.val := by
  run_tac
    let name := Lean.mkPrivateNameCore
      `P196.PeriodicCapReturn.SpatialThreeCharge
      `PeriodicCapReturn.SpatialThreeCharge.closing_table
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent name)))

/-- All temporal arguments in the actual offset are controlled by the
76-phase exterior and the 114-phase spatial-three bulk. -/
theorem rightOffset_phase_congr (t u s : Nat) (sign : Int)
    (h76 : t%76=u%76) (h114 : t%114=u%114) :
    rightOffset t s sign = rightOffset u s sign := by
  have hn114 : (t+1)%114=(u+1)%114 := by omega
  simp only [rightOffset,frameOffset,word,lowIn,highIn,highDigit,
    cell,h76,h114,hn114]

/-- Charge offset repeats after every complete physical lap. This does
not assert any repetition of the actual free cap rows. -/
theorem rightOffset_laps (t j s : Nat) (sign : Int) :
    rightOffset (228*j+t) s sign = rightOffset t s sign :=
  rightOffset_phase_congr (228*j+t) t s sign (by omega) (by omega)

private theorem closing_charge (width s : Nat) :
    ((-2)*rightOffset 682 s (paritySign width)+
      rightOffset 683 s (paritySign width))%11 =
        rootResidue width s := by
  rw [← saved_offset_mod_cut 682 s,← saved_offset_mod_cut 683 s]
  simp only [paritySign_mod]
  have ht := saved_closing_table
    ⟨s%3,Nat.mod_lt _ (by decide)⟩
    ⟨width%2,Nat.mod_lt _ (by decide)⟩
  simpa only [rootResidue,Nat.mod_mod] using ht

/-- Every completed nonempty lap has the prescribed charge, even though
its cap row need not equal any previous lap's row. The true final-to-zero
edge is included when j=n. Width constancy is derived from acceptance. -/
theorem returning_right_lap_charge (n s : Nat) (R : Nat → List Nat)
    (h : PeriodicCapReturn.RightCaps (228*n) (fun t=>tile t s) R)
    (j : Nat) (hj : 0<j) (hjn : j≤n) :
    alternatingSum (R ((228*j)%(228*n)))%11 =
      rootResidue (R 0).length s := by
  have hW := PeriodicCapReturn.Dynamics.right_caps_constant_width (228*n)
    (fun t=>tile t s) (by intro t; rfl) R h
  have ha : 228*j-2<228*n := by omega
  have hb : 228*j-1<228*n := by omega
  have hab : (228*j-2+1)%(228*n)=228*j-1 := by
    have he : 228*j-2+1=228*j-1 := by omega
    rw [he,Nat.mod_eq_of_lt hb]
  have hbc : 228*j-1+1=228*j := by omega
  have h76a : (228*j-2)%76=682%76 := by omega
  have h76b : (228*j-1)%76=683%76 := by omega
  have h114a : (228*j-2)%114=682%114 := by omega
  have h114b : (228*j-1)%114=683%114 := by omega
  have hca : chargeCoefficient (tableFrame ((228*j-2)%76))=0 := by
    rw [h76a]
    rfl
  have hcb : chargeCoefficient (tableFrame ((228*j-1)%76))=(-2:Int) := by
    rw [h76b]
    rfl
  have hoa := rightOffset_phase_congr (228*j-2) 682 s
    (paritySign (R 0).length) h76a h114a
  have hob := rightOffset_phase_congr (228*j-1) 683 s
    (paritySign (R 0).length) h76b h114b
  have hA := right_charge_step (228*j-2) s
    (R (228*j-2)) (R ((228*j-2+1)%(228*n))) (h _ ha)
  have hB := right_charge_step (228*j-1) s
    (R (228*j-1)) (R ((228*j-1+1)%(228*n))) (h _ hb)
  have hA' : alternatingSum (R (228*j-1))%11 =
      rightOffset 682 s (paritySign (R 0).length)%11 := by
    simpa only [hab,hca,Int.zero_mul,Int.zero_add,hW _ ha,hoa] using hA
  have hB' : alternatingSum (R ((228*j)%(228*n)))%11 =
      ((-2)*alternatingSum (R (228*j-1))+
        rightOffset 683 s (paritySign (R 0).length))%11 := by
    simpa only [hbc,hcb,hW _ hb,hob] using hB
  have he : alternatingSum (R ((228*j)%(228*n)))%11 =
      ((-2)*rightOffset 682 s (paritySign (R 0).length)+
        rightOffset 683 s (paritySign (R 0).length))%11 := by omega
  exact he.trans (closing_charge (R 0).length s)

/-- The existing root-residue table applies to every positive return
period 228*n, without a 684-row premise or a shorter cap-row period. -/
theorem returning_right_root_charge_laps (n s : Nat) (hn : 0<n)
    (R : Nat → List Nat)
    (h : PeriodicCapReturn.RightCaps (228*n) (fun t=>tile t s) R) :
    alternatingSum (R 0)%11 = rootResidue (R 0).length s := by
  simpa only [Nat.mod_self] using
    returning_right_lap_charge n s R h n hn (Nat.le_refl n)

/-- The zero boundary uses the true closing edge; positive boundaries
use their own preceding two edges. Equality here is only modulo eleven. -/
theorem returning_right_all_boundary_charges (n s : Nat) (hn : 0<n)
    (R : Nat → List Nat)
    (h : PeriodicCapReturn.RightCaps (228*n) (fun t=>tile t s) R)
    (j : Nat) (hj : j≤n) :
    alternatingSum (R ((228*j)%(228*n)))%11 =
      rootResidue (R 0).length s := by
  by_cases hz : j=0
  · subst j
    simpa only [Nat.mul_zero,Nat.zero_mod] using
      returning_right_root_charge_laps n s hn R h
  · exact returning_right_lap_charge n s R h j (by omega) hj

/-- Complete original paired Boolean acceptance supplies the RIGHT side
and every actual edge. No separate one-sided checker is substituted. -/
theorem checked_right_root_charge_laps (n s : Nat) (hn : 0<n)
    (left right : List (List Nat))
    (h : PeriodicCapReturn.capsB (228*n) (fun t=>tile t s) left right=true) :
    alternatingSum (right.getD 0 [])%11 =
      rootResidue (right.getD 0 []).length s :=
  returning_right_root_charge_laps n s hn (fun t=>right.getD t [])
    (PeriodicCapReturn.capsB_sound (228*n) (fun t=>tile t s) left right h).2

#print axioms rightOffset_phase_congr
#print axioms rightOffset_laps
#print axioms returning_right_lap_charge
#print axioms returning_right_root_charge_laps
#print axioms returning_right_all_boundary_charges
#print axioms checked_right_root_charge_laps
end PeriodicCapReturn.SpatialThreeChargePeriods
