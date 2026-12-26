import P196.NeutralNineCap.EightBulkFifteenThirteenFiveProfile
import P196.NeutralNineCap.EightBulkZeroFifteenThirteenOpeningObstruction

/-! The original zero predecessor of(15,13) is excluded by its exact
first three physical windows. The genuine predecessor is therefore9. -/
namespace NeutralNineCap.EightBulkFifteenThirteenNinePredecessor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFifteenThirteenTwoSmallCarry

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

theorem returning_full_zero_fifteen_thirteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[0,15,13,6,11,10,5,5,5,1,4]) : False := by
  have hroot15 : word 0++R 0=(P++[0])++[15,13,6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨Q,U1,_U2,T,_Q5,_Q7,_Q8,_P9,p,c,hPQ,_hQb,_hp,_hPzero,_hp9,_hc,
    hX1,hc1,_hX2,hX3,hTone,hp0,_remaining⟩ :=
    EightBulkFifteenThirteenFiveProfile.returning_full_fifteen_thirteen_five_profile
      k R hk h (P++[0]) hroot15
  have hpzero : p=0 := (last_cell_eq P Q 0 p hPQ).symm
  have hcone : c=1 := hp0 hpzero
  rw [hpzero] at hX1
  change word 1++R 1=U1++[6,10,10,8,3,6,10,10,6,5] at hX1
  rw [hpzero,hcone] at hX3
  change word 3++R 3=T++[6,2,9,14,10,5,2,5,5] at hX3
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  exact EightBulkZeroFifteenThirteenOpeningObstruction.zero_fifteen_thirteen_opening_impossible
    X C (fun _ => 9) hW P U1 T rfl rfl hroot hX1 (hc1.trans hcone) hX3 hTone

theorem returning_full_fifteen_thirteen_nine_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[15,13,6,11,10,5,5,5,1,4]) :
    ∃ Q : List Nat, P=Q++[9] ∧ bounded Q ∧ exitCarry Q 1=0 ∧ exitCarry P 1=0 := by
  obtain ⟨Q,p,hPQ,hQb,hp,hPzero,hp9⟩ :=
    EightBulkFifteenThirteenZeroNine.returning_full_fifteen_thirteen_zero_nine
      k R hk h P hroot
  rcases hp with hpzero|hpnine
  · have hz : word 0++R 0=Q++[0,15,13,6,11,10,5,5,5,1,4] := by
      simpa only [hPQ,hpzero,List.append_assoc,List.cons_append,List.nil_append] using hroot
    exact False.elim (returning_full_zero_fifteen_thirteen_impossible k R hk h Q hz)
  · exact ⟨Q,by simpa only [hpnine] using hPQ,hQb,hp9 hpnine,hPzero⟩

theorem returning_cap_fifteen_thirteen_nine_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[15,13,6,11,10,5,5,5,1,4]) :
    ∃ Q : List Nat, word 0++P=Q++[9] ∧ bounded Q ∧
      exitCarry Q 1=0 ∧ exitCarry (word 0++P) 1=0 := by
  have hfull : word 0++R 0=(word 0++P)++[15,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fifteen_thirteen_nine_predecessor k R hk h (word 0++P) hfull

#print axioms returning_full_zero_fifteen_thirteen_impossible
#print axioms returning_full_fifteen_thirteen_nine_predecessor
#print axioms returning_cap_fifteen_thirteen_nine_predecessor
end NeutralNineCap.EightBulkFifteenThirteenNinePredecessor
