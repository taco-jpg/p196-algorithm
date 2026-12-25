import P196.NeutralNineCap.EightBulkPrefixLift

/-! A two-edge physical obstruction in the saved304-edge prefix walk.
Rows158 and159 use the same actual third coefficients and omitted tails
in their carry equations and complete accepted transitions. The phase159
moving crop exposes the second target cell. No return is assumed.
-/
namespace NeutralNineCap.EightBulkCrop159Coherence

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem raw158 (z d : Nat) :
    (prefixFrame (rightFrameAt 158) (word 158++[3,11,z]) d).getD 10 0 =
      (z+1)%10+(11+(z+d)/10)%10 := by
  simp only [prefixFrame,rightFrameAt,PeriodicCapGluing.rightFrame,ite_self]
  rfl

private theorem raw159 (z d : Nat) :
    (prefixFrame (rightFrameAt 159) (word 159++[11,5,z]) d).getD 10 0 =
      z%10+(z+d)%10 := by
  simp only [prefixFrame,rightFrameAt,PeriodicCapGluing.rightFrame,ite_self]
  rfl

/-- The saved choice of second coefficient0 at row160 is impossible.
The conclusion holds for arbitrary actual tails and arbitrary target
first/third coefficients. Three displayed source cells are explicit;
tails beyond them, including empty tails, remain unrestricted. -/
theorem second_after_crop_ge_two
    (z0 z1 x y w : Nat) (T0 T1 U : List Nat)
    (h0 : Accept (rightFrameAt 158)
      (word 158++(3::11::z0::T0))
      (word 159++(11::5::z1::T1)))
    (h1 : Accept (rightFrameAt 159)
      (word 159++(11::5::z1::T1))
      (word 160++(x::y::w::U)))
    (hc0 : exitCarry (z0::T0).reverse (rightFrameAt 158).highIn=0)
    (hc1 : exitCarry (z1::T1).reverse (rightFrameAt 159).highIn=0) :
    2≤y := by
  let d0 := exitCarry T0.reverse (rightFrameAt 158).highIn
  let d1 := exitCarry T1.reverse (rightFrameAt 159).highIn
  have hb0 : (z0+d0)/10=0 := by
    simpa only [d0,List.reverse_cons,exit_append,exitCarry] using hc0
  have hb1 : (z1+d1)/10=0 := by
    simpa only [d1,List.reverse_cons,exit_append,exitCarry] using hc1
  have hp0 := EightBulkPrefixLift.actual_prefix_step 158
    [3,11,z0] [11,5,z1] T0 T1 d0 rfl h0 rfl
  have hp1 := EightBulkPrefixLift.actual_prefix_step 159
    [11,5,z1] [x,y,w] T1 U d1 rfl h1 rfl
  change prefixFrame (rightFrameAt 158) (word 158++[3,11,z0]) d0 =
    ((rightFrameAt 158).targetLeft++word 159++[11,5,z1]).take 11 at hp0
  change prefixFrame (rightFrameAt 159) (word 159++[11,5,z1]) d1 =
    ((rightFrameAt 159).targetLeft++word 160++[x,y,w]).take 11 at hp1
  have e0 := congrArg (fun L : List Nat => L.getD 10 0) hp0
  have e1 := congrArg (fun L : List Nat => L.getD 10 0) hp1
  dsimp only at e0 e1
  change (prefixFrame (rightFrameAt 158) (word 158++[3,11,z0]) d0).getD 10 0 =
    z1 at e0
  change (prefixFrame (rightFrameAt 159) (word 159++[11,5,z1]) d1).getD 10 0 =
    y at e1
  rw [raw158,hb0] at e0
  change (z0+1)%10+1=z1 at e0
  have hs : z1+d1<10 := by omega
  have hz : z1<10 := by omega
  rw [raw159,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt hs] at e1
  omega

#print axioms second_after_crop_ge_two

end NeutralNineCap.EightBulkCrop159Coherence
