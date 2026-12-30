import P196.MovingWallRegeneration.CoefficientNineRefill.Gate
import P196.MovingWallRegeneration.CoefficientNineRefill.NormalLeft

/-! The normal LEFT recharge paired with the nine-entry RIGHT cap.
The two opposition hypotheses describe preservation of the intervening
neutral channel. They are not consequences of arbitrary complete splices.
All carries in those hypotheses are actual normalization carries. -/
namespace V3NineRefill
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NeutralChannel.Recharge V3NineRefill.NormalLeft
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- The normal LEFT cap after its next even/odd pair, using the actual
RIGHT carries of the two computed entry caps. -/
def normalFourth (t : Nat) (P : List Nat) (w a : Nat) : List Nat :=
  let R2 := [2*a,2*a+4,9,2,9,10]
  let R3 := capNext (t+2) R2
  leftOdd (t+3)
    (leftEven (t+2) (returned t P w)
      (capIn (t+2) R2) (highCarry (t+2) R2))
    (highCarry (t+3) R3)

/-- Ten original bounded splices from the actual normal LEFT middle cap
and the nine-entry RIGHT cap cannot also preserve opposed carries at
the two displayed later sources. No exclusion is asserted for a path that
changes the neutral channel, the caps, or the fixed right trim. -/
theorem normal_entry_incompatible (t a q w y : Nat) (P : List Nat)
    (J : Nat → List Nat) (ht : t%6=0) (ha : a≤7)
    (hP : ∀ v ∈ P, v≤18) (hw : w=3 ∨ w=12) (hy : y=2 ∨ y=11)
    (hstart : J 0=word (leftEven t (P++[w,y,14]) 1 0) q (nineEntryTarget a))
    (hb : ∀ i<10, ∀ v ∈ J i, v≤18)
    (hs : ∀ i<10,
      mwNextJ 10 (B (t+1+i)) (U (t+1+i)) (J i) (V (t+1+i)) (C (t+1+i))=
        U (t+1+i+1) ++ (J (i+1) ++ V (t+1+i+1)))
    (hop2 : lowCarry (t+2) (returned t P w) +
      highCarry (t+2) [2*a,2*a+4,9,2,9,10]=1)
    (hop4 : lowCarry (t+4) (normalFourth t P w a) +
      highCarry (t+4)
        (capNext (t+3) (capNext (t+2) [2*a,2*a+4,9,2,9,10]))=1) : False := by
  have hshape := even_recharge_shape t P w y hP hw hy
  have hstart' : J 0=((leftPrefix t P w++[5,7,4])++List.replicate q 9)++
      nineEntryTarget a := by
    simpa only [word,hshape,List.append_assoc] using hstart
  have hlow2 := first_return_carry t P w
  have hhigh2 : highCarry (t+2) [2*a,2*a+4,9,2,9,10]=0 := by omega
  have ha4 := nine_entry_phase2_selects_four t a J
    ((leftPrefix t P w++[5,7,4])++List.replicate q 9) ht ha hstart' hb hs hhigh2
  subst a
  have hcaps := nine_entry_four_phase4_high t ht
  have ht3 : (t+3)%6=3 := by omega
  have hhigh3 : highCarry (t+3) [18,11,2,12,12,0]=1 := by
    simp [highCarry,rightCarry,ht3,norm_cons]
  have hin2 : capIn (t+2) [8,12,9,2,9,10]=1 := by
    change 1-highCarry (t+2) [8,12,9,2,9,10]=1
    simpa only [Nat.reduceMul,Nat.reduceAdd] using
      congrArg (fun z : Nat => 1-z) hhigh2
  have hleft4 : lowCarry (t+4) (normalFourth t P w 4)=1 := by
    simp only [normalFourth,Nat.reduceMul,Nat.reduceAdd,hin2,hcaps.1,hhigh3]
    have hhigh2' : highCarry (t+2) [8,12,9,2,9,10]=0 := by
      simpa only [Nat.reduceMul,Nat.reduceAdd] using hhigh2
    rw [hhigh2']
    exact (second_pair_carries t P w).2.2
  have hright4 : highCarry (t+4)
      (capNext (t+3) (capNext (t+2) [8,12,9,2,9,10]))=1 := by
    rw [hcaps.1,hcaps.2.1]
    exact hcaps.2.2
  simp only [Nat.reduceMul,Nat.reduceAdd,hleft4,hright4] at hop4
  omega

#print axioms normal_entry_incompatible
end V3NineRefill
