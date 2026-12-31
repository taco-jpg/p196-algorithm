import Lean.PrivateName
import P196.Direct196Overflow.BTenThirteenSixFifteenRestriction
import P196.Actual196BandP1SurvivorIncoming

/-! Source-only actual ninth-family exclusion.
The accepted 5617 history and 16149 growing history are reused with their
original witnesses and complete nextColumns maps.  The new sixth-column
bound is applied to the same third nongrowing predecessor.
-/
namespace P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenNineTailExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BandP1EscapeRestriction Actual196BandP1SurvivorIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "c01NinthTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "c01NinthRestriction[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenThirteenSixFifteenRestriction
  let space := `Direct196Overflow.BTenThirteenSixFifteenRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem prefix_six_of_four
    (q : Nat → Nat) (a b c d e f : Nat)
    (front : wordPrefix q 4=[a,b,c,d]) (fifth : q 4=e) (sixth : q 5=f) :
    wordPrefix q 6=[a,b,c,d,e,f] := by
  have h0 : q 0=a := congrArg (fun xs : List Nat => xs.getD 0 0) front
  have h1 : q 1=b := congrArg (fun xs : List Nat => xs.getD 1 0) front
  have h2 : q 2=c := congrArg (fun xs : List Nat => xs.getD 2 0) front
  have h3 : q 3=d := congrArg (fun xs : List Nat => xs.getD 3 0) front
  change [q 0,q 1,q 2,q 3,q 4,q 5]=[a,b,c,d,e,f]
  rw [h0,h1,h2,h3,fifth,sixth]

theorem actual_one_six_fourteen_nine_sixth_bound
    (t W v w : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,6,14,9,v,w]) :
    w≤v+10 := by
  have front := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[1,6,14,9] at front
  obtain ⟨e,K,canE,roomK,same,_width,maps,grow,_current,source,_tail⟩ :=
    actual_one_six_fourteen_nine_growing_history t W d (by omega) can front
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have q0 : q 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=5 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have q2 : q 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have q3 : q 3=0 := congrArg (fun xs : List Nat => xs.getD 3 0) source
  have roomK6 : 6≤K := by
    by_cases wide : 6≤K
    · exact wide
    · have thin : K=5 := by omega
      have symmetry := ad.2.2.2.1 1 (by omega)
      have reflected : q 1=q 3 := by simpa [thin] using symmetry
      omega
  have low4 : DecimalDigits.carry q 4=0 := by
    change (q 3+(q 2+(q 1+(q 0+0)/10)/10)/10)/10=0
    rw [q0,q1,q2,q3] <;> decide
  have current4 : columnSum d W 4=v :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have current5 : columnSum d W 5=w :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  have target4 : nextColumns q K 4=v := (maps 4 (by omega)).trans current4
  have target5 : nextColumns q K 5=w := (maps 5 (by omega)).trans current5
  have emission4 := c01NinthTen[growing_emission] q K 4 ad
    (by decide) (by omega) grow
  have emission5 := c01NinthTen[growing_emission] q K 5 ad
    (by decide) (by omega) grow
  change nextColumns q K 4=(q 4+DecimalDigits.carry q 4)%10+
    (q 3+DecimalDigits.carry q (K-4))%10 at emission4
  change nextColumns q K 5=(q 5+DecimalDigits.carry q 5)%10+
    (q 4+DecimalDigits.carry q (K-5))%10 at emission5
  have far4bit := DecimalDigits.carry_bounded q K ad.2.2.1
    (K-4) (Nat.sub_le K 4)
  have far5bit := DecimalDigits.carry_bounded q K ad.2.2.1
    (K-5) (Nat.sub_le K 5)
  have far4mod : DecimalDigits.carry q (K-4)%10=DecimalDigits.carry q (K-4) :=
    Nat.mod_eq_of_lt (by omega)
  have out4 := target4.symm.trans emission4
  rw [low4,q3,Nat.add_zero,Nat.zero_add,far4mod] at out4
  have out5 := target5.symm.trans emission5
  have digit := Nat.mod_lt (q 5+DecimalDigits.carry q 5) (by decide : 0<10)
  have delayed : (q 4+DecimalDigits.carry q (K-5))%10≤q 4%10+1 := by omega
  omega

private theorem ng_one_zero_nine
    (x a b : Nat) (cell : c01NinthTen[NgCell] x 1 0 9 a b) :
    ∃ z, z<2 ∧ x=4+5*z ∧ a=z ∧ b=0 := by
  obtain ⟨_bound,abit,bbit,_low,reverse,balance⟩ := cell
  refine ⟨a,by omega,?_,rfl,?_⟩ <;> omega

theorem actual_ten_thirteen_fifteen_seventeen_nine_fifteen_impossible
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,13,15,17,9,15]) : False := by
  have first3 := congrArg (fun xs : List Nat => xs.take 3) word
  change wordPrefix (columnSum d W) 3=[10,13,15] at first3
  obtain ⟨s,S,canS,sameS,roomS,mapsS,zeroS,frontS,lowS3,farS3⟩ :=
    c01NinthRestriction[actual_ten_thirteen_six_fifteen_source]
      t W 1 d (by decide) can first3
  have current1 : columnSum d W 1=13 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have current3 : columnSum d W 3=17 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have current4 : columnSum d W 4=9 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have current5 : columnSum d W 5=15 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  have roomW : 6≤W := by
    by_cases wide : 6≤W
    · exact wide
    · have thin : W=5 := by omega
      have adW := canonical_admissible _ _ _ can
      have symmetry := adW.2.2.2.1 1 (by omega)
      have reflected : columnSum d W 1=columnSum d W 3 := by
        simpa [thin] using symmetry
      omega
  let qS := columnSum s S
  have adS : Admissible S qS := canonical_admissible _ _ _ canS
  have source4 := c01NinthTen[prefix_three_four] qS 5 6 17 frontS
  obtain ⟨fourthS,history⟩ :=
    actual_five_six_seventeen_history (t-1) S (qS 3) s roomS canS source4
  have cellS3 := c01NinthTen[ng_cell] qS S 3 1 1 17 adS (by omega) zeroS
    lowS3 farS3 ((mapsS 3 (by omega)).trans current3)
  obtain ⟨_sourceS3,farS4,lowS4⟩ := c01NinthTen[ng_old_inverse]
    _ _ _ _ _ _ cellS3 (by decide) (by decide) (by decide) (by decide)
  change DecimalDigits.carry qS 4=1 at lowS4
  change DecimalDigits.carry qS (S-4)=0 at farS4
  have cellS4 := c01NinthTen[ng_cell] qS S 4 1 0 9 adS (by omega) zeroS
    lowS4 farS4 ((mapsS 4 (by omega)).trans current4)
  obtain ⟨z,zbit,fifthS,lowS5,farS5⟩ := ng_one_zero_nine _ _ _ cellS4
  have cellS5 := c01NinthTen[ng_cell] qS S 5 z 0 15 adS (by omega) zeroS
    lowS5 farS5 ((mapsS 5 (by omega)).trans current5)
  obtain ⟨rawS5,_farS6,_lowS6⟩ := c01NinthTen[ng_old_inverse]
    _ _ _ _ _ _ cellS5 (by decide) (by decide) (by decide) zbit
  have sixthS : qS 5=7 := by
    rcases (show z=0 ∨ z=1 by omega) with hz | hz <;> simp [hz] at rawS5 <;> exact rawS5

  obtain ⟨r,R,stepR,u,U,stepU⟩ := history
  obtain ⟨canR,sameR,_widthR,mapsR,zeroR,_currentS,frontR,_tailR⟩ := stepR
  obtain ⟨canU,sameU,_widthU,mapsU,zeroU,_currentR,frontU,_tailU⟩ := stepU
  let qR := columnSum r R
  have adR : Admissible R qR := canonical_admissible _ _ _ canR
  have r0 : qR 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) frontR
  have r1 : qR 1=13 := congrArg (fun xs : List Nat => xs.getD 1 0) frontR
  have r2 : qR 2=8 := congrArg (fun xs : List Nat => xs.getD 2 0) frontR
  have r3 : qR 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) frontR
  have lowR3 : DecimalDigits.carry qR 3=0 := by
    change (qR 2+(qR 1+(qR 0+0)/10)/10)/10=0
    rw [r0,r1,r2] <;> decide
  have lowR4 : DecimalDigits.carry qR 4=0 := by
    change (qR 3+DecimalDigits.carry qR 3)/10=0
    rw [lowR3,r3] <;> decide
  have cellR3 := c01NinthTen[ng_cell] qR R 3 0
    (DecimalDigits.carry qR (R-3)) 18 adR (by omega) zeroR lowR3 rfl
    ((mapsR 3 (by omega)).trans fourthS)
  obtain ⟨_rbound,_rabit,rfarbit,_rnext,_rreverse,rbalance⟩ := cellR3
  change 18+10*(DecimalDigits.carry qR 4+DecimalDigits.carry qR (R-3))=
    2*qR 3+0+DecimalDigits.carry qR (R-4) at rbalance
  rw [lowR4,r3] at rbalance
  have farR4 : DecimalDigits.carry qR (R-4)=0 := by omega
  have cellR4 := c01NinthTen[ng_cell] qR R 4 0 0 (4+5*z) adR
    (by omega) zeroR lowR4 farR4 ((mapsR 4 (by omega)).trans fifthS)
  have R4 : qR 4=2+2*z ∧ DecimalDigits.carry qR 5=0 ∧
      DecimalDigits.carry qR (R-5)=z := by
    rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
    · obtain ⟨value,far,low⟩ := c01NinthTen[ng_old_inverse]
        _ _ _ _ _ _ cellR4 (by decide) (by decide) (by decide) (by decide)
      exact ⟨value,low,far⟩
    · obtain ⟨value,low,far⟩ := c01NinthTen[ng_zero_zero_nine_bit]
        _ _ _ 1 (by decide) cellR4
      exact ⟨value,low,far⟩
  obtain ⟨fifthR,lowR5,farR5⟩ := R4
  have cellR5 := c01NinthTen[ng_cell] qR R 5 0 z 7 adR
    (by omega) zeroR lowR5 farR5 ((mapsR 5 (by omega)).trans sixthS)
  obtain ⟨rawR5,_farR6,_lowR6⟩ := c01NinthTen[ng_old_inverse]
    _ _ _ _ _ _ cellR5 (by decide) (by decide) (by decide) (by decide)
  have sixthR : qR 5=3+10*z := by omega

  let qU := columnSum u U
  have adU : Admissible U qU := canonical_admissible _ _ _ canU
  have u0 : qU 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) frontU
  have u1 : qU 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) frontU
  have u2 : qU 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) frontU
  have u3 : qU 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) frontU
  have lowU3 : DecimalDigits.carry qU 3=1 := by
    change (qU 2+(qU 1+(qU 0+0)/10)/10)/10=1
    rw [u0,u1,u2] <;> decide
  have lowU4 : DecimalDigits.carry qU 4=1 := by
    change (qU 3+DecimalDigits.carry qU 3)/10=1
    rw [lowU3,u3] <;> decide
  have cellU3 := c01NinthTen[ng_cell] qU U 3 1
    (DecimalDigits.carry qU (U-3)) 9 adU (by omega) zeroU lowU3 rfl
    ((mapsU 3 (by omega)).trans r3)
  obtain ⟨_ubound,_uabit,ufarbit,_unext,_ureverse,ubalance⟩ := cellU3
  change 9+10*(DecimalDigits.carry qU 4+DecimalDigits.carry qU (U-3))=
    2*qU 3+1+DecimalDigits.carry qU (U-4) at ubalance
  rw [lowU4,u3] at ubalance
  have farU4 : DecimalDigits.carry qU (U-4)=0 := by omega
  have cellU4 := c01NinthTen[ng_cell] qU U 4 1 0 (2+2*z) adU
    (by omega) zeroU lowU4 farU4 ((mapsU 4 (by omega)).trans fifthR)
  obtain ⟨rawU4,rawFarU5,lowU5⟩ := c01NinthTen[ng_old_inverse]
    _ _ _ _ _ _ cellU4 (by omega) (by omega) (by omega) (by decide)
  have fifthU : qU 4=z := by
    rcases (show z=0 ∨ z=1 by omega) with hz | hz <;> simp [hz] at rawU4 ⊢ <;> exact rawU4
  have farU5 : DecimalDigits.carry qU (U-5)=1 := by
    rcases (show z=0 ∨ z=1 by omega) with hz | hz <;> simpa [hz] using rawFarU5
  have cellU5 := c01NinthTen[ng_cell] qU U 5 0 1 (3+10*z) adU
    (by omega) zeroU lowU5 farU5 ((mapsU 5 (by omega)).trans sixthR)
  obtain ⟨rawU5,_farU6,_lowU6⟩ := c01NinthTen[ng_old_inverse]
    _ _ _ _ _ _ cellU5 (by omega) (by omega) (by omega) (by decide)
  have sixthU : qU 5=11+5*z := by
    rcases (show z=0 ∨ z=1 by omega) with hz | hz <;> simp [hz] at rawU5 ⊢ <;> exact rawU5
  have fullU := prefix_six_of_four qU 1 6 14 9 z (11+5*z) frontU fifthU sixthU
  have bound := actual_one_six_fourteen_nine_sixth_bound
    (((t-1)-1)-1) U z (11+5*z) u (by omega) canU fullU
  omega

end P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenNineTailExclusion

#print axioms P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenNineTailExclusion.actual_one_six_fourteen_nine_sixth_bound
#print axioms P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenNineTailExclusion.actual_ten_thirteen_fifteen_seventeen_nine_fifteen_impossible
