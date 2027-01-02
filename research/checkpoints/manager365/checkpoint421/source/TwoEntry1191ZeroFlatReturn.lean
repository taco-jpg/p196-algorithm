import P196.Direct196Nongrowth.TwoEntry1191ZeroSigmaOneObstruction
import P196.Direct196Nongrowth.Earlier100ThirdActual196

/-!
SOURCE_ONLY_UNCOMPILED.
The two fixed flat-v prefixes both survive the original invariant. This
source instead attaches the original earlier100 theorem to the SAME
actual predecessor h at t-5, only when h genuinely grows into the retained
flat v at t-4. The flat-head1 alternative remains. No K3 first-hit,
CountOne factory, new occurrence, or independent reflected bit is assumed.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroFlatReturn

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196History100 Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntry1191Deviation
open NormalizationBridge OverflowCarryNormalization
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroGrowingImage
open Direct196Nongrowth.TwoEntry1191ZeroPairExcluded
open Direct196Nongrowth.TwoEntry1191ZeroSigmaOneObstruction
open P196.Direct196Nongrowth.Earlier100SecondColumn
open P196.Direct196Nongrowth.Earlier100ThirdColumn
open P196.Direct196Nongrowth.Earlier100ThirdActual196
open SevenColumn.Certificate SevenColumnProjection Agent124.CodeCert Agent124.Forward

set_option autoImplicit false
set_option Elab.async false

/-- These are the two authorized fixed paths, not an occurrence claim. -/
theorem retained_flat_source_prefixes :
    lookupC Agent124.FwdW3.fset (wordCode [2,9,15])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [2,14,14])=some 0 := by
  constructor <;> rfl

/-- Bounded source equality transports both reflected output positions.
No equality of the arbitrary function tails is used. -/
private theorem flat_columns_congr
    (q r : Nat → Nat) (K : Nat)
    (same : ∀ j, j<K → q j=r j)
    (qFlat : carry q K=0) (rFlat : carry r K=0) :
    ∀ j, j<K → nextColumns q K j=nextColumns r K j := by
  intro j hj
  have backRoom : K-1-j<K := by omega
  simp only [nextColumns,qFlat,rFlat,if_true,columnSum,reflected]
  rw [output_congr_upto q r K same j hj,
    output_congr_upto q r K same (K-1-j) backRoom]

/-- Head2 alone does not choose the predecessor's width mode. -/
private theorem head_two_predecessor
    (h v : Nat → Nat) (H K : Nat)
    (admissible : Admissible H h) (room : 4≤H)
    (same : ∀ j, j<K → nextColumns h H j=v j)
    (targetRoom : 0<K) (head : v 0=2)
    (modes : (H=K ∧ carry h H=0) ∨
      (H+1=K ∧ carry h H=1)) :
    (H=K ∧ carry h H=0 ∧ h 0=1 ∧
      carry h 1=0 ∧ carry h (H-1)=0) ∨
    (H+1=K ∧ carry h H=1 ∧ h 0=11 ∧ carry h 1=1) := by
  have bound := admissible.2.2.1 0 (by omega)
  have farBit := carry_bounded h H admissible.2.2.1 (H-1) (by omega)
  have headHigh := (folded_carry_transition h H 0 (by omega)
    admissible.2.2.2.1).2
  rw [Nat.sub_zero] at headHigh
  have ordinary : carry h 1=h 0/10 := by
    change (h 0+0)/10=h 0/10
    rw [Nat.add_zero]
  rcases modes with ⟨width,flat⟩ | ⟨width,growing⟩
  · have emission := folded_emission_no_overflow h H 0 (by omega)
      admissible.2.2.2.1 flat
    have zero : carry h 0=0 := rfl
    rw [same 0 targetRoom,head,Nat.sub_zero,zero,Nat.add_zero] at emission
    rw [flat] at headHigh
    have hHead : h 0=1 := by omega
    have lowOne : carry h 1=0 := by omega
    have farOne : carry h (H-1)=0 := by omega
    exact Or.inl ⟨width,flat,hHead,lowOne,farOne⟩
  · have emission := next_column_overflow_outer h H (by omega) growing
    rw [same 0 targetRoom,head] at emission
    rw [growing] at headHigh
    have hHead : h 0=11 := by omega
    have lowOne : carry h 1=1 := by omega
    exact Or.inr ⟨width,growing,hHead,lowOne⟩

/-- The full original second/third relations and bounded three-step map
are retained before the new restrictions. Both genuine h2 and h3 aliases
remain correlated with their own ordinary and reflected carries. -/
def GrowingFlatZeroReturnAt
    (h v w g : Nat → Nat) (H K : Nat) : Prop :=
  H+1=K ∧ h 0=11 ∧ carry h H=1 ∧ carry h 1=1 ∧
  (∀ j, j<K → (iterPairs h H 3).2 j=g j) ∧
  h 1=7 ∧ carry h 2=0 ∧
  SecondProfiles (h 1) (v 1) (w 1) (g 0) (g 1)
    (carry h (H-1)) (carry v (H-1)) (carry w (H-1)) ∧
  v 1=9 ∧ w 1=9 ∧ g 1=9 ∧ carry h (H-1)=0 ∧
  ThirdRelations (h 2) (v 2) (w 2) (g 2)
    (carry h (H-2)) (carry v (H-2))
    (carry w (H-2)) (carry h (H-3)) ∧
  v 2≤17 ∧ w 2≤15 ∧ g 2≤11 ∧ SourceThirdCases (h 2) ∧
  v 2=15 ∧ v 3=9 ∧ carry v 4=1 ∧
  ((h 2=8 ∧ carry h 3=0 ∧ carry h (H-2)=0) ∨
   (h 2=17 ∧ carry h 3=1 ∧ carry h (H-2)=1)) ∧
  ((h 3=1 ∧ carry h 4=0 ∧ carry h (H-3)=0) ∨
   (h 3=10 ∧ carry h 4=1 ∧ carry h (H-3)=1))

/-- Only this genuine growth100 segment is supplied to the accepted
original theorem. The terminal g is the SAME actual t-2 row. -/
theorem same_actual_growing_flat_zero_return
    (t H K : Nat) (h v w g : Nat → Nat)
    (time : 110≤t) (room : 6≤K)
    (hCanonical : Canonical (orbit 196 (t-5)) h H)
    (gCanonical : Canonical (orbit 196 (t-2)) g K)
    (hv : SameIncomingDigits h v H K)
    (vw : SameIncomingDigits v w K K)
    (vFlat : carry (columnSum v K) K=0)
    (wFlat : carry (columnSum w K) K=0)
    (width : H+1=K)
    (hGrowing : carry (columnSum h H) H=1)
    (hHead : columnSum h H 0=11)
    (gHead : columnSum g K 0=11)
    (ports : FlatFiveNineTenNineAt (columnSum v K) K) :
    FlatFiveNineTenNineAt (columnSum v K) K ∧
    GrowingFlatZeroReturnAt
      (columnSum h H) (columnSum v K) (columnSum w K) (columnSum g K) H K := by
  subst K
  let q := columnSum h H
  let rawV := nextColumns q H
  let rawW := nextColumns rawV (H+1)
  have hAdmissible := canonical_admissible (orbit 196 (t-5)) h H hCanonical
  have hRoom : 5≤H := by omega
  have vMap : ∀ j, j<H+1 → rawV j=columnSum v (H+1) j :=
    fun j hj => hv.columns j hj
  have vCarry : ∀ j, j≤H+1 →
      carry rawV j=carry (columnSum v (H+1)) j :=
    carry_congr_upto rawV (columnSum v (H+1)) (H+1) vMap
  have rawVFlat : carry rawV (H+1)=0 :=
    (vCarry (H+1) (by omega)).trans vFlat
  have wMap : ∀ j, j<H+1 → rawW j=columnSum w (H+1) j := by
    intro j hj
    exact (flat_columns_congr rawV (columnSum v (H+1)) (H+1)
      vMap rawVFlat vFlat j hj).trans (vw.columns j hj)
  have wCarry : ∀ j, j≤H+1 →
      carry rawW j=carry (columnSum w (H+1)) j :=
    carry_congr_upto rawW (columnSum w (H+1)) (H+1) wMap
  have rawWFlat : carry rawW (H+1)=0 :=
    (wCarry (H+1) (by omega)).trans wFlat
  have sourceAt : Canonical (orbit 196 (t+1-6)) h H := by
    simpa only [show t+1-6=t-5 by omega] using hCanonical
  have targetAt : Canonical (orbit 196 (t+1-3)) g (H+1) := by
    simpa only [show t+1-3=t-2 by omega] using gCanonical
  have supplied := actual196100_eleven_third_restrictions
    (t+1) H (H+1) h g (by omega) sourceAt targetAt
    (by omega) hHead hGrowing rawVFlat rawWFlat gHead
  rcases supplied with
    ⟨_sameWidth,wholeMap,sourceSecond,seconds,vSecond,wSecond,gSecond,
      farOne,thirds,vBound,wBound,gBound,sourceCases⟩
  have v1 := vMap 1 (by omega)
  have w1 := wMap 1 (by omega)
  have v2 := vMap 2 (by omega)
  have w2 := wMap 2 (by omega)
  have vFarOne := vCarry (H-1) (by omega)
  have wFarOne := wCarry (H-1) (by omega)
  have vFarTwo := vCarry (H-2) (by omega)
  have wFarTwo := wCarry (H-2) (by omega)
  rw [v1,w1,vFarOne,wFarOne] at seconds
  rw [v1] at vSecond
  rw [w1] at wSecond
  rw [v2,w2,vFarTwo,wFarTwo] at thirds
  rw [v2] at vBound
  rw [w2] at wBound
  have lowOne : carry q 1=1 := by
    change (columnSum h H 0+0)/10=1
    rw [hHead]
  have lowTwo : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [sourceSecond,lowOne]
  obtain ⟨_vHead,_vLowOne,_vFarOne,_vFarTwo,_vLowThree,_vFarFour,vCases⟩ :=
    ports
  have vThird : columnSum v (H+1) 2=15 := by
    rcases vCases with small | large
    · exact small.2.2.1
    · have bad := large.1
      omega
  have fourthCases :
      (columnSum v (H+1) 3=4 ∧ carry (columnSum v (H+1)) 4=0) ∨
      (columnSum v (H+1) 3=9 ∧ carry (columnSum v (H+1)) 4=1) := by
    rcases vCases with small | large
    · exact small.2.2.2.2
    · have bad := large.1
      omega
  have relations := thirds
  rcases relations with
    ⟨sourceBound,backTwoBit,_vBackBit,_wBackBit,backThreeBit,
      backTwoEq,thirdEq,_vOuter,_wEq,_wOuter,_gEq⟩
  rw [vThird] at thirdEq
  have thirdStep := (folded_carry_transition q H 2 (by omega)
    hAdmissible.2.2.2.1).1
  rw [lowTwo,Nat.add_zero] at thirdStep
  have thirdCases :
      (q 2=8 ∧ carry q 3=0 ∧ carry q (H-2)=0) ∨
      (q 2=17 ∧ carry q 3=1 ∧ carry q (H-2)=1) := by omega
  have fourthEmission := folded_emission_overflow q H 3 (by omega) hGrowing
  rw [extended,if_pos (by omega : H-3<H),output] at fourthEmission
  have mirror := hAdmissible.2.2.2.1 2 (by omega)
  rw [show H-1-2=H-3 by omega] at mirror
  rw [← mirror,hv.columns 3 (by omega)] at fourthEmission
  have fourthStep := folded_carry_transition q H 3 (by omega)
    hAdmissible.2.2.2.1
  rw [show H-1-3=H-4 by omega] at fourthStep
  have fourthBound := hAdmissible.2.2.1 3 (by omega)
  have nextBackBit := carry_bounded q H hAdmissible.2.2.1 (H-4) (by omega)
  have vFourth : columnSum v (H+1) 3=9 := by
    rcases fourthCases with small | large
    · rcases thirdCases with low | high
      · rcases low with ⟨q2,low3,back2⟩
        rw [q2,low3,small.1] at fourthEmission
        omega
      · rcases high with ⟨q2,low3,back2⟩
        rw [q2,low3,small.1] at fourthEmission
        omega
    · exact large.1
  have vLowFour : carry (columnSum v (H+1)) 4=1 := by
    rcases fourthCases with small | large
    · omega
    · exact large.2
  have actualFourth :
      (q 3=1 ∧ carry q 4=0 ∧ carry q (H-3)=0) ∨
      (q 3=10 ∧ carry q 4=1 ∧ carry q (H-3)=1) := by
    rw [vFourth] at fourthEmission
    rcases thirdCases with low | high
    · rcases low with ⟨q2,low3,back2⟩
      rw [q2,low3] at fourthEmission
      rw [low3] at fourthStep
      omega
    · rcases high with ⟨q2,low3,back2⟩
      rw [q2,low3] at fourthEmission
      rw [low3] at fourthStep
      omega
  refine ⟨ports,?_⟩
  exact ⟨rfl,hHead,hGrowing,lowOne,wholeMap,sourceSecond,lowTwo,
    seconds,vSecond,wSecond,gSecond,farOne,thirds,vBound,wBound,gBound,
    sourceCases,vThird,vFourth,vLowFour,thirdCases,actualFourth⟩

/-- This predecessor is an actual row at t-5, not a replacement word.
The flat-head1 alternative is not excluded. -/
def ActualFlatZeroPredecessorAt
    (t K : Nat) (v w g : Nat → Nat) : Prop :=
  ∃ (h : Nat → Nat) (H : Nat),
    Canonical (orbit 196 (t-5)) h H ∧
    SameIncomingDigits h v H K ∧ 5≤H ∧
    ((H=K ∧ carry (columnSum h H) H=0 ∧
        columnSum h H 0=1 ∧ carry (columnSum h H) 1=0 ∧
        carry (columnSum h H) (H-1)=0) ∨
     GrowingFlatZeroReturnAt
       (columnSum h H) (columnSum v K) (columnSum w K) (columnSum g K) H K)

/-- The original canonical predecessor exists internally. Both width
modes are read from its original SameIncomingDigits record. -/
theorem actual_flat_zero_predecessor
    (t K : Nat) (v w g : Nat → Nat)
    (time : 110≤t) (room : 6≤K)
    (vCanonical : Canonical (orbit 196 (t-4)) v K)
    (gCanonical : Canonical (orbit 196 (t-2)) g K)
    (vw : SameIncomingDigits v w K K)
    (vFlat : carry (columnSum v K) K=0)
    (wFlat : carry (columnSum w K) K=0)
    (gHead : columnSum g K 0=11)
    (ports : FlatFiveNineTenNineAt (columnSum v K) K) :
    FlatFiveNineTenNineAt (columnSum v K) K ∧
    ActualFlatZeroPredecessorAt t K v w g := by
  obtain ⟨h,H,hCanonical⟩ := canonical_exists (orbit 196 (t-5))
    (orbit_positive 196 (by decide) (t-5))
  have stepEquation : step (orbit 196 (t-5))=orbit 196 (t-4) := by
    calc
      step (orbit 196 (t-5))=orbit 196 (t-5+1) := rfl
      _=orbit 196 (t-4) := by rw [show t-5+1=t-4 by omega]
  have hv := canonical_step_digits
    (orbit 196 (t-5)) (orbit 196 (t-4)) H K h v
    hCanonical vCanonical stepEquation
  have modes :
      (H=K ∧ carry (columnSum h H) H=0) ∨
      (H+1=K ∧ carry (columnSum h H) H=1) := by
    rcases hv.digits with ⟨flat,width,_digits⟩ | ⟨growing,width,_digits⟩
    · exact Or.inl ⟨width.symm,flat⟩
    · exact Or.inr ⟨width.symm,growing⟩
  have hRoom : 5≤H := by
    rcases modes with ⟨width,_flat⟩ | ⟨width,_growing⟩ <;> omega
  have headModes := head_two_predecessor
    (columnSum h H) (columnSum v K) H K
    (canonical_admissible (orbit 196 (t-5)) h H hCanonical)
    (by omega) hv.columns (by omega) ports.1 modes
  refine ⟨ports,h,H,hCanonical,hv,hRoom,?_⟩
  rcases headModes with flat | growing
  · exact Or.inl flat
  · rcases growing with ⟨width,hGrowing,hHead,_lowOne⟩
    exact Or.inr (same_actual_growing_flat_zero_return
      t H K h v w g time room hCanonical gCanonical hv vw
      vFlat wFlat width hGrowing hHead gHead ports).2

/-- The old actual v tuple remains intact. Only its flat alternative is
enriched; the sigma1 growing alternative and every tau/upsilon alias are
copied literally from the existing supplied-record result. -/
def ActualEarlierFlatReturnAt
    (t W : Nat) (w g : Nat → Nat) : Prop :=
  ActualEarlierFiveNineTenNineAt t W w ∧
  Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
  ∃ (v : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-4)) v K ∧
    SameIncomingDigits v w K W ∧ 5≤K ∧
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum v K) 3) ∧
    ((K=W ∧ carry (columnSum v K) K=0 ∧
        FlatFiveNineTenNineAt (columnSum v K) K ∧
        ActualFlatZeroPredecessorAt t K v w g) ∨
     (K+1=W ∧ carry (columnSum v K) K=1 ∧
        GrowingFiveNineTenNineAt (columnSum v K) K ∧
        SevenImageOfGrowingZeroAt t K v ∧
        1≤carry (columnSum v K) (K-1)+
          carry (columnSum v K) (K-2) ∧
        carry (columnSum v K) (K-1)=1))

/-- This refines the supplied actual history. No return selector, first
occurrence, K3 hypothesis or extra full-word guard is introduced. -/
theorem same_supplied_flat_zero_return
    (t W : Nat) (w g : Nat → Nat)
    (time : 110≤t) (room : 6≤W)
    (wFlat : carry (columnSum w W) W=0)
    (gCanonical : Canonical (orbit 196 (t-2)) g W)
    (gHead : columnSum g W 0=11)
    (held : ActualEarlierFiveNineTenNineAt t W w) :
    ActualEarlierFlatReturnAt t W w g := by
  obtain ⟨whole,known,v,K,vCanonical,vw,sourceRoom,vKnown,modes⟩ :=
    same_supplied_zero_earlier_sigma_one t W w time held
  refine ⟨whole,known,v,K,vCanonical,vw,sourceRoom,vKnown,?_⟩
  rcases modes with flat | growing
  · rcases flat with ⟨width,vFlat,ports⟩
    have gCanonicalK : Canonical (orbit 196 (t-2)) g K := by
      simpa only [width] using gCanonical
    have gHeadK : columnSum g K 0=11 := by
      simpa only [width] using gHead
    have wFlatK : carry (columnSum w K) K=0 := by
      simpa only [width] using wFlat
    have vwK : SameIncomingDigits v w K K := by
      simpa only [width] using vw
    have before := actual_flat_zero_predecessor t K v w g
      time (by omega) vCanonical gCanonicalK vwK
      vFlat wFlatK gHeadK ports
    exact Or.inl ⟨width,vFlat,ports,before.2⟩
  · exact Or.inr growing

/-- All original17 inputs and every existing same-witness field remain.
The new actual history is supplied only inside the old zero-third arm. -/
theorem same_supplied_k2_1191_zero_flat_return
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u, u≤t → ¬ Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (flat : carry (columnSum d L) L=0)
    (low : ∀ i, i<L → columnSum d L i≤9)
    (incoming : Canonical (orbit 196 (t-2)) g W)
    (growing : carry (columnSum g W) W=1)
    (later : ∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (profile : IncomingEntryProfiledRun t L 2 W d e g)
    (prefix1191 : columnSum g W 0=11 ∧ columnSum g W 1=9 ∧
      columnSum g W 2=1) :
    IncomingEntryProfiledRun t L 2 W d e g ∧
    6≤W ∧ W+1=L ∧ SourceGuard (columnSum g W) W ∧
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (t-3)) w W ∧
      SameIncomingDigits w g W W ∧ carry (columnSum w W) W=0 ∧
      Predecessor1191Ports (columnSum w W) W ∧
      (∀ i, 3≤i → i<W →
        AlternatingBefore (columnSum g W) i →
        columnSum g W i≠(if i%2=0 then 1 else 8) →
        DeviationPorts (columnSum w W) (columnSum g W) W i) ∧
      (columnSum g W 3=0 →
        columnSum w W 1=9 ∧ columnSum w W 3=9 ∧
        carry (columnSum w W) 4=1 ∧
        carry (columnSum w W) (W-4)=1 ∧
        carry (columnSum w W) (W-3)=1) ∧
      (∀ c, W=2*c →
        (∀ j, 2≤j → 2*j<W →
          columnSum g W j=(if j%2=0 then 1 else 8)) →
        EvenCenterPorts (columnSum w W) (columnSum g W) W c ∧
        columnSum e L c=2 ∧ columnSum d L c=6) ∧
      (columnSum g W 3=0 → ActualEarlierFiveNineTenNineAt t W w) ∧
      (columnSum g W 3=0 → ActualEarlierFlatReturnAt t W w g) := by
  obtain ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier⟩ :=
    same_supplied_k2_1191_zero_earlier
      t L d time canonical minimal palindrome W e g flat low incoming
      growing later profile prefix1191
  refine ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,?_⟩
  intro atZero
  exact same_supplied_flat_zero_return t W w g time wide preFlat
    incoming prefix1191.1 (earlier atZero)

#print axioms retained_flat_source_prefixes
#print axioms same_actual_growing_flat_zero_return
#print axioms actual_flat_zero_predecessor
#print axioms same_supplied_flat_zero_return
#print axioms same_supplied_k2_1191_zero_flat_return

end Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
