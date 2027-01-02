import P196.Direct196Nongrowth.TwoEntry1191ZeroFlatSeven
import P196.Direct196Overflow.ForwardPrefix

/-!
SOURCE_ONLY_UNCOMPILED.
Exactly four already derived t-6 prefixes were checked against the original
FwdW3 provider. Only10/15/10 is absent. The SAME actual predecessor therefore
cannot have both first reflected bits1. The third reflected bit is untouched.
No further prefix lookup, new occurrence premise or whole-arm exclusion.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroTenLate

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196History100 Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroGrowingImage
open Direct196Nongrowth.TwoEntry1191ZeroPairExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatSeven
open Direct196Overflow.ForwardPrefix
open SevenColumn.Certificate SevenColumnProjection Agent124.CodeCert Agent124.Forward

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

/-- The exact four original paths: codes10584,10593,10755,10764.
The original wordCode is used directly, so no decoded replacement word is
substituted for the actual three-column projection. -/
theorem original_ten_seven_prefixes :
    lookupC Agent124.FwdW3.fset (wordCode [10,6,1])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [10,6,10])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [10,15,1])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [10,15,10])=none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Whole source ports first, followed by its genuine original membership.
Only the joint first-two reflected high mode is removed. -/
def TenSevenLatePorts (q : Nat → Nat) (J : Nat) : Prop :=
  TenSevenImagePorts q J ∧
  Mem Agent124.FwdW3.fset (wordPrefix q 3) ∧
  carry q (J-1)+carry q (J-2)≤1 ∧
  ((q 1=6 ∧ q 2=1) ∨ (q 1=6 ∧ q 2=10) ∨ (q 1=15 ∧ q 2=1))

theorem same_ten_seven_late_bits
    (q : Nat → Nat) (J : Nat)
    (known : Mem Agent124.FwdW3.fset (wordPrefix q 3))
    (ports : TenSevenImagePorts q J) :
    TenSevenLatePorts q J := by
  obtain ⟨_room,_grow,head,_lowOne,second,_lowTwo,third,_lowThree,
    _fourth,_lowFour,sigmaBit,tauBit,_upsilonBit⟩ := ports
  have impossible :
      ¬ (carry q (J-1)=1 ∧ carry q (J-2)=1) := by
    intro both
    have secondFifteen : q 1=15 := by omega
    have thirdTen : q 2=10 := by omega
    have prefixValue : wordPrefix q 3=[10,15,10] := by
      change [q 0,q 1,q 2]=[10,15,10]
      rw [head,secondFifteen,thirdTen]
    unfold Mem at known
    rw [prefixValue,original_ten_seven_prefixes.2.2.2] at known
    exact Bool.false_ne_true known
  refine ⟨ports,known,?_,?_⟩ <;> omega

/-- The clock threshold comes from the unchanged original caller. The
membership applies to the SAME canonical p at t-6 and its actual widthJ. -/
theorem same_actual_ten_seven_late
    (t J : Nat) (p : Nat → Nat) (time : 110≤t)
    (canonical : Canonical (orbit 196 (t-6)) p J)
    (ports : TenSevenImagePorts (columnSum p J) J) :
    TenSevenLatePorts (columnSum p J) J := by
  have actual := late_prefix_mem (t-6) J p canonical (by omega)
  exact same_ten_seven_late_bits (columnSum p J) J actual.2 ports

/-- The old SAME h/p event is retained first. Its unique newly selected
restriction belongs to the already supplied canonical p, with no new
predecessor selection. The full growing-head11 alternative is unchanged. -/
def FlatSevenLateAt
    (t K : Nat) (v w g : Nat → Nat) : Prop :=
  FlatSevenActualAt t K v w g ∧
  ∃ (h : Nat → Nat) (H : Nat),
    Canonical (orbit 196 (t-5)) h H ∧
    SameIncomingDigits h v H K ∧ 5≤H ∧
    ((H=K ∧ OneSevenPorts (columnSum h H) H ∧
        columnSum v K 1=14 ∧ columnSum v K 2=14 ∧
        columnSum v K 3=14 ∧ carry (columnSum v K) 4=1 ∧
        ∃ (p : Nat → Nat) (J : Nat),
          Canonical (orbit 196 (t-6)) p J ∧
          SameIncomingDigits p h J H ∧ H=J+1 ∧
          TenSevenLatePorts (columnSum p J) J ∧
          OuterElevenEntry (t-2) ∧
          ActualColumns (t-5) 1=7 ∧ ActualColumns (t-4) 1=14 ∧
          ActualColumns (t-3) 1=9 ∧ ActualColumns (t-2) 1=9) ∨
     GrowingFlatZeroReturnAt
       (columnSum h H) (columnSum v K) (columnSum w K) (columnSum g K) H K)

theorem same_flat_seven_late
    (t K : Nat) (v w g : Nat → Nat) (time : 110≤t)
    (held : FlatSevenActualAt t K v w g) :
    FlatSevenLateAt t K v w g := by
  obtain ⟨_old,h,H,hCanonical,hv,hRoom,modes⟩ := held
  refine ⟨held,h,H,hCanonical,hv,hRoom,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,pPorts,entry,hSeven,vFourteen,wNine,gNine⟩ := flat
    have restricted := same_actual_ten_seven_late t J p time pCanonical pPorts
    exact Or.inl ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,restricted,entry,hSeven,vFourteen,wNine,gNine⟩
  · exact Or.inr growing

/-- Whole previous actual history first. The separate sigma1 growing-v
alternative and all original true-center/history fields remain unchanged. -/
def ActualEarlierFlatSevenLateAt
    (t W : Nat) (w g : Nat → Nat) : Prop :=
  ActualEarlierFlatSevenAt t W w g ∧
  Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
  ∃ (v : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-4)) v K ∧
    SameIncomingDigits v w K W ∧ 5≤K ∧
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum v K) 3) ∧
    ((K=W ∧ carry (columnSum v K) K=0 ∧
        FlatFiveNineTenNineAt (columnSum v K) K ∧
        FlatSevenLateAt t K v w g) ∨
     (K+1=W ∧ carry (columnSum v K) K=1 ∧
        GrowingFiveNineTenNineAt (columnSum v K) K ∧
        SevenImageOfGrowingZeroAt t K v ∧
        1≤carry (columnSum v K) (K-1)+
          carry (columnSum v K) (K-2) ∧
        carry (columnSum v K) (K-1)=1))

theorem same_supplied_flat_seven_late
    (t W : Nat) (w g : Nat → Nat) (time : 110≤t)
    (held : ActualEarlierFlatSevenAt t W w g) :
    ActualEarlierFlatSevenLateAt t W w g := by
  obtain ⟨_old,known,v,K,vCanonical,vw,vRoom,vKnown,modes⟩ := held
  refine ⟨held,known,v,K,vCanonical,vw,vRoom,vKnown,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,vFlat,ports,previous⟩ := flat
    exact Or.inl ⟨width,vFlat,ports,same_flat_seven_late t K v w g time previous⟩
  · exact Or.inr growing

theorem same_supplied_k2_1191_zero_ten_late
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
      (columnSum g W 3=0 → ActualEarlierFlatReturnAt t W w g) ∧
      (columnSum g W 3=0 → ActualEarlierFlatNoFourAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenLateAt t W w g) := by
  obtain ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven⟩ :=
    same_supplied_k2_1191_zero_flat_seven
      t L d time canonical minimal palindrome W e g flat low incoming
      growing later profile prefix1191
  refine ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven,?_⟩
  intro atZero
  exact same_supplied_flat_seven_late t W w g time (seven atZero)

#print axioms original_ten_seven_prefixes
#print axioms same_ten_seven_late_bits
#print axioms same_actual_ten_seven_late
#print axioms same_flat_seven_late
#print axioms same_supplied_flat_seven_late
#print axioms same_supplied_k2_1191_zero_ten_late

end Direct196Nongrowth.TwoEntry1191ZeroTenLate
