import P196.Direct196Nongrowth.TwoEntry1191ZeroFlatReturn

/-!
SOURCE_ONLY_UNCOMPILED.
The genuine predecessor at t-6 excludes the flat-head1/v-second9 mode:
the retained flat cells force h=[1,4,17,...], while its real incoming
growth cell bounds h2 by13. No fixed prefix membership is evaluated here.
The flat-head1/v-second14 and growing-head11/v-fourth9 alternatives remain.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Direct196History100 Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroGrowingImage
open Direct196Nongrowth.TwoEntry1191ZeroPairExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open SevenColumn.Certificate SevenColumnProjection Agent124.CodeCert Agent124.Forward

set_option autoImplicit false
set_option Elab.async false

/-- The actual flat ports, including the outgoing coefficient9 alias,
force the prefix1/4/17. They do not by themselves deny its realization. -/
private theorem flat_one_to_nine_fifteen
    (q v : Nat → Nat) (K : Nat)
    (admissible : Admissible K q) (room : 3≤K)
    (flat : carry q K=0) (head : q 0=1)
    (farOne : carry q (K-1)=0)
    (same : ∀ j, j<K → nextColumns q K j=v j)
    (second : v 1=9) (third : v 2=15) :
    q 1=4 ∧ q 2=17 := by
  have lowOne : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [head]
  have secondRow := folded_emission_no_overflow q K 1 (by omega)
    admissible.2.2.2.1 flat
  have secondStep := folded_carry_transition q K 1 (by omega)
    admissible.2.2.2.1
  rw [same 1 (by omega),second,show K-1-1=K-2 by omega,
    lowOne,Nat.add_zero] at secondRow
  rw [show K-1-1=K-2 by omega,lowOne,Nat.add_zero,farOne] at secondStep
  have secondBound := admissible.2.2.1 1 (by omega)
  have farTwoBit := carry_bounded q K admissible.2.2.1 (K-2) (by omega)
  have qSecond : q 1=4 := by omega
  have lowTwo : carry q 2=0 := by omega
  have farTwo : carry q (K-2)=1 := by omega
  have thirdRow := folded_emission_no_overflow q K 2 (by omega)
    admissible.2.2.2.1 flat
  have thirdStep := folded_carry_transition q K 2 (by omega)
    admissible.2.2.2.1
  rw [same 2 (by omega),third,show K-1-2=K-3 by omega,
    lowTwo,Nat.add_zero] at thirdRow
  rw [show K-1-2=K-3 by omega,lowTwo,Nat.add_zero,farTwo] at thirdStep
  have thirdBound := admissible.2.2.1 2 (by omega)
  have farThreeBit := carry_bounded q K admissible.2.2.1 (K-3) (by omega)
  have qThird : q 2=17 := by omega
  exact ⟨qSecond,qThird⟩

/-- A canonical image with folded prefix1/4 has third coefficient at most13.
The original SameIncomingDigits record supplies its only two width modes.
The target has its own complete canonical digits and true center. -/
theorem canonical_one_four_third_bound
    (n N J H : Nat) (p h : Nat → Nat)
    (before : Canonical n p J) (after : Canonical N h H)
    (stepEquation : step n=N) (room : 4≤H)
    (head : columnSum h H 0=1) (second : columnSum h H 1=4) :
    SameIncomingDigits p h J H ∧ H=J+1 ∧
    carry (columnSum p J) J=1 ∧ columnSum p J 0=10 ∧
    columnSum h H 2≤13 := by
  have edge := canonical_step_digits n N J H p h before after stepEquation
  let q := columnSum p J
  have admissible : Admissible J q := canonical_admissible n p J before
  have sourcePositive := admissible.1
  have positive := admissible.2.1
  have headBound := admissible.2.2.1 0 (by omega)
  have lowOneBit := carry_bounded q J admissible.2.2.1 1 (by omega)
  have farOneBit := carry_bounded q J admissible.2.2.1 (J-1) (by omega)
  rcases edge.digits with ⟨flat,width,_digits⟩ | ⟨growing,width,_digits⟩
  · have headRow := folded_emission_no_overflow q J 0 (by omega)
      admissible.2.2.2.1 flat
    have headHigh := (folded_carry_transition q J 0 (by omega)
      admissible.2.2.2.1).2
    have zero : carry q 0=0 := rfl
    rw [edge.columns 0 (by omega),head,Nat.sub_zero,zero,Nat.add_zero]
      at headRow
    rw [Nat.sub_zero,flat] at headHigh
    exfalso
    omega
  · have sourceRoom : 3≤J := by omega
    have headRow := next_column_overflow_outer q J (by omega) growing
    rw [edge.columns 0 (by omega),head] at headRow
    have qHead : q 0=10 := by omega
    have lowOne : carry q 1=1 := by omega
    have emit (j : Nat) (positiveJ : 0<j) (hj : j<J) :
        columnSum h H j=(q j+carry q j)%10+
          (q (j-1)+carry q (J-j))%10 := by
      have emission := folded_emission_overflow q J j hj growing
      rw [extended,if_pos (by omega : J-j<J),output] at emission
      have mirror := admissible.2.2.2.1 (j-1) (by omega)
      rw [show J-1-(j-1)=J-j by omega] at mirror
      rw [← mirror,edge.columns j (by omega)] at emission
      exact emission
    have secondRow := emit 1 (by decide) (by omega)
    change columnSum h H 1=(q 1+carry q 1)%10+
      (q 0+carry q (J-1))%10 at secondRow
    rw [second,lowOne,qHead] at secondRow
    have secondBound := admissible.2.2.1 1 (by omega)
    have farTwoBit := carry_bounded q J admissible.2.2.1 (J-2) (by omega)
    have delayBound : (q 1+carry q (J-2))%10≤4 := by omega
    have thirdRow := emit 2 (by decide) (by omega)
    change columnSum h H 2=(q 2+carry q 2)%10+
      (q 1+carry q (J-2))%10 at thirdRow
    have digitBound := Nat.mod_lt (q 2+carry q 2) (by decide : 0<10)
    have thirdBound : columnSum h H 2≤13 := by omega
    exact ⟨edge,width,growing,qHead,thirdBound⟩

/-- The actual t-6 predecessor is constructed internally. The head1 row
cannot supply the v-second9 alternative under the original actual clock. -/
theorem actual_flat_head_one_not_nine
    (t K : Nat) (h v : Nat → Nat)
    (time : 110≤t) (room : 5≤K)
    (hCanonical : Canonical (orbit 196 (t-5)) h K)
    (hv : SameIncomingDigits h v K K)
    (flat : carry (columnSum h K) K=0)
    (head : columnSum h K 0=1)
    (farOne : carry (columnSum h K) (K-1)=0)
    (ports : FlatFiveNineTenNineAt (columnSum v K) K) :
    FlatFiveNineTenNineAt (columnSum v K) K ∧ columnSum v K 1≠9 := by
  refine ⟨ports,?_⟩
  intro vSecond
  have vThird : columnSum v K 2=15 := by
    rcases ports.2.2.2.2.2.2 with small | large
    · exact small.2.2.1
    · have bad := large.1
      omega
  have previous := flat_one_to_nine_fifteen
    (columnSum h K) (columnSum v K) K
    (canonical_admissible (orbit 196 (t-5)) h K hCanonical)
    (by omega) flat head farOne hv.columns vSecond vThird
  obtain ⟨p,J,pCanonical⟩ := canonical_exists (orbit 196 (t-6))
    (orbit_positive 196 (by decide) (t-6))
  have stepEquation : step (orbit 196 (t-6))=orbit 196 (t-5) := by
    calc
      step (orbit 196 (t-6))=orbit 196 (t-6+1) := rfl
      _=orbit 196 (t-5) := by rw [show t-6+1=t-5 by omega]
  have impossible := canonical_one_four_third_bound
    (orbit 196 (t-6)) (orbit 196 (t-5)) J K p h
    pCanonical hCanonical stepEquation (by omega) head previous.1
  have bound := impossible.2.2.2.2
  have third := previous.2
  omega

/-- The old actual predecessor record remains first. The new conclusion
removes only the fourth4 alternative from the entire flat-v arm. -/
theorem same_actual_flat_zero_not_four
    (t K : Nat) (v w g : Nat → Nat)
    (time : 110≤t)
    (ports : FlatFiveNineTenNineAt (columnSum v K) K)
    (held : ActualFlatZeroPredecessorAt t K v w g) :
    FlatFiveNineTenNineAt (columnSum v K) K ∧
    ActualFlatZeroPredecessorAt t K v w g ∧
    ((columnSum v K 1=9 ∧ columnSum v K 2=15 ∧
        columnSum v K 3=9 ∧ carry (columnSum v K) 4=1) ∨
     (columnSum v K 1=14 ∧ columnSum v K 2=14 ∧
        columnSum v K 3=14 ∧ carry (columnSum v K) 4=1)) := by
  obtain ⟨h,H,hCanonical,hv,hRoom,modes⟩ := held
  refine ⟨ports,held,?_⟩
  rcases modes with flat | growing
  · rcases flat with ⟨width,hFlat,hHead,_lowOne,farOne⟩
    have hCanonicalK : Canonical (orbit 196 (t-5)) h K := by
      simpa only [width] using hCanonical
    have hvK : SameIncomingDigits h v K K := by
      simpa only [width] using hv
    have hFlatK : carry (columnSum h K) K=0 := by
      simpa only [width] using hFlat
    have hHeadK : columnSum h K 0=1 := by
      simpa only [width] using hHead
    have farOneK : carry (columnSum h K) (K-1)=0 := by
      simpa only [width] using farOne
    have notNine := (actual_flat_head_one_not_nine t K h v
      time (by omega) hCanonicalK hvK hFlatK hHeadK farOneK ports).2
    rcases ports.2.2.2.2.2.2 with small | large
    · exact False.elim (notNine small.1)
    · exact Or.inr ⟨large.1,large.2.2.1,large.2.2.2.2.1,large.2.2.2.2.2⟩
  · rcases growing with
      ⟨_width,_head,_grow,_lowOne,_allColumns,_second,_lowTwo,
        _seconds,vSecond,_wSecond,_gSecond,_farOne,_thirds,
        _vBound,_wBound,_gBound,_sourceCases,vThird,vFourth,vLowFour,
        _sourceThird,_sourceFourth⟩
    exact Or.inl ⟨vSecond,vThird,vFourth,vLowFour⟩

/-- The same predecessor witness now has correlated residual modes.
The whole old record remains first; the head1 alternative keeps v-second14,
while the head11 alternative retains its complete original return record. -/
def FlatZeroResolvedAt
    (t K : Nat) (v w g : Nat → Nat) : Prop :=
  ActualFlatZeroPredecessorAt t K v w g ∧
  ∃ (h : Nat → Nat) (H : Nat),
    Canonical (orbit 196 (t-5)) h H ∧
    SameIncomingDigits h v H K ∧ 5≤H ∧
    ((H=K ∧ carry (columnSum h H) H=0 ∧
        columnSum h H 0=1 ∧ carry (columnSum h H) 1=0 ∧
        carry (columnSum h H) (H-1)=0 ∧
        columnSum v K 1=14 ∧ columnSum v K 2=14 ∧
        columnSum v K 3=14 ∧ carry (columnSum v K) 4=1) ∨
     GrowingFlatZeroReturnAt
       (columnSum h H) (columnSum v K) (columnSum w K) (columnSum g K) H K)

/-- The refinement chooses the h already supplied by held, and keeps its
complete canonical/digit record before using the nonimage contradiction. -/
theorem same_actual_flat_zero_resolved
    (t K : Nat) (v w g : Nat → Nat)
    (time : 110≤t)
    (ports : FlatFiveNineTenNineAt (columnSum v K) K)
    (held : ActualFlatZeroPredecessorAt t K v w g) :
    FlatFiveNineTenNineAt (columnSum v K) K ∧
    FlatZeroResolvedAt t K v w g := by
  obtain ⟨h,H,hCanonical,hv,hRoom,modes⟩ := held
  refine ⟨ports,held,h,H,hCanonical,hv,hRoom,?_⟩
  rcases modes with flat | growing
  · rcases flat with ⟨width,hFlat,hHead,lowOne,farOne⟩
    subst H
    have notNine := (actual_flat_head_one_not_nine t K h v
      time hRoom hCanonical hv hFlat hHead farOne ports).2
    rcases ports.2.2.2.2.2.2 with small | large
    · exact False.elim (notNine small.1)
    · exact Or.inl ⟨rfl,hFlat,hHead,lowOne,farOne,
        large.1,large.2.2.1,large.2.2.2.2.1,large.2.2.2.2.2⟩
  · exact Or.inr growing

/-- Whole original flat/growing-v history first. The growing-v sigma1
alternative is unchanged; only the supplied flat-v predecessor is refined. -/
def ActualEarlierFlatNoFourAt
    (t W : Nat) (w g : Nat → Nat) : Prop :=
  ActualEarlierFlatReturnAt t W w g ∧
  Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
  ∃ (v : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-4)) v K ∧
    SameIncomingDigits v w K W ∧ 5≤K ∧
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum v K) 3) ∧
    ((K=W ∧ carry (columnSum v K) K=0 ∧
        FlatFiveNineTenNineAt (columnSum v K) K ∧
        FlatZeroResolvedAt t K v w g) ∨
     (K+1=W ∧ carry (columnSum v K) K=1 ∧
        GrowingFiveNineTenNineAt (columnSum v K) K ∧
        SevenImageOfGrowingZeroAt t K v ∧
        1≤carry (columnSum v K) (K-1)+
          carry (columnSum v K) (K-2) ∧
        carry (columnSum v K) (K-1)=1))

theorem same_supplied_flat_zero_resolved
    (t W : Nat) (w g : Nat → Nat)
    (time : 110≤t) (held : ActualEarlierFlatReturnAt t W w g) :
    ActualEarlierFlatNoFourAt t W w g := by
  obtain ⟨_earlier,known,v,K,vCanonical,vw,sourceRoom,vKnown,modes⟩ := held
  refine ⟨held,known,v,K,vCanonical,vw,sourceRoom,vKnown,?_⟩
  rcases modes with flat | growing
  · rcases flat with ⟨width,vFlat,ports,previous⟩
    have refined := same_actual_flat_zero_resolved t K v w g time ports previous
    exact Or.inl ⟨width,vFlat,ports,refined.2⟩
  · exact Or.inr growing

/-- Every original17 binder and every old same-witness conclusion is
retained before the new zero-arm consequence. No incoming-image assumption
is added: the actual t-6 predecessor was constructed internally. -/
theorem same_supplied_k2_1191_zero_flat_without_four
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
      (columnSum g W 3=0 → ActualEarlierFlatNoFourAt t W w g) := by
  obtain ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn⟩ :=
    same_supplied_k2_1191_zero_flat_return
      t L d time canonical minimal palindrome W e g flat low incoming
      growing later profile prefix1191
  refine ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,?_⟩
  intro atZero
  exact same_supplied_flat_zero_resolved t W w g time (flatReturn atZero)

#print axioms canonical_one_four_third_bound
#print axioms actual_flat_head_one_not_nine
#print axioms same_actual_flat_zero_not_four
#print axioms same_actual_flat_zero_resolved
#print axioms same_supplied_flat_zero_resolved
#print axioms same_supplied_k2_1191_zero_flat_without_four

end Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
