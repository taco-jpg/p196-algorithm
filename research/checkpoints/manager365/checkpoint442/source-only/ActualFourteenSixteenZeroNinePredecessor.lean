import P196.Direct196Nongrowth.ActualFourteenSixteenZeroFlatExcluded

/-!
SOURCE_ONLY_UNCOMPILED. SAME actual growing9/9/12 arm only.
Its own incoming growing18 mode is rejected by the genuine second delay
and third12. Both flat4/9/16 and flat4/14/15 remain with full fourth ports.
No907a cast, recurrence, native, search, enumeration or parent replay.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenZeroNinePredecessor

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSixteenReducedModes
open Direct196Nongrowth.ActualFourteenSixteenZeroFourthHistory
open Direct196Nongrowth.ActualFourteenSixteenZeroFlatExcluded

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/- Seven literal private donors from the selected131 source. -/
private structure FlatCell
    (a lo hi loNext hiNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  emitted : out = (a+lo)%10+(a+hiNext)%10

private theorem actual_flat_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (flat : carry q K=0) (map : nextColumns q K j=out) :
    FlatCell (q j) (carry q j) (carry q (K-j))
      (carry q (j+1)) (carry q (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have emitted := folded_emission_no_overflow q K j room
    admissible.2.2.2.1 flat
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts emitted
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,emitted⟩

private structure GrowCell
    (a lo hi delay loNext hiNext delayNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  delayed : delayNext = (a+hiNext)%10
  emitted : out = (a+lo)%10+delay

private theorem actual_grow_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (growing : carry q K=1) (map : nextColumns q K j=out) :
    GrowCell (q j) (carry q j) (carry q (K-j)) (extended q K (K-j))
      (carry q (j+1)) (carry q (K-(j+1)))
      (extended q K (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have delayed := folded_delay_update q K j room admissible.2.2.2.1
  have emitted := folded_emission_overflow q K j room growing
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts delayed
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,delayed,emitted⟩

private theorem actual_canonical_previous
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K) :
    ∃ (w : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (s-1)) w J ∧ SameIncomingDigits w v J K := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    calc
      step (orbit 196 (s-1))=orbit 196 (s-1+1) := rfl
      _=orbit 196 s := by rw [show s-1+1=s by omega]
  exact ⟨w,J,before,canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation⟩

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_wide_time_positive
    (t K : Nat) (v : Nat → Nat)
    (canonical : Canonical (orbit 196 t) v K) (room : 4≤K) :
    1≤t := by
  by_cases atSeed : t=0
  · have seedRow := canonical
    rw [atSeed] at seedRow
    change Canonical 196 v K at seedRow
    have seedWidth :=
      (SevenColumnKernel.PalindromeBridge.canonical_unique seedRow seed_canonical).1
    omega
  · omega

structure ZeroNinePreviousAt
    (t K : Nat) (g h o q : Nat → Nat) (J N : Nat) : Prop where
  retained : ZeroOlderGrowingAt t K g h o J N
  q_canonical : Canonical (orbit 196 (t-3)) q N
  q_time : 1≤t-3
  q_room : 4≤N
  q_map : SameIncomingDigits q o N N
  q_flat : carry (columnSum q N) N=0
  q_head : columnSum q N 0=4
  q_low_one : carry (columnSum q N) 1=0
  q_ref_one : carry (columnSum q N) (N-1)=1
  q_low_three : carry (columnSum q N) 3=1
  q_ref_four_bound : carry (columnSum q N) (N-4)≤1
  q_delay_one : extended (columnSum q N) N (N-1)=5
  q_delay_three : extended (columnSum q N) N (N-3)=6
  q_modes :
    (columnSum q N 1=9 ∧ columnSum q N 2=16 ∧
      carry (columnSum q N) 2=0 ∧ carry (columnSum q N) (N-2)=1 ∧
      carry (columnSum q N) (N-3)=0 ∧
      extended (columnSum q N) N (N-2)=0 ∧
      carry (columnSum q N) 4=0 ∧ columnSum q N 3≤7) ∨
    (columnSum q N 1=14 ∧ columnSum q N 2=15 ∧
      carry (columnSum q N) 2=1 ∧ carry (columnSum q N) (N-2)=1 ∧
      carry (columnSum q N) (N-3)=1 ∧
      extended (columnSum q N) N (N-2)=5 ∧
      carry (columnSum q N) 4=1 ∧
      11≤columnSum q N 3 ∧ columnSum q N 3≤17)
  q_fourth_ordinary : carry (columnSum q N) 4=(columnSum q N 3+1)/10
  q_fourth_reflected : carry (columnSum q N) (N-3)=
    (columnSum q N 3+carry (columnSum q N) (N-4))/10
  q_fourth_delay : extended (columnSum q N) N (N-4)=
    (columnSum q N 3+carry (columnSum q N) (N-4))%10
  q_carry_match : carry (columnSum q N) 4=carry (columnSum q N) (N-3)
  q_fourth_balance : columnSum o N 3+20*carry (columnSum q N) (N-3)=
    2*columnSum q N 3+1+carry (columnSum q N) (N-4)
  joint_fourth_balance :
    columnSum g K 3+9*carry (columnSum o N) (N-3)+
      20*carry (columnSum q N) (N-3)=
    2*columnSum q N 3+6+carry (columnSum q N) (N-4)
  q_delay_balance : extended (columnSum q N) N (N-4)+
      10*carry (columnSum q N) (N-3)=
    columnSum q N 3+carry (columnSum q N) (N-4)

theorem actual_zero_nine_previous
    (t K : Nat) (g h o : Nat → Nat) (J N : Nat)
    (given : ZeroOlderGrowingAt t K g h o J N) :
    ZeroOlderGrowingAt t K g h o J N ∧
    ∃ q : Nat → Nat, ZeroNinePreviousAt t K g h o q J N := by
  have older := given.1
  obtain ⟨_oWidth,_oGrow,oHead,oSecond,oThird,_oLowOne,_oLowTwo,_oLowThree,
    _oRefOne,_oRefTwo,_oDelayOne,_oDelayTwo,_oDelayThree,_hFourth,
    _oOrdinary,_oReflected,_oDelayFour,_hRefThree,_hLowFour,_hBalance,
    _hBound,_oCarryMatch,oBalance⟩ := given.2
  let O := columnSum o N
  let G := columnSum g K
  have room := older.o_room
  have thetaBound := older.o_ref_three_bound
  have gFourth := older.incoming.g_fourth
  have targetRange : 4≤O 3 ∧ O 3≤15 ∧ O 3≠9 := by
    rcases gFourth with nine | ten | eleven <;> omega
  have time := actual_wide_time_positive (t-2) N o older.o_canonical room
  obtain ⟨q,M,qCanonical,qEdge⟩ :=
    actual_canonical_previous (t-2) N o time older.o_canonical
  have clock : (t-2)-1=t-3 := by omega
  rw [clock] at qCanonical
  have qAdM : Admissible M (columnSum q M) :=
    NormalizationBridge.canonical_admissible _ _ _ qCanonical
  have flat : carry (columnSum q M) M=0 := by
    by_cases isFlat : carry (columnSum q M) M=0
    · exact isFlat
    · let R := columnSum q M
      have bound := qEdge.carry_bounds M (Nat.le_refl _)
      have growing : carry R M=1 := by omega
      have width : M+1=N := by
        simpa only [nextWidth,isFlat,if_false] using qEdge.width
      have zero := actual_grow_cell R M 0 9 qAdM (by omega) growing
        ((qEdge.columns 0 (by omega)).trans oHead)
      have one := actual_grow_cell R M 1 9 qAdM (by omega) growing
        ((qEdge.columns 1 (by omega)).trans oSecond)
      have two := actual_grow_cell R M 2 12 qAdM (by omega) growing
        ((qEdge.columns 2 (by omega)).trans oThird)
      have initial : carry R 0=0 := rfl
      have terminal : extended R M M=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,growing]
      rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,d0,e0⟩
      rcases one with ⟨a1,_l1b,_h1b,_l2,h2,c1,r1,d1,e1⟩
      rcases two with ⟨_a2,_l2b,_h2b,_l3,_h3,_c2,_r2,_d2,e2⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 d0 e0
      have first : R 0=18 ∧ carry R 1=1 ∧
          extended R M (M-1)=8+carry R (M-1) := by omega
      have secondModes :
          (carry R (M-1)=0 ∧ R 1=0 ∧ carry R 2=0 ∧
            extended R M (M-2)=carry R (M-2)) ∨
          (carry R (M-1)=1 ∧ R 1=9 ∧ carry R 2=1 ∧
            carry R (M-2)=1 ∧ extended R M (M-2)=0) := by omega
      rcases secondModes with zeroSecond | nineSecond <;> omega
  have sameWidth : M=N := by
    simpa only [nextWidth,flat,if_true] using qEdge.width
  rw [sameWidth] at qCanonical qEdge flat
  let Q := columnSum q N
  have qAd : Admissible N Q :=
    NormalizationBridge.canonical_admissible _ _ _ qCanonical
  have zero := actual_flat_cell Q N 0 9 qAd (by omega) flat
    ((qEdge.columns 0 (by omega)).trans oHead)
  have one := actual_flat_cell Q N 1 9 qAd (by omega) flat
    ((qEdge.columns 1 (by omega)).trans oSecond)
  have two := actual_flat_cell Q N 2 12 qAd (by omega) flat
    ((qEdge.columns 2 (by omega)).trans oThird)
  have three := actual_flat_cell Q N 3 (O 3) qAd (by omega) flat
    (qEdge.columns 3 (by omega))
  have initial : carry Q 0=0 := rfl
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,c1,r1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,c2,r2,e2⟩
  rcases three with ⟨a3,_l3b,_h3b,_l4,h4,c3,r3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 e0
  have first : Q 0=4 ∧ carry Q 1=0 ∧ carry Q (N-1)=1 := by omega
  have secondModes :
      (Q 1=9 ∧ carry Q 2=0 ∧ carry Q (N-2)=1) ∨
      (Q 1=14 ∧ carry Q 2=1 ∧ carry Q (N-2)=1) := by omega
  have thirdModes :
      (Q 1=9 ∧ Q 2=16 ∧ carry Q 2=0 ∧ carry Q (N-2)=1 ∧
        carry Q (N-3)=0) ∨
      (Q 1=14 ∧ Q 2=15 ∧ carry Q 2=1 ∧ carry Q (N-2)=1 ∧
        carry Q (N-3)=1) := by
    rcases secondModes with nine | fourteen <;> omega
  have lowThree : carry Q 3=1 := by
    rcases thirdModes with nine | fourteen <;> omega
  have delayZero := folded_delay_update Q N 0 (by omega) qAd.2.2.2.1
  have delayOne := folded_delay_update Q N 1 (by omega) qAd.2.2.2.1
  have delayTwo := folded_delay_update Q N 2 (by omega) qAd.2.2.2.1
  have delayThree := folded_delay_update Q N 3 (by omega) qAd.2.2.2.1
  rw [show N-1-0=N-1 by omega] at delayZero
  rw [show N-1-1=N-2 by omega] at delayOne
  rw [show N-1-2=N-3 by omega] at delayTwo
  rw [show N-1-3=N-4 by omega] at delayThree
  have firstDelay : extended Q N (N-1)=5 := by omega
  have thirdDelay : extended Q N (N-3)=6 := by
    rcases thirdModes with nine | fourteen <;> omega
  have fourthExact :
      carry Q 4=carry Q (N-3) ∧
      O 3+20*carry Q (N-3)=2*Q 3+1+carry Q (N-4) ∧
      extended Q N (N-4)+10*carry Q (N-3)=Q 3+carry Q (N-4) := by
    rcases thirdModes with nine | fourteen <;> omega
  have profiles :
      (Q 1=9 ∧ Q 2=16 ∧ carry Q 2=0 ∧ carry Q (N-2)=1 ∧
        carry Q (N-3)=0 ∧ extended Q N (N-2)=0 ∧
        carry Q 4=0 ∧ Q 3≤7) ∨
      (Q 1=14 ∧ Q 2=15 ∧ carry Q 2=1 ∧ carry Q (N-2)=1 ∧
        carry Q (N-3)=1 ∧ extended Q N (N-2)=5 ∧
        carry Q 4=1 ∧ 11≤Q 3 ∧ Q 3≤17) := by
    rcases thirdModes with nine | fourteen <;> omega
  have qTime := actual_wide_time_positive (t-3) N q qCanonical room
  refine ⟨given,q,?_⟩
  exact {
    retained := given
    q_canonical := qCanonical
    q_time := qTime
    q_room := room
    q_map := qEdge
    q_flat := flat
    q_head := first.1
    q_low_one := first.2.1
    q_ref_one := first.2.2
    q_low_three := lowThree
    q_ref_four_bound := h4
    q_delay_one := firstDelay
    q_delay_three := thirdDelay
    q_modes := profiles
    q_fourth_ordinary := by simpa only [lowThree] using c3
    q_fourth_reflected := r3
    q_fourth_delay := delayThree
    q_carry_match := fourthExact.1
    q_fourth_balance := fourthExact.2.1
    joint_fourth_balance := by omega
    q_delay_balance := fourthExact.2.2 }

theorem actual_reduced_three_nine_previous
    (s K : Nat) (v : Nat → Nat) (time : 7≤s)
    (given : FourteenSixteenReducedHistory s K v)
    (third : columnSum v K 2=3) (fourth : columnSum v K 3=9) :
    FourteenSixteenReducedHistory s K v ∧
    ∃ (w c : Nat → Nat) (J : Nat) (d e f g h o : Nat → Nat)
      (HN ON : Nat) (q : Nat → Nat),
      ZeroReducedRowsAt s K v w c J ∧
      ZeroHalfHistoryAt (s-2) J c d e f g ∧
      TenNineTwoIncomingAt (s-6) J g h HN ∧
      ZeroOlderGrowingAt (s-6) J g h o HN ON ∧
      Canonical (orbit 196 (s-8)) o ON ∧ 8≤s ∧
      ZeroNinePreviousAt (s-6) J g h o q HN ON ∧
      Canonical (orbit 196 (s-9)) q ON ∧ 10≤s := by
  obtain ⟨same,w,c,J,d,e,f,g,h,o,HN,ON,rows,half,incoming,older,
    olderCanonical,age⟩ :=
    actual_reduced_three_nine_growing_history s K v time given third fourth
  obtain ⟨sameGrowing,q,previous⟩ :=
    actual_zero_nine_previous (s-6) J g h o HN ON older
  have clock : (s-6)-3=s-9 := by omega
  have qCanonical : Canonical (orbit 196 (s-9)) q ON := by
    simpa only [clock] using previous.q_canonical
  have qAge := previous.q_time
  exact ⟨same,w,c,J,d,e,f,g,h,o,HN,ON,q,rows,half,incoming,sameGrowing,
    olderCanonical,age,previous,qCanonical,by omega⟩

end Direct196Nongrowth.ActualFourteenSixteenZeroNinePredecessor
