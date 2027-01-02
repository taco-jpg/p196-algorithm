import P196.Direct196Nongrowth.ActualFourteenSixteenZeroFourthHistory
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/-!
SOURCE_ONLY_UNCOMPILED. The actual flat5/4/11 arm from the SAME C0 history
is excluded by a finite predecessor argument and the original actual head1
tail constraint. Growing9/9/12 retains its distinct907a parameters.
No native, search, enumeration, parent replay or original17 reconstruction.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenZeroFlatExcluded

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.ActualFourteenSixteenReducedModes
open Direct196Nongrowth.ActualFourteenSixteenZeroFourthHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/- Six literal private donors from the selected d62 source. -/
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

private theorem actual_two_twelve_five_impossible
    (t K : Nat) (v : Nat → Nat)
    (canonical : Canonical (orbit 196 t) v K) (room : 4≤K)
    (head : columnSum v K 0=2) (second : columnSum v K 1=12)
    (third : columnSum v K 2=5) : False := by
  have time := actual_wide_time_positive t K v canonical room
  obtain ⟨q,J,before,edge⟩ := actual_canonical_previous t K v time canonical
  let Q := columnSum q J
  have admissible : Admissible J Q :=
    NormalizationBridge.canonical_admissible _ _ _ before
  have initial : carry Q 0=0 := rfl
  by_cases flat : carry Q J=0
  · have width : J=K := by
      simpa only [nextWidth,flat,if_true] using edge.width
    have zero := actual_flat_cell Q J 0 2 admissible (by omega) flat
      ((edge.columns 0 (by omega)).trans head)
    have one := actual_flat_cell Q J 1 12 admissible (by omega) flat
      ((edge.columns 1 (by omega)).trans second)
    have two := actual_flat_cell Q J 2 5 admissible (by omega) flat
      ((edge.columns 2 (by omega)).trans third)
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,e2⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    have first : Q 0=1 ∧ carry Q 1=0 ∧ carry Q (J-1)=0 := by omega
    have secondState : Q 1=6 ∧ carry Q 2=0 ∧ carry Q (J-2)=0 := by omega
    have thirdState : Q 2=2 := by omega
    have qTime := actual_wide_time_positive (t-1) J q before (by omega)
    have tail := P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
      (t-1) q J before first.1
    have coupled := tail.2.2.2 (by change 0<Q 1; omega)
    omega
  · have bit := edge.carry_bounds J (Nat.le_refl _)
    have growing : carry Q J=1 := by omega
    have width : J+1=K := by
      simpa only [nextWidth,flat,if_false] using edge.width
    have zero := actual_grow_cell Q J 0 2 admissible (by omega) growing
      ((edge.columns 0 (by omega)).trans head)
    have one := actual_grow_cell Q J 1 12 admissible (by omega) growing
      ((edge.columns 1 (by omega)).trans second)
    have terminal : extended Q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
    rcases one with ⟨_a1,_l1b,_h1b,_l2,_h2,_o1,_r1,_d1,e1⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
    have first : Q 0=11 ∧ extended Q J (J-1)=1+carry Q (J-1) := by omega
    omega

private theorem actual_three_twelve_four_impossible
    (t K : Nat) (v : Nat → Nat)
    (canonical : Canonical (orbit 196 t) v K) (room : 4≤K)
    (head : columnSum v K 0=3) (second : columnSum v K 1=12)
    (third : columnSum v K 2=4) : False := by
  have time := actual_wide_time_positive t K v canonical room
  obtain ⟨q,J,before,edge⟩ := actual_canonical_previous t K v time canonical
  let Q := columnSum q J
  have admissible : Admissible J Q :=
    NormalizationBridge.canonical_admissible _ _ _ before
  have initial : carry Q 0=0 := rfl
  by_cases flat : carry Q J=0
  · have width : J=K := by
      simpa only [nextWidth,flat,if_true] using edge.width
    have zero := actual_flat_cell Q J 0 3 admissible (by omega) flat
      ((edge.columns 0 (by omega)).trans head)
    have one := actual_flat_cell Q J 1 12 admissible (by omega) flat
      ((edge.columns 1 (by omega)).trans second)
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,e1⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    have first : Q 0=1 ∧ carry Q 1=0 ∧ carry Q (J-1)=1 := by omega
    have secondState : Q 1=16 := by omega
    have qTime := actual_wide_time_positive (t-1) J q before (by omega)
    have tail := P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
      (t-1) q J before first.1
    have cap := tail.1
    omega
  · have bit := edge.carry_bounds J (Nat.le_refl _)
    have growing : carry Q J=1 := by omega
    have width : J+1=K := by
      simpa only [nextWidth,flat,if_false] using edge.width
    have zero := actual_grow_cell Q J 0 3 admissible (by omega) growing
      ((edge.columns 0 (by omega)).trans head)
    have one := actual_grow_cell Q J 1 12 admissible (by omega) growing
      ((edge.columns 1 (by omega)).trans second)
    have two := actual_grow_cell Q J 2 4 admissible (by omega) growing
      ((edge.columns 2 (by omega)).trans third)
    have terminal : extended Q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
    rcases two with ⟨_a2,_l2b,_h2b,_l3,_h3,_o2,_r2,_d2,e2⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
    have first : Q 0=12 ∧ carry Q 1=1 ∧
        extended Q J (J-1)=2+carry Q (J-1) := by omega
    have secondState : Q 1=18 ∧ carry Q (J-1)=1 ∧
        extended Q J (J-2)=8+carry Q (J-2) := by omega
    omega

private theorem actual_fourteen_nine_one_impossible
    (t K : Nat) (v : Nat → Nat)
    (canonical : Canonical (orbit 196 t) v K) (room : 4≤K)
    (head : columnSum v K 0=14) (second : columnSum v K 1=9)
    (third : columnSum v K 2=1) : False := by
  have time := actual_wide_time_positive t K v canonical room
  obtain ⟨y,yCanonical,yEdge,yFlat,yHead,yLowOne,yRefOne,yLowTwo,ySecondEq⟩ :=
    actual_even_half_predecessor t K 7 9 v time canonical (by omega)
      head second (Or.inr (Or.inl rfl)) (by intro impossible; omega)
  let Y := columnSum y K
  have yAd : Admissible K Y :=
    NormalizationBridge.canonical_admissible _ _ _ yCanonical
  have yRefTwoBound := yEdge.carry_bounds (K-2) (by omega)
  have ySecond : Y 1=4 ∧ carry Y (K-2)=1 := by omega
  have yTwo := actual_flat_cell Y K 2 1 yAd (by omega) yFlat
    ((yEdge.columns 2 (by omega)).trans third)
  rcases yTwo with ⟨ya,_yl,_yh,_yln,yrn,yo,yr,ye⟩
  have yThird : Y 2=10 ∧ carry Y 3=1 ∧ carry Y (K-3)=1 := by omega
  have yTime := actual_wide_time_positive (t-1) K y yCanonical room
  obtain ⟨z,J,zCanonical,zEdge⟩ :=
    actual_canonical_previous (t-1) K y yTime yCanonical
  have stepEquation :
      step (orbit 196 ((t-1)-1))=orbit 196 (t-1) := by
    calc
      step (orbit 196 ((t-1)-1))=orbit 196 ((t-1)-1+1) := rfl
      _=orbit 196 (t-1) := by rw [show (t-1)-1+1=t-1 by omega]
  obtain ⟨sameEdge,modes⟩ := canonical_seven_image
    (orbit 196 ((t-1)-1)) (orbit 196 (t-1)) J K z y
      zCanonical yCanonical stepEquation yHead
  let Z := columnSum z J
  have zAd : Admissible J Z :=
    NormalizationBridge.canonical_admissible _ _ _ zCanonical
  rcases modes with ⟨width,flat,zHead,zRefOne,_units,_leading⟩ |
    ⟨width,growing,zHead,_units,_leading⟩
  · have zLowOne : carry Z 1=0 := by
      change (Z 0+0)/10=0
      rw [zHead]
      decide
    have one := actual_flat_cell Z J 1 4 zAd (by omega) flat
      ((sameEdge.columns 1 (by omega)).trans ySecond.1)
    have two := actual_flat_cell Z J 2 10 zAd (by omega) flat
      ((sameEdge.columns 2 (by omega)).trans yThird.1)
    rcases one with ⟨a1,_l1,_h1,_l2,h2,o1,r1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,e2⟩
    have secondState : Z 1=12 ∧ carry Z 2=1 ∧ carry Z (J-2)=0 := by omega
    have thirdState : Z 2=4 ∧ carry Z 3=0 ∧ carry Z (J-3)=1 := by omega
    exact actual_three_twelve_four_impossible ((t-1)-1) J z
      zCanonical (by omega) zHead secondState.1 thirdState.1
  · have zero := actual_grow_cell Z J 0 7 zAd (by omega) growing
      ((sameEdge.columns 0 (by omega)).trans yHead)
    have one := actual_grow_cell Z J 1 4 zAd (by omega) growing
      ((sameEdge.columns 1 (by omega)).trans ySecond.1)
    rcases zero with ⟨_a0,_l0,_h0,_l1,h1,_o0,_r0,d0,_e0⟩
    rcases one with ⟨_a1,_l1b,_h1b,_l2,_h2,_o1,_r1,_d1,e1⟩
    have delay : extended Z J (J-1)=6+carry Z (J-1) := by omega
    omega

theorem actual_five_four_eleven_excluded
    (t K : Nat) (v : Nat → Nat)
    (canonical : Canonical (orbit 196 t) v K) (room : 4≤K)
    (head : columnSum v K 0=5) (second : columnSum v K 1=4)
    (third : columnSum v K 2=11) : False := by
  have time := actual_wide_time_positive t K v canonical room
  obtain ⟨q,J,before,edge⟩ := actual_canonical_previous t K v time canonical
  let Q := columnSum q J
  have admissible : Admissible J Q :=
    NormalizationBridge.canonical_admissible _ _ _ before
  have initial : carry Q 0=0 := rfl
  by_cases flat : carry Q J=0
  · have width : J=K := by
      simpa only [nextWidth,flat,if_true] using edge.width
    have zero := actual_flat_cell Q J 0 5 admissible (by omega) flat
      ((edge.columns 0 (by omega)).trans head)
    have one := actual_flat_cell Q J 1 4 admissible (by omega) flat
      ((edge.columns 1 (by omega)).trans second)
    have two := actual_flat_cell Q J 2 11 admissible (by omega) flat
      ((edge.columns 2 (by omega)).trans third)
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,e2⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 e0
    have first : Q 0=2 ∧ carry Q 1=0 ∧ carry Q (J-1)=1 := by omega
    have secondState : Q 1=12 ∧ carry Q 2=1 ∧ carry Q (J-2)=0 := by omega
    have thirdState : Q 2=5 ∧ carry Q 3=0 ∧ carry Q (J-3)=0 := by omega
    exact actual_two_twelve_five_impossible (t-1) J q before
      (by omega) first.1 secondState.1 thirdState.1
  · have bit := edge.carry_bounds J (Nat.le_refl _)
    have growing : carry Q J=1 := by omega
    have width : J+1=K := by
      simpa only [nextWidth,flat,if_false] using edge.width
    have zero := actual_grow_cell Q J 0 5 admissible (by omega) growing
      ((edge.columns 0 (by omega)).trans head)
    have one := actual_grow_cell Q J 1 4 admissible (by omega) growing
      ((edge.columns 1 (by omega)).trans second)
    have two := actual_grow_cell Q J 2 11 admissible (by omega) growing
      ((edge.columns 2 (by omega)).trans third)
    have terminal : extended Q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,o0,r0,d0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,o1,r1,d1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,o2,r2,d2,e2⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at o0 r0 d0 e0
    have first : Q 0=14 ∧ carry Q 1=1 ∧
        extended Q J (J-1)=4+carry Q (J-1) := by omega
    have secondState : Q 1=9 ∧ carry Q 2=1 ∧
        carry Q (J-1)=0 ∧ carry Q (J-2)=0 ∧
        extended Q J (J-2)=9 := by omega
    have thirdState : Q 2=1 ∧ carry Q 3=0 := by omega
    have moreRoom : 4≤J := by
      by_cases narrow : J=3
      · have symmetry := admissible.2.2.2.1 2 (by omega)
        rw [show J-1-2=0 by omega] at symmetry
        omega
      · omega
    exact actual_fourteen_nine_one_impossible (t-1) J q before
      moreRoom first.1 secondState.1 thirdState.1

def ZeroOlderGrowingAt
    (t K : Nat) (g h o : Nat → Nat) (J N : Nat) : Prop :=
  TenNineTwoOlderAt t K g h o J N ∧
  let O := columnSum o N
  let H := columnSum h J
  let G := columnSum g K
  (N+1=J ∧ carry O N=1 ∧ O 0=9 ∧ O 1=9 ∧ O 2=12 ∧
  carry O 1=0 ∧ carry O 2=0 ∧ carry O 3=1 ∧
  carry O (N-1)=1 ∧ carry O (N-2)=1 ∧
  extended O N (N-1)=0 ∧ extended O N (N-2)=0 ∧
  extended O N (N-3)=2+carry O (N-3) ∧
  H 3=(O 3+1)%10+2+carry O (N-3) ∧
  carry O 4=(O 3+1)/10 ∧
  carry O (N-3)=(O 3+carry O (N-4))/10 ∧
  extended O N (N-4)=(O 3+carry O (N-4))%10 ∧
  carry H (J-3)=0 ∧ carry H 4=0 ∧ H 3+2=G 3 ∧
  G 3+carry H (J-4)≤11 ∧
  carry O 4=carry O (N-3) ∧
  O 3+5=G 3+9*carry O (N-3))

theorem same_zero_older_growing
    (t K : Nat) (g h o : Nat → Nat) (J N : Nat)
    (given : TenNineTwoOlderAt t K g h o J N) :
    ZeroOlderGrowingAt t K g h o J N := by
  rcases given.modes with flat | growing
  · have head : columnSum o N 0=5 := flat.2.2.1
    have second : columnSum o N 1=4 := flat.2.2.2.1
    have third : columnSum o N 2=11 := flat.2.2.2.2.1
    exact False.elim (actual_five_four_eleven_excluded
      (t-2) N o given.o_canonical given.o_room head second third)
  · exact ⟨given,growing⟩

theorem actual_reduced_three_nine_growing_history
    (s K : Nat) (v : Nat → Nat) (time : 7≤s)
    (given : FourteenSixteenReducedHistory s K v)
    (third : columnSum v K 2=3) (fourth : columnSum v K 3=9) :
    FourteenSixteenReducedHistory s K v ∧
    ∃ (w c : Nat → Nat) (J : Nat) (d e f g h o : Nat → Nat) (HN ON : Nat),
      ZeroReducedRowsAt s K v w c J ∧
      ZeroHalfHistoryAt (s-2) J c d e f g ∧
      TenNineTwoIncomingAt (s-6) J g h HN ∧
      ZeroOlderGrowingAt (s-6) J g h o HN ON ∧
      Canonical (orbit 196 (s-8)) o ON ∧ 8≤s := by
  obtain ⟨same,w,c,J,d,e,f,g,h,o,HN,ON,rows,half,incoming,older,
    olderCanonical,age⟩ :=
    actual_reduced_three_nine_incoming_history s K v time given third fourth
  have refined := same_zero_older_growing (s-6) J g h o HN ON older
  exact ⟨same,w,c,J,d,e,f,g,h,o,HN,ON,rows,half,incoming,refined,
    olderCanonical,age⟩

end Direct196Nongrowth.ActualFourteenSixteenZeroFlatExcluded
