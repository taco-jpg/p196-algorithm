import P196.Direct196Nongrowth.ActualFourteenSixteenZeroFourPredecessor

/-!
SOURCE_ONLY_UNCOMPILED. SAME surviving actual r2/4/18, fourth<=3.
Its growing11 incoming mode cannot emit third18; its flat source is1/2/9
with fourth<=1. The latter actual source has no flat predecessor, while
its genuine growing10 predecessor emits fourth>=7. Full prior history
and all ordinary/reflected aliases are retained before each contradiction.
No907a cast, recursive return, native execution or globalP196 claim.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenZeroExcluded

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSixteenReducedModes
open Direct196Nongrowth.ActualFourteenSixteenZeroFourthHistory
open Direct196Nongrowth.ActualFourteenSixteenZeroFlatExcluded
open Direct196Nongrowth.ActualFourteenSixteenZeroNinePredecessor
open Direct196Nongrowth.ActualFourteenSixteenZeroFourPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/- Seven literal private donors from selected327a. -/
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

structure ZeroTwoPreviousAt
    (t K : Nat) (g h o q r z : Nat → Nat) (J N : Nat) : Prop where
  retained : ZeroLowFourPreviousAt t K g h o q r J N
  z_canonical : Canonical (orbit 196 (t-5)) z N
  z_time : 1≤t-5
  z_room : 5≤N
  z_map : SameIncomingDigits z r N N
  z_flat : carry (columnSum z N) N=0
  z_head : columnSum z N 0=1
  z_second : columnSum z N 1=2
  z_third : columnSum z N 2=9
  z_low_one : carry (columnSum z N) 1=0
  z_ref_one : carry (columnSum z N) (N-1)=0
  z_low_two : carry (columnSum z N) 2=0
  z_ref_two : carry (columnSum z N) (N-2)=0
  z_low_three : carry (columnSum z N) 3=0
  z_ref_three : carry (columnSum z N) (N-3)=0
  z_low_four : carry (columnSum z N) 4=0
  z_ref_four_bound : carry (columnSum z N) (N-4)≤1
  z_delay_one : extended (columnSum z N) N (N-1)=1
  z_delay_two : extended (columnSum z N) N (N-2)=2
  z_delay_three : extended (columnSum z N) N (N-3)=9
  z_fourth_bound : columnSum z N 3≤1
  z_fourth_ordinary : carry (columnSum z N) 4=columnSum z N 3/10
  z_fourth_reflected : carry (columnSum z N) (N-3)=
    (columnSum z N 3+carry (columnSum z N) (N-4))/10
  z_fourth_balance : columnSum r N 3=
    2*columnSum z N 3+carry (columnSum z N) (N-4)
  z_fourth_delay : extended (columnSum z N) N (N-4)=
    columnSum z N 3+carry (columnSum z N) (N-4)

theorem actual_zero_two_previous
    (t K : Nat) (g h o q r : Nat → Nat) (J N : Nat)
    (given : ZeroLowFourPreviousAt t K g h o q r J N) :
    ZeroLowFourPreviousAt t K g h o q r J N ∧
    ∃ z : Nat → Nat, ZeroTwoPreviousAt t K g h o q r z J N := by
  have older := given.1
  obtain ⟨_qSecond,_qThird,_qRefThree,_qLowFour,rSecond,rThird,
    _rRefTwo,_rLowThree,_rRefThree,_rDelayTwo,_rLowFour,rFourth,
    _rBalance⟩ := given.2
  let R := columnSum r N
  have room := older.r_room
  obtain ⟨z,M,zCanonical,zEdge⟩ :=
    actual_canonical_previous (t-4) N r older.r_time older.r_canonical
  rw [show (t-4)-1=t-5 by omega] at zCanonical
  have zAdM : Admissible M (columnSum z M) :=
    NormalizationBridge.canonical_admissible _ _ _ zCanonical
  have flat : carry (columnSum z M) M=0 := by
    by_cases isFlat : carry (columnSum z M) M=0
    · exact isFlat
    · let S := columnSum z M
      have endBound := zEdge.carry_bounds M (Nat.le_refl _)
      have growing : carry S M=1 := by omega
      have width : M+1=N := by
        simpa only [nextWidth,isFlat,if_false] using zEdge.width
      have zero := actual_grow_cell S M 0 2 zAdM (by omega) growing
        ((zEdge.columns 0 (by omega)).trans older.r_head)
      have one := actual_grow_cell S M 1 4 zAdM (by omega) growing
        ((zEdge.columns 1 (by omega)).trans rSecond)
      have two := actual_grow_cell S M 2 18 zAdM (by omega) growing
        ((zEdge.columns 2 (by omega)).trans rThird)
      have initial : carry S 0=0 := rfl
      have terminal : extended S M M=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,growing]
      rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,d0,e0⟩
      rcases one with ⟨a1,_l1b,_h1b,_l2,h2,c1,r1,d1,e1⟩
      rcases two with ⟨_a2,_l2b,_h2b,_l3,_h3,_c2,_r2,_d2,e2⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 d0 e0
      have first : S 0=11 ∧ carry S 1=1 ∧
          extended S M (M-1)=1+carry S (M-1) := by omega
      have secondPorts :
          S 1=2+9*carry S (M-1) ∧ carry S 2=carry S (M-1) ∧
          extended S M (M-2)+carry S (M-1)=2+carry S (M-2) := by omega
      have secondDelay : extended S M (M-2)≤3 := by omega
      omega
  have sameWidth : M=N := by
    simpa only [nextWidth,flat,if_true] using zEdge.width
  rw [sameWidth] at zCanonical zEdge flat
  let Z := columnSum z N
  have zAd : Admissible N Z :=
    NormalizationBridge.canonical_admissible _ _ _ zCanonical
  have zero := actual_flat_cell Z N 0 2 zAd (by omega) flat
    ((zEdge.columns 0 (by omega)).trans older.r_head)
  have one := actual_flat_cell Z N 1 4 zAd (by omega) flat
    ((zEdge.columns 1 (by omega)).trans rSecond)
  have two := actual_flat_cell Z N 2 18 zAd (by omega) flat
    ((zEdge.columns 2 (by omega)).trans rThird)
  have three := actual_flat_cell Z N 3 (R 3) zAd (by omega) flat
    (zEdge.columns 3 (by omega))
  have initial : carry Z 0=0 := rfl
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,c1,r1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,c2,r2,e2⟩
  rcases three with ⟨a3,_l3b,_h3b,_l4,h4,c3,r3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 e0
  have first : Z 0=1 ∧ carry Z 1=0 ∧ carry Z (N-1)=0 := by omega
  have secondPorts : Z 1=2 ∧ carry Z 2=0 ∧ carry Z (N-2)=0 := by omega
  have thirdPorts : Z 2=9 ∧ carry Z 3=0 ∧ carry Z (N-3)=0 := by omega
  have fourthPorts :
      Z 3≤1 ∧ carry Z 4=0 ∧ R 3=2*Z 3+carry Z (N-4) := by omega
  have delayZero := folded_delay_update Z N 0 (by omega) zAd.2.2.2.1
  have delayOne := folded_delay_update Z N 1 (by omega) zAd.2.2.2.1
  have delayTwo := folded_delay_update Z N 2 (by omega) zAd.2.2.2.1
  have delayThree := folded_delay_update Z N 3 (by omega) zAd.2.2.2.1
  rw [show N-1-0=N-1 by omega] at delayZero
  rw [show N-1-1=N-2 by omega] at delayOne
  rw [show N-1-2=N-3 by omega] at delayTwo
  rw [show N-1-3=N-4 by omega] at delayThree
  have zTime := actual_wide_time_positive (t-5) N z zCanonical (by omega)
  refine ⟨given,z,?_⟩
  exact {
    retained := given
    z_canonical := zCanonical
    z_time := zTime
    z_room := room
    z_map := zEdge
    z_flat := flat
    z_head := first.1
    z_second := secondPorts.1
    z_third := thirdPorts.1
    z_low_one := first.2.1
    z_ref_one := first.2.2
    z_low_two := secondPorts.2.1
    z_ref_two := secondPorts.2.2
    z_low_three := thirdPorts.2.1
    z_ref_three := thirdPorts.2.2
    z_low_four := fourthPorts.2.1
    z_ref_four_bound := h4
    z_delay_one := by omega
    z_delay_two := by omega
    z_delay_three := by omega
    z_fourth_bound := fourthPorts.1
    z_fourth_ordinary := by simpa only [thirdPorts.2.1,Nat.add_zero] using c3
    z_fourth_reflected := r3
    z_fourth_balance := fourthPorts.2.2
    z_fourth_delay := by omega }

theorem actual_one_two_nine_small_fourth_excluded
    (t N : Nat) (z : Nat → Nat)
    (canonical : Canonical (orbit 196 t) z N) (room : 5≤N)
    (head : columnSum z N 0=1) (second : columnSum z N 1=2)
    (third : columnSum z N 2=9) (fourth : columnSum z N 3≤1) : False := by
  have time := actual_wide_time_positive t N z canonical (by omega)
  obtain ⟨y,M,yCanonical,yEdge⟩ :=
    actual_canonical_previous t N z time canonical
  let Y := columnSum y M
  have yAd : Admissible M Y :=
    NormalizationBridge.canonical_admissible _ _ _ yCanonical
  have initial : carry Y 0=0 := rfl
  by_cases flat : carry Y M=0
  · have width : M=N := by
      simpa only [nextWidth,flat,if_true] using yEdge.width
    have zero := actual_flat_cell Y M 0 1 yAd (by omega) flat
      ((yEdge.columns 0 (by omega)).trans head)
    have positive := yAd.2.1
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,e0⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 e0
    omega
  · have endBound := yEdge.carry_bounds M (Nat.le_refl _)
    have growing : carry Y M=1 := by omega
    have width : M+1=N := by
      simpa only [nextWidth,flat,if_false] using yEdge.width
    have zero := actual_grow_cell Y M 0 1 yAd (by omega) growing
      ((yEdge.columns 0 (by omega)).trans head)
    have one := actual_grow_cell Y M 1 2 yAd (by omega) growing
      ((yEdge.columns 1 (by omega)).trans second)
    have two := actual_grow_cell Y M 2 9 yAd (by omega) growing
      ((yEdge.columns 2 (by omega)).trans third)
    have three := actual_grow_cell Y M 3 (columnSum z N 3) yAd
      (by omega) growing (yEdge.columns 3 (by omega))
    have terminal : extended Y M M=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,d0,e0⟩
    rcases one with ⟨a1,_l1b,_h1b,_l2,h2,c1,r1,d1,e1⟩
    rcases two with ⟨a2,_l2b,_h2b,_l3,h3,c2,r2,d2,e2⟩
    rcases three with ⟨_a3,_l3b,_h3b,_l4,_h4,_c3,_r3,_d3,e3⟩
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 d0 e0
    have first : Y 0=10 ∧ carry Y 1=1 ∧
        extended Y M (M-1)=carry Y (M-1) := by omega
    have secondPorts :
        Y 1=1+9*carry Y (M-1) ∧ carry Y 2=carry Y (M-1) ∧
        extended Y M (M-2)+carry Y (M-1)=1+carry Y (M-2) := by omega
    have thirdPorts :
        Y 2=8+9*carry Y (M-2) ∧ carry Y 3=carry Y (M-2) ∧
        extended Y M (M-3)+carry Y (M-2)=8+carry Y (M-3) := by omega
    have thirdDelay : 7≤extended Y M (M-3) := by omega
    have fourthLower : 7≤columnSum z N 3 := by omega
    omega

theorem same_zero_two_excluded
    (t K : Nat) (g h o q r z : Nat → Nat) (J N : Nat)
    (given : ZeroTwoPreviousAt t K g h o q r z J N) : False := by
  exact actual_one_two_nine_small_fourth_excluded (t-5) N z
    given.z_canonical given.z_room given.z_head given.z_second
    given.z_third given.z_fourth_bound

theorem same_zero_low_four_excluded
    (t K : Nat) (g h o q r : Nat → Nat) (J N : Nat)
    (given : ZeroLowFourPreviousAt t K g h o q r J N) : False := by
  obtain ⟨same,z,previous⟩ := actual_zero_two_previous t K g h o q r J N given
  exact same_zero_two_excluded t K g h o q r z J N previous

theorem actual_reduced_three_nine_excluded
    (s K : Nat) (v : Nat → Nat) (time : 7≤s)
    (given : FourteenSixteenReducedHistory s K v)
    (third : columnSum v K 2=3) (fourth : columnSum v K 3=9) : False := by
  obtain ⟨same,w,c,J,d,e,f,g,h,o,HN,ON,q,r,rows,half,incoming,older,
    olderCanonical,olderAge,nine,qCanonical,qAge,low,rCanonical,rAge⟩ :=
    actual_reduced_three_nine_low_four_previous s K v time given third fourth
  obtain ⟨sameLow,z,previous⟩ :=
    actual_zero_two_previous (s-6) J g h o q r HN ON low
  have clock : (s-6)-5=s-11 := by omega
  have zCanonical : Canonical (orbit 196 (s-11)) z ON := by
    simpa only [clock] using previous.z_canonical
  have zAge : 12≤s := by
    have positive := previous.z_time
    omega
  exact actual_one_two_nine_small_fourth_excluded (s-11) ON z
    zCanonical previous.z_room previous.z_head previous.z_second
    previous.z_third previous.z_fourth_bound

end Direct196Nongrowth.ActualFourteenSixteenZeroExcluded
