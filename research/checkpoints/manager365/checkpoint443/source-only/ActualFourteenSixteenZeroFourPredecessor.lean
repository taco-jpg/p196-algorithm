import P196.Direct196Nongrowth.ActualFourteenSixteenZeroNinePredecessor
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/-!
SOURCE_ONLY_UNCOMPILED. SAME actual4/9/16 or4/14/15 row from the
retained9e0 history. Every predecessor is an actual canonical row.
Both width modes are inspected before deriving flat2/4/18 or flat2/7/7.
The latter arm is excluded by its actual next predecessor: growing11 has
fourth output at most12, while the flat1/3/13 arm contradicts the existing
actual196_outer_one_tail contract. Fourth ordinary/reflected ports remain
distinct. No907a cast, generalized recurrence or C0/global exclusion.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenZeroFourPredecessor

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSixteenReducedModes
open Direct196Nongrowth.ActualFourteenSixteenZeroFourthHistory
open Direct196Nongrowth.ActualFourteenSixteenZeroFlatExcluded
open Direct196Nongrowth.ActualFourteenSixteenZeroNinePredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/- Seven literal private donors from the selected9e0 source. -/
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

structure ZeroFourPreviousAt
    (t K : Nat) (g h o q r : Nat → Nat) (J N : Nat) : Prop where
  retained : ZeroNinePreviousAt t K g h o q J N
  r_canonical : Canonical (orbit 196 (t-4)) r N
  r_time : 1≤t-4
  r_room : 5≤N
  r_map : SameIncomingDigits r q N N
  r_flat : carry (columnSum r N) N=0
  r_head : columnSum r N 0=2
  r_low_one : carry (columnSum r N) 1=0
  r_ref_one : carry (columnSum r N) (N-1)=0
  r_low_two : carry (columnSum r N) 2=0
  r_ref_four_bound : carry (columnSum r N) (N-4)≤1
  r_delay_one : extended (columnSum r N) N (N-1)=2
  r_delay_three : extended (columnSum r N) N (N-3)=8
  r_modes :
    (columnSum q N 1=9 ∧ columnSum q N 2=16 ∧
      columnSum r N 1=4 ∧ columnSum r N 2=18 ∧
      carry (columnSum r N) (N-2)=1 ∧
      carry (columnSum r N) 3=1 ∧ carry (columnSum r N) (N-3)=0 ∧
      extended (columnSum r N) N (N-2)=5 ∧
      carry (columnSum r N) 4=0 ∧ columnSum r N 3≤3 ∧
      columnSum q N 3=2*columnSum r N 3+1+
        carry (columnSum r N) (N-4)) ∨
    (columnSum q N 1=14 ∧ columnSum q N 2=15 ∧
      columnSum r N 1=7 ∧ columnSum r N 2=7 ∧
      carry (columnSum r N) (N-2)=0 ∧
      carry (columnSum r N) 3=0 ∧ carry (columnSum r N) (N-3)=1 ∧
      extended (columnSum r N) N (N-2)=7 ∧
      carry (columnSum r N) 4=1 ∧
      15≤columnSum r N 3 ∧ columnSum r N 3≤18 ∧
      columnSum q N 3+20=2*columnSum r N 3+
        carry (columnSum r N) (N-4))
  r_fourth_ordinary : carry (columnSum r N) 4=
    (columnSum r N 3+carry (columnSum r N) 3)/10
  r_fourth_reflected : carry (columnSum r N) (N-3)=
    (columnSum r N 3+carry (columnSum r N) (N-4))/10
  r_fourth_delay : extended (columnSum r N) N (N-4)=
    (columnSum r N 3+carry (columnSum r N) (N-4))%10
  r_carry_match : carry (columnSum r N) 4=carry (columnSum r N) (N-3)
  r_fourth_balance :
    columnSum q N 3+20*carry (columnSum r N) (N-3)=
    2*columnSum r N 3+carry (columnSum r N) 3+
      carry (columnSum r N) (N-4)
  r_delay_balance : extended (columnSum r N) N (N-4)+
      10*carry (columnSum r N) (N-3)=
    columnSum r N 3+carry (columnSum r N) (N-4)

theorem actual_zero_four_previous
    (t K : Nat) (g h o q : Nat → Nat) (J N : Nat)
    (given : ZeroNinePreviousAt t K g h o q J N) :
    ZeroNinePreviousAt t K g h o q J N ∧
    ∃ r : Nat → Nat, ZeroFourPreviousAt t K g h o q r J N := by
  let Q := columnSum q N
  have qAd : Admissible N Q :=
    NormalizationBridge.canonical_admissible _ _ _ given.q_canonical
  have room : 5≤N := by
    by_cases atFour : N=4
    · have reflected := qAd.2.2.2.1 1 (by omega)
      rw [show N-1-1=2 by omega] at reflected
      rcases given.q_modes with nine | fourteen <;> omega
    · have width := given.q_room
      omega
  obtain ⟨r,M,rCanonical,rEdge⟩ :=
    actual_canonical_previous (t-3) N q given.q_time given.q_canonical
  rw [show (t-3)-1=t-4 by omega] at rCanonical
  have rAdM : Admissible M (columnSum r M) :=
    NormalizationBridge.canonical_admissible _ _ _ rCanonical
  have flat : carry (columnSum r M) M=0 := by
    by_cases isFlat : carry (columnSum r M) M=0
    · exact isFlat
    · let S := columnSum r M
      have terminalBit := rEdge.carry_bounds M (Nat.le_refl _)
      have growing : carry S M=1 := by omega
      have width : M+1=N := by
        simpa only [nextWidth,isFlat,if_false] using rEdge.width
      have zero := actual_grow_cell S M 0 4 rAdM (by omega) growing
        ((rEdge.columns 0 (by omega)).trans given.q_head)
      have one := actual_grow_cell S M 1 (Q 1) rAdM (by omega) growing
        (rEdge.columns 1 (by omega))
      have two := actual_grow_cell S M 2 (Q 2) rAdM (by omega) growing
        (rEdge.columns 2 (by omega))
      have initial : carry S 0=0 := rfl
      have terminal : extended S M M=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,growing]
      rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,d0,e0⟩
      rcases one with ⟨a1,_l1b,_h1b,_l2,h2,c1,r1,d1,e1⟩
      rcases two with ⟨_a2,_l2b,_h2b,_l3,_h3,_c2,_r2,_d2,e2⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 d0 e0
      have first : S 0=13 ∧ carry S 1=1 ∧
          extended S M (M-1)=3+carry S (M-1) := by omega
      rcases given.q_modes with nine | fourteen
      · have secondModes :
            (carry S (M-1)=0 ∧ S 1=5 ∧ carry S 2=0 ∧
              extended S M (M-2)=5+carry S (M-2)) ∨
            (carry S (M-1)=1 ∧ S 1=14 ∧ carry S 2=1 ∧
              extended S M (M-2)=4+carry S (M-2)) := by omega
        rcases secondModes with five | fourteenSecond <;> omega
      · omega
  have sameWidth : M=N := by
    simpa only [nextWidth,flat,if_true] using rEdge.width
  rw [sameWidth] at rCanonical rEdge flat
  let R := columnSum r N
  have rAd : Admissible N R :=
    NormalizationBridge.canonical_admissible _ _ _ rCanonical
  have zero := actual_flat_cell R N 0 4 rAd (by omega) flat
    ((rEdge.columns 0 (by omega)).trans given.q_head)
  have one := actual_flat_cell R N 1 (Q 1) rAd (by omega) flat
    (rEdge.columns 1 (by omega))
  have two := actual_flat_cell R N 2 (Q 2) rAd (by omega) flat
    (rEdge.columns 2 (by omega))
  have three := actual_flat_cell R N 3 (Q 3) rAd (by omega) flat
    (rEdge.columns 3 (by omega))
  have initial : carry R 0=0 := rfl
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,c1,r1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,c2,r2,e2⟩
  rcases three with ⟨a3,_l3b,_h3b,_l4,h4,c3,r3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 e0
  have first : R 0=2 ∧ carry R 1=0 ∧ carry R (N-1)=0 := by omega
  have secondModes :
      (Q 1=9 ∧ Q 2=16 ∧ R 1=4 ∧ carry R 2=0 ∧
        carry R (N-2)=1 ∧ Q 3≤7) ∨
      (Q 1=14 ∧ Q 2=15 ∧ R 1=7 ∧ carry R 2=0 ∧
        carry R (N-2)=0 ∧ 11≤Q 3) := by
    rcases given.q_modes with nine | fourteen <;> omega
  have thirdModes :
      (Q 1=9 ∧ Q 2=16 ∧ R 1=4 ∧ R 2=18 ∧ carry R 2=0 ∧
        carry R (N-2)=1 ∧ carry R 3=1 ∧ carry R (N-3)=0 ∧ Q 3≤7) ∨
      (Q 1=14 ∧ Q 2=15 ∧ R 1=7 ∧ R 2=7 ∧ carry R 2=0 ∧
        carry R (N-2)=0 ∧ carry R 3=0 ∧ carry R (N-3)=1 ∧ 11≤Q 3) := by
    rcases secondModes with four | seven <;> omega
  have lowTwo : carry R 2=0 := by
    rcases thirdModes with four | seven <;> omega
  have delayZero := folded_delay_update R N 0 (by omega) rAd.2.2.2.1
  have delayOne := folded_delay_update R N 1 (by omega) rAd.2.2.2.1
  have delayTwo := folded_delay_update R N 2 (by omega) rAd.2.2.2.1
  have delayThree := folded_delay_update R N 3 (by omega) rAd.2.2.2.1
  rw [show N-1-0=N-1 by omega] at delayZero
  rw [show N-1-1=N-2 by omega] at delayOne
  rw [show N-1-2=N-3 by omega] at delayTwo
  rw [show N-1-3=N-4 by omega] at delayThree
  have firstDelay : extended R N (N-1)=2 := by omega
  have thirdDelay : extended R N (N-3)=8 := by
    rcases thirdModes with four | seven <;> omega
  have profiles :
      (Q 1=9 ∧ Q 2=16 ∧ R 1=4 ∧ R 2=18 ∧ carry R (N-2)=1 ∧
        carry R 3=1 ∧ carry R (N-3)=0 ∧ extended R N (N-2)=5 ∧
        carry R 4=0 ∧ R 3≤3 ∧ Q 3=2*R 3+1+carry R (N-4)) ∨
      (Q 1=14 ∧ Q 2=15 ∧ R 1=7 ∧ R 2=7 ∧ carry R (N-2)=0 ∧
        carry R 3=0 ∧ carry R (N-3)=1 ∧ extended R N (N-2)=7 ∧
        carry R 4=1 ∧ 15≤R 3 ∧ R 3≤18 ∧ Q 3+20=2*R 3+carry R (N-4)) := by
    rcases thirdModes with four | seven <;> omega
  have carryMatch : carry R 4=carry R (N-3) := by
    rcases profiles with four | seven <;> omega
  have balance : Q 3+20*carry R (N-3)=
      2*R 3+carry R 3+carry R (N-4) := by
    rcases profiles with four | seven <;> omega
  have delayBalance : extended R N (N-4)+10*carry R (N-3)=
      R 3+carry R (N-4) := by omega
  have rTime := actual_wide_time_positive (t-4) N r rCanonical (by omega)
  refine ⟨given,r,?_⟩
  exact {
    retained := given
    r_canonical := rCanonical
    r_time := rTime
    r_room := room
    r_map := rEdge
    r_flat := flat
    r_head := first.1
    r_low_one := first.2.1
    r_ref_one := first.2.2
    r_low_two := lowTwo
    r_ref_four_bound := h4
    r_delay_one := firstDelay
    r_delay_three := thirdDelay
    r_modes := profiles
    r_fourth_ordinary := c3
    r_fourth_reflected := r3
    r_fourth_delay := delayThree
    r_carry_match := carryMatch
    r_fourth_balance := balance
    r_delay_balance := delayBalance }

private theorem actual_two_seven_seven_high_previous
    (t N : Nat) (r : Nat → Nat)
    (canonical : Canonical (orbit 196 t) r N) (room : 5≤N)
    (head : columnSum r N 0=2) (second : columnSum r N 1=7)
    (third : columnSum r N 2=7) (fourth : 15≤columnSum r N 3) :
    ∃ z : Nat → Nat,
      Canonical (orbit 196 (t-1)) z N ∧ 1≤t-1 ∧
      SameIncomingDigits z r N N ∧
      carry (columnSum z N) N=0 ∧
      columnSum z N 0=1 ∧ columnSum z N 1=3 ∧ columnSum z N 2=13 ∧
      carry (columnSum z N) 1=0 ∧ carry (columnSum z N) (N-1)=0 ∧
      carry (columnSum z N) 2=0 ∧ carry (columnSum z N) (N-2)=1 ∧
      carry (columnSum z N) 3=1 ∧ carry (columnSum z N) (N-3)=1 ∧
      carry (columnSum z N) 4=1 ∧
      17≤columnSum z N 3 ∧ columnSum z N 3≤18 ∧
      carry (columnSum z N) (N-4)≤1 ∧
      columnSum r N 3+20=2*columnSum z N 3+1+
        carry (columnSum z N) (N-4) := by
  have time := actual_wide_time_positive t N r canonical (by omega)
  obtain ⟨z,M,zCanonical,zEdge⟩ :=
    actual_canonical_previous t N r time canonical
  let R := columnSum r N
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
        ((zEdge.columns 0 (by omega)).trans head)
      have one := actual_grow_cell S M 1 7 zAdM (by omega) growing
        ((zEdge.columns 1 (by omega)).trans second)
      have two := actual_grow_cell S M 2 7 zAdM (by omega) growing
        ((zEdge.columns 2 (by omega)).trans third)
      have three := actual_grow_cell S M 3 (R 3) zAdM (by omega) growing
        (zEdge.columns 3 (by omega))
      have initial : carry S 0=0 := rfl
      have terminal : extended S M M=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,growing]
      rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,d0,e0⟩
      rcases one with ⟨a1,_l1b,_h1b,_l2,h2,c1,r1,d1,e1⟩
      rcases two with ⟨a2,_l2b,_h2b,_l3,h3,c2,r2,d2,e2⟩
      rcases three with ⟨_a3,_l3b,_h3b,_l4,_h4,_c3,_r3,_d3,e3⟩
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 d0 e0
      have first : S 0=11 ∧ carry S 1=1 ∧
          extended S M (M-1)=1+carry S (M-1) := by omega
      have secondPorts :
          S 1=5+9*carry S (M-1) ∧ carry S 2=carry S (M-1) ∧
          extended S M (M-2)+carry S (M-1)=5+carry S (M-2) := by omega
      have thirdPorts :
          S 2=2+9*carry S (M-2) ∧ carry S 3=carry S (M-2) ∧
          extended S M (M-3)+carry S (M-2)=2+carry S (M-3) := by omega
      have thirdDelay : extended S M (M-3)≤3 := by omega
      have digitBound : (S 3+carry S 3)%10<10 := Nat.mod_lt _ (by decide)
      have fourthUpper : R 3≤12 := by omega
      omega
  have sameWidth : M=N := by
    simpa only [nextWidth,flat,if_true] using zEdge.width
  rw [sameWidth] at zCanonical zEdge flat
  let Z := columnSum z N
  have zAd : Admissible N Z :=
    NormalizationBridge.canonical_admissible _ _ _ zCanonical
  have zero := actual_flat_cell Z N 0 2 zAd (by omega) flat
    ((zEdge.columns 0 (by omega)).trans head)
  have one := actual_flat_cell Z N 1 7 zAd (by omega) flat
    ((zEdge.columns 1 (by omega)).trans second)
  have two := actual_flat_cell Z N 2 7 zAd (by omega) flat
    ((zEdge.columns 2 (by omega)).trans third)
  have three := actual_flat_cell Z N 3 (R 3) zAd (by omega) flat
    (zEdge.columns 3 (by omega))
  have initial : carry Z 0=0 := rfl
  rcases zero with ⟨a0,_l0,_h0,_l1,h1,c0,r0,e0⟩
  rcases one with ⟨a1,_l1b,_h1b,_l2,h2,c1,r1,e1⟩
  rcases two with ⟨a2,_l2b,_h2b,_l3,h3,c2,r2,e2⟩
  rcases three with ⟨a3,_l3b,_h3b,_l4,h4,c3,r3,e3⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at c0 r0 e0
  have first : Z 0=1 ∧ carry Z 1=0 ∧ carry Z (N-1)=0 := by omega
  have secondPorts : Z 1=3 ∧ carry Z 2=0 ∧ carry Z (N-2)=1 := by omega
  have thirdPorts : Z 2=13 ∧ carry Z 3=1 ∧ carry Z (N-3)=1 := by omega
  have fourthPorts :
      carry Z 4=1 ∧ 17≤Z 3 ∧ Z 3≤18 ∧
      R 3+20=2*Z 3+1+carry Z (N-4) := by omega
  have zTime := actual_wide_time_positive (t-1) N z zCanonical (by omega)
  exact ⟨z,zCanonical,zTime,zEdge,flat,first.1,secondPorts.1,thirdPorts.1,
    first.2.1,first.2.2,secondPorts.2.1,secondPorts.2.2,
    thirdPorts.2.1,thirdPorts.2.2,fourthPorts.1,fourthPorts.2.1,
    fourthPorts.2.2.1,h4,fourthPorts.2.2.2⟩

def ZeroLowFourPreviousAt
    (t K : Nat) (g h o q r : Nat → Nat) (J N : Nat) : Prop :=
  ZeroFourPreviousAt t K g h o q r J N ∧
  columnSum q N 1=9 ∧ columnSum q N 2=16 ∧
  carry (columnSum q N) (N-3)=0 ∧ carry (columnSum q N) 4=0 ∧
  columnSum r N 1=4 ∧ columnSum r N 2=18 ∧
  carry (columnSum r N) (N-2)=1 ∧
  carry (columnSum r N) 3=1 ∧ carry (columnSum r N) (N-3)=0 ∧
  extended (columnSum r N) N (N-2)=5 ∧
  carry (columnSum r N) 4=0 ∧ columnSum r N 3≤3 ∧
  columnSum q N 3=2*columnSum r N 3+1+
    carry (columnSum r N) (N-4)

theorem same_zero_four_low
    (t K : Nat) (g h o q r : Nat → Nat) (J N : Nat)
    (given : ZeroFourPreviousAt t K g h o q r J N) :
    ZeroLowFourPreviousAt t K g h o q r J N := by
  rcases given.r_modes with low | high
  · have qReset :
        carry (columnSum q N) (N-3)=0 ∧ carry (columnSum q N) 4=0 := by
      rcases given.retained.q_modes with nine | fourteen <;> omega
    exact ⟨given,low.1,low.2.1,qReset.1,qReset.2,low.2.2⟩
  · rcases high with
      ⟨_qSecond,_qThird,rSecond,rThird,_rRefTwo,_rLowThree,_rRefThree,
        _rDelayTwo,_rLowFour,rFourth,_rBound,_rBalance⟩
    obtain ⟨z,zCanonical,zTime,_zEdge,_zFlat,zHead,zSecond,zThird,_zPorts⟩ :=
      actual_two_seven_seven_high_previous (t-4) N r
        given.r_canonical given.r_room given.r_head rSecond rThird rFourth
    have clock : (t-4)-1=t-5 := by omega
    rw [clock] at zCanonical zTime
    have tail :=
      P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
        (t-5) z N zCanonical zHead
    have positive : 0<columnSum z N 1 := by omega
    have upper := (tail.2.2.2 positive).2
    omega

theorem actual_reduced_three_nine_low_four_previous
    (s K : Nat) (v : Nat → Nat) (time : 7≤s)
    (given : FourteenSixteenReducedHistory s K v)
    (third : columnSum v K 2=3) (fourth : columnSum v K 3=9) :
    FourteenSixteenReducedHistory s K v ∧
    ∃ (w c : Nat → Nat) (J : Nat) (d e f g h o : Nat → Nat)
      (HN ON : Nat) (q r : Nat → Nat),
      ZeroReducedRowsAt s K v w c J ∧
      ZeroHalfHistoryAt (s-2) J c d e f g ∧
      TenNineTwoIncomingAt (s-6) J g h HN ∧
      ZeroOlderGrowingAt (s-6) J g h o HN ON ∧
      Canonical (orbit 196 (s-8)) o ON ∧ 8≤s ∧
      ZeroNinePreviousAt (s-6) J g h o q HN ON ∧
      Canonical (orbit 196 (s-9)) q ON ∧ 10≤s ∧
      ZeroLowFourPreviousAt (s-6) J g h o q r HN ON ∧
      Canonical (orbit 196 (s-10)) r ON ∧ 11≤s := by
  obtain ⟨same,w,c,J,d,e,f,g,h,o,HN,ON,q,rows,half,incoming,older,
    olderCanonical,olderAge,nine,qCanonical,qAge⟩ :=
    actual_reduced_three_nine_previous s K v time given third fourth
  obtain ⟨sameNine,r,four⟩ :=
    actual_zero_four_previous (s-6) J g h o q HN ON nine
  have low := same_zero_four_low (s-6) J g h o q r HN ON four
  have clock : (s-6)-4=s-10 := by omega
  have rCanonical : Canonical (orbit 196 (s-10)) r ON := by
    simpa only [clock] using four.r_canonical
  have rAge := four.r_time
  exact ⟨same,w,c,J,d,e,f,g,h,o,HN,ON,q,r,rows,half,incoming,older,
    olderCanonical,olderAge,sameNine,qCanonical,qAge,low,rCanonical,by omega⟩

end Direct196Nongrowth.ActualFourteenSixteenZeroFourPredecessor
