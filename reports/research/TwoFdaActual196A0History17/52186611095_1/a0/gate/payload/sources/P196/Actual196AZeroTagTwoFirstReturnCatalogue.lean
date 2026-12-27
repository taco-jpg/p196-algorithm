import P196.Actual196TagTwoLastPairPredecessors
import P196.Actual196AZeroTagTwoFirstReturnFinite
import P196.Actual196AZeroTagTwoSmallReturnCatalogue

/-! Four genuine older chains before the remaining [11,5] row.
Every row retains its canonical time, width and full forward column link. -/

namespace Actual196AZeroTagTwoFirstReturnCatalogue

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196AZeroTagTwoFourteenActual Actual196AZeroTagTwoSmallReturnCatalogue
open Actual196AZeroTagTwoFirstReturnFinite.Extended

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem physical_chain_length (rs : List Spec) (qs : List Row)
    (out : Nat → Nat) (hc : PhysicalChain rs qs out) :
    qs.length=rs.length := by
  induction rs generalizing qs with
  | nil =>
      cases qs with
      | nil => rfl
      | cons q qs => cases hc
  | cons r rs ih =>
      cases qs with
      | nil => cases hc
      | cons q qs =>
          have ht := ih qs hc.2.2
          simpa only [List.length_cons] using congrArg Nat.succ ht

theorem actual_eleven_five_before_four (t L : Nat) (d : Nat → Nat)
    (ht : 103≤t) (hcan : Canonical (orbit 196 t) d L)
    (hp : columnSum d L 0=11 ∧ columnSum d L 1=5) :
    ∃ (k : Nat) (qs : List Row),
      k≤3 ∧ qs≠[] ∧ CanonicalRows t qs ∧
      PhysicalChain (extra k) qs (columnSum d L) ∧
      (∀ q∈qs,28≤q.width) ∧
      physicalCells (extra k) qs 1=extraInitial k := by
  obtain ⟨e1,K1,he1,hK1,hchoice1,hsum1,hcols1⟩ :=
    Actual196TagTwoLastPairPredecessors.actual_pair_before 0 t L d
      (by decide) (by omega) hcan hp
  simp only [Actual196TagTwoLastPairPredecessors.choices,List.mem_cons,
    List.not_mem_nil,or_false] at hchoice1
  have hg1 : DecimalDigits.carry (columnSum e1 K1) K1=0 := congrArg Spec.grow hchoice1
  have hp1 : columnSum e1 K1 0=5 ∧ columnSum e1 K1 1=12 := by
    have hh := congrArg Spec.prefix hchoice1
    simpa using hh
  rw [hg1] at hsum1
  have hf1 := fit_two_api K1 0 5 12 (columnSum e1 K1)
    (canonical_admissible _ _ _ he1) (by decide) hg1 hp1.1 hp1.2
  obtain ⟨e2,K2,he2,hK2,hchoice2,hsum2,hcols2⟩ :=
    Actual196TagTwoLastPairPredecessors.actual_pair_before 1 (t-1) K1 e1
      (by decide) (by omega) he1 hp1
  rw [show t-1-1=t-2 by omega] at he2
  simp only [Actual196TagTwoLastPairPredecessors.choices,List.mem_cons,
    List.not_mem_nil,or_false] at hchoice2
  rcases hchoice2 with h2zero | h2seven | h2sixteen
  ·
    have hg2 : DecimalDigits.carry (columnSum e2 K2) K2=0 := congrArg Spec.grow h2zero
    have hp2 : columnSum e2 K2 0=2 ∧ columnSum e2 K2 1=16 := by
      have hh := congrArg Spec.prefix h2zero
      simpa using hh
    rw [hg2] at hsum2
    have hf2 := fit_two_api K2 0 2 16 (columnSum e2 K2)
      (canonical_admissible _ _ _ he2) (by decide) hg2 hp2.1 hp2.2
    obtain ⟨e3,K3,he3,hK3,hchoice3,hsum3,hcols3⟩ :=
      Actual196TagTwoLastPairPredecessors.actual_pair_before 2 (t-2) K2 e2
        (by decide) (by omega) he2 hp2
    rw [show t-2-1=t-3 by omega] at he3
    simp only [Actual196TagTwoLastPairPredecessors.choices,List.mem_cons,
      List.not_mem_nil,or_false] at hchoice3
    have hg3 : DecimalDigits.carry (columnSum e3 K3) K3=0 := congrArg Spec.grow hchoice3
    have hp3 : columnSum e3 K3 0=1 ∧ columnSum e3 K3 1=8 := by
      have hh := congrArg Spec.prefix hchoice3
      simpa using hh
    rw [hg3] at hsum3
    have hf3 := fit_two_api K3 0 1 8 (columnSum e3 K3)
      (canonical_admissible _ _ _ he3) (by decide) hg3 hp3.1 hp3.2
    obtain ⟨e4,K4,he4,hK4,hchoice4,hsum4,hcols4⟩ :=
      Actual196TagTwoLastPairPredecessors.actual_pair_before 3 (t-3) K3 e3
        (by decide) (by omega) he3 hp3
    rw [show t-3-1=t-4 by omega] at he4
    simp only [Actual196TagTwoLastPairPredecessors.choices,List.mem_cons,
      List.not_mem_nil,or_false] at hchoice4
    rcases hchoice4 with h4seven | h4sixteen
    ·
      have hg4 : DecimalDigits.carry (columnSum e4 K4) K4=1 := congrArg Spec.grow h4seven
      have hp4 : columnSum e4 K4 0=10 ∧ columnSum e4 K4 1=7 := by
        have hh := congrArg Spec.prefix h4seven
        simpa using hh
      rw [hg4] at hsum4
      have hf4 := fit_two_api K4 1 10 7 (columnSum e4 K4)
        (canonical_admissible _ _ _ he4) (by decide) hg4 hp4.1 hp4.2
      have hchain : PhysicalChain (extra 2) [⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
        refine ⟨hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
        · intro i hi
          change i < K4+1 at hi
          exact hcols4 i (by omega)
        · intro i hi
          change i < K3+0 at hi
          exact hcols3 i (by omega)
        · intro i hi
          change i < K2+0 at hi
          exact hcols2 i (by omega)
        · intro i hi
          change i < K1+0 at hi
          exact hcols1 i (by omega)
      have hinit : physicalCells (extra 2) [⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=extraInitial 2 := by
        rw [physical_initials_api _ _ _ hchain]
        change [initialCell 1 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=extraInitial 2
        rw [hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
        rfl
      refine ⟨2,[⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit⟩
      · exact ⟨⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact hK4
        · exact hK3
        · exact hK2
        · exact hK1
    ·
      have hg4 : DecimalDigits.carry (columnSum e4 K4) K4=1 := congrArg Spec.grow h4sixteen
      have hp4 : columnSum e4 K4 0=10 ∧ columnSum e4 K4 1=16 := by
        have hh := congrArg Spec.prefix h4sixteen
        simpa using hh
      rw [hg4] at hsum4
      have hf4 := fit_two_api K4 1 10 16 (columnSum e4 K4)
        (canonical_admissible _ _ _ he4) (by decide) hg4 hp4.1 hp4.2
      have hchain : PhysicalChain (extra 3) [⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
        refine ⟨hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
        · intro i hi
          change i < K4+1 at hi
          exact hcols4 i (by omega)
        · intro i hi
          change i < K3+0 at hi
          exact hcols3 i (by omega)
        · intro i hi
          change i < K2+0 at hi
          exact hcols2 i (by omega)
        · intro i hi
          change i < K1+0 at hi
          exact hcols1 i (by omega)
      have hinit : physicalCells (extra 3) [⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=extraInitial 3 := by
        rw [physical_initials_api _ _ _ hchain]
        change [initialCell 1 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=extraInitial 3
        rw [hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
        rfl
      refine ⟨3,[⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit⟩
      · exact ⟨⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact hK4
        · exact hK3
        · exact hK2
        · exact hK1
  ·
    have hg2 : DecimalDigits.carry (columnSum e2 K2) K2=1 := congrArg Spec.grow h2seven
    have hp2 : columnSum e2 K2 0=14 ∧ columnSum e2 K2 1=7 := by
      have hh := congrArg Spec.prefix h2seven
      simpa using hh
    rw [hg2] at hsum2
    have hf2 := fit_two_api K2 1 14 7 (columnSum e2 K2)
      (canonical_admissible _ _ _ he2) (by decide) hg2 hp2.1 hp2.2
    have hchain : PhysicalChain (extra 0) [⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
      refine ⟨hf2,?_,hf1,?_,True.intro⟩
      · intro i hi
        change i < K2+1 at hi
        exact hcols2 i (by omega)
      · intro i hi
        change i < K1+0 at hi
        exact hcols1 i (by omega)
    have hinit : physicalCells (extra 0) [⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=extraInitial 0 := by
      rw [physical_initials_api _ _ _ hchain]
      change [initialCell 1 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=extraInitial 0
      rw [hp2.1,hp1.1,hp.1]
      rfl
    refine ⟨0,[⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit⟩
    · exact ⟨⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact hK2
      · exact hK1
  ·
    have hg2 : DecimalDigits.carry (columnSum e2 K2) K2=1 := congrArg Spec.grow h2sixteen
    have hp2 : columnSum e2 K2 0=14 ∧ columnSum e2 K2 1=16 := by
      have hh := congrArg Spec.prefix h2sixteen
      simpa using hh
    rw [hg2] at hsum2
    have hf2 := fit_two_api K2 1 14 16 (columnSum e2 K2)
      (canonical_admissible _ _ _ he2) (by decide) hg2 hp2.1 hp2.2
    have hchain : PhysicalChain (extra 1) [⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
      refine ⟨hf2,?_,hf1,?_,True.intro⟩
      · intro i hi
        change i < K2+1 at hi
        exact hcols2 i (by omega)
      · intro i hi
        change i < K1+0 at hi
        exact hcols1 i (by omega)
    have hinit : physicalCells (extra 1) [⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=extraInitial 1 := by
      rw [physical_initials_api _ _ _ hchain]
      change [initialCell 1 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=extraInitial 1
      rw [hp2.1,hp1.1,hp.1]
      rfl
    refine ⟨1,[⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit⟩
    · exact ⟨⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact hK2
      · exact hK1

#print axioms actual_eleven_five_before_four
end Actual196AZeroTagTwoFirstReturnCatalogue
