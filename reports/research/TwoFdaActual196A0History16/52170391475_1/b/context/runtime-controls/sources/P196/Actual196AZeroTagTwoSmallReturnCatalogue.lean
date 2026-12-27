import P196.Actual196AZeroTagTwoFourteenActual
import P196.Actual196AZeroTagTwoSmallReturnFinite
import P196.Actual196SmallPairPredecessors

/-! The actual chronological catalogue behind a [16,10] row.
Every selected row remains canonical at its exact preceding time.
Only the three specified oldest rows use the accepted W3 theorem.
The finite return obstruction is applied separately. -/

namespace Actual196AZeroTagTwoSmallReturnCatalogue

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196AZeroTagTwoFourteenActual Actual196AZeroTagTwoSmallReturnFinite
open Actual196SmallPairPredecessors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The list is chronological and ends immediately before time t. -/
def CanonicalRows (t : Nat) : List Row → Prop
  | [] => True
  | q::qs =>
      (∃ d : Nat → Nat,
        Canonical (orbit 196 (t-(qs.length+1))) d q.width ∧
        q.coefficients=columnSum d q.width) ∧
      CanonicalRows t qs

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3=[q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

theorem chain_input_append (qs us : List Row) (out : Nat → Nat) :
    chainInput (qs++us) out=chainInput qs (chainInput us out) := by
  cases qs <;> rfl

theorem physical_chain_append (rs ts : List Spec) (qs us : List Row)
    (out : Nat → Nat)
    (ha : PhysicalChain rs qs (chainInput us out))
    (hb : PhysicalChain ts us out) :
    PhysicalChain (rs++ts) (qs++us) out := by
  induction rs generalizing qs with
  | nil =>
      cases qs with
      | nil => exact hb
      | cons q qs => cases ha
  | cons r rs ih =>
      cases qs with
      | nil => cases ha
      | cons q qs =>
          obtain ⟨hfit,hlink,hrest⟩ := ha
          refine ⟨hfit,?_,ih qs hrest⟩
          intro i hi
          exact (hlink i hi).trans (congrFun (chain_input_append qs us out).symm i)

theorem physical_cells_append (rs ts : List Spec) (qs us : List Row)
    (out : Nat → Nat) (i : Nat)
    (ha : PhysicalChain rs qs (chainInput us out)) :
    physicalCells (rs++ts) (qs++us) i=
      physicalCells rs qs i++physicalCells ts us i := by
  induction rs generalizing qs with
  | nil =>
      cases qs with
      | nil => rfl
      | cons q qs => cases ha
  | cons r rs ih =>
      cases qs with
      | nil => cases ha
      | cons q qs =>
          obtain ⟨_hfit,_hlink,hrest⟩ := ha
          change _ :: physicalCells (rs++ts) (qs++us) i =
            _ :: (physicalCells rs qs i++physicalCells ts us i)
          rw [ih qs hrest]

/-- A finite catalogue of genuine earlier canonical rows. The oldest
coefficient is also retained as the input to every later physical scan. -/
theorem actual_older_catalogue (t L : Nat) (d : Nat → Nat)
    (ht : 109≤t) (hcan : Canonical (orbit 196 t) d L)
    (hp : columnSum d L 0=16 ∧ columnSum d L 1=10) :
    ∃ (k : Nat) (qs : List Row),
      k≤12 ∧ qs≠[] ∧ CanonicalRows t qs ∧
      PhysicalChain (older k) qs (columnSum d L) ∧
      (∀ q∈qs,28≤q.width) ∧
      physicalCells (older k) qs 1=olderInitial k ∧
      (∀ i,Allowed k i (chainInput qs (columnSum d L) i)) := by
  obtain ⟨e1,K1,he1,hK1,hchoice1,hsum1,hcols1⟩ :=
    actual_pair_before 0 t L d (by decide) (by omega) hcan hp
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice1
  have hg1 : DecimalDigits.carry (columnSum e1 K1) K1=0 := congrArg Spec.grow hchoice1
  have hp1 : columnSum e1 K1 0=8 ∧ columnSum e1 K1 1=5 := by
    have hh := congrArg Spec.prefix hchoice1
    simpa using hh
  rw [hg1] at hsum1
  have hf1 := fit_two_api K1 0 8 5 (columnSum e1 K1)
    (canonical_admissible _ _ _ he1) (by decide) hg1 hp1.1 hp1.2
  obtain ⟨e2,K2,he2,hK2,hchoice2,hsum2,hcols2⟩ :=
    actual_pair_before 1 (t-1) K1 e1 (by decide) (by omega) he1 hp1
  rw [show t-1-1=t-2 by omega] at he2
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice2
  have hg2 : DecimalDigits.carry (columnSum e2 K2) K2=0 := congrArg Spec.grow hchoice2
  have hp2 : columnSum e2 K2 0=4 ∧ columnSum e2 K2 1=2 := by
    have hh := congrArg Spec.prefix hchoice2
    simpa using hh
  rw [hg2] at hsum2
  have hf2 := fit_two_api K2 0 4 2 (columnSum e2 K2)
    (canonical_admissible _ _ _ he2) (by decide) hg2 hp2.1 hp2.2
  obtain ⟨e3,K3,he3,hK3,hchoice3,hsum3,hcols3⟩ :=
    actual_pair_before 2 (t-2) K2 e2 (by decide) (by omega) he2 hp2
  rw [show t-2-1=t-3 by omega] at he3
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice3
  have hg3 : DecimalDigits.carry (columnSum e3 K3) K3=0 := congrArg Spec.grow hchoice3
  have hp3 : columnSum e3 K3 0=2 ∧ columnSum e3 K3 1=1 := by
    have hh := congrArg Spec.prefix hchoice3
    simpa using hh
  rw [hg3] at hsum3
  have hf3 := fit_two_api K3 0 2 1 (columnSum e3 K3)
    (canonical_admissible _ _ _ he3) (by decide) hg3 hp3.1 hp3.2
  obtain ⟨e4,K4,he4,hK4,hchoice4,hsum4,hcols4⟩ :=
    actual_pair_before 3 (t-3) K3 e3 (by decide) (by omega) he3 hp3
  rw [show t-3-1=t-4 by omega] at he4
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice4
  rcases hchoice4 with hc4_0 | hc4_1
  ·
    have hg4 : DecimalDigits.carry (columnSum e4 K4) K4=0 := congrArg Spec.grow hc4_0
    have hp4 : columnSum e4 K4 0=1 ∧ columnSum e4 K4 1=0 := by
      have hh := congrArg Spec.prefix hc4_0
      simpa using hh
    rw [hg4] at hsum4
    have hf4 := fit_two_api K4 0 1 0 (columnSum e4 K4)
      (canonical_admissible _ _ _ he4) (by decide) hg4 hp4.1 hp4.2
    obtain ⟨e5,K5,he5,hK5,hchoice5,hsum5,hcols5⟩ :=
      actual_pair_before 4 (t-4) K4 e4 (by decide) (by omega) he4 hp4
    rw [show t-4-1=t-5 by omega] at he5
    simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice5
    have hg5 : DecimalDigits.carry (columnSum e5 K5) K5=1 := congrArg Spec.grow hchoice5
    have hp5 : columnSum e5 K5 0=10 ∧ columnSum e5 K5 1=9 := by
      have hh := congrArg Spec.prefix hchoice5
      simpa using hh
    rw [hg5] at hsum5
    have hf5 := fit_two_api K5 1 10 9 (columnSum e5 K5)
      (canonical_admissible _ _ _ he5) (by decide) hg5 hp5.1 hp5.2
    obtain ⟨e6,K6,he6,hK6,hchoice6,hsum6,hcols6⟩ :=
      actual_pair_before 5 (t-5) K5 e5 (by decide) (by omega) he5 hp5
    rw [show t-5-1=t-6 by omega] at he6
    simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice6
    rcases hchoice6 with hc6_0 | hc6_1
    ·
      have hg6 : DecimalDigits.carry (columnSum e6 K6) K6=0 := congrArg Spec.grow hc6_0
      have hp6 : columnSum e6 K6 0=5 ∧ columnSum e6 K6 1=4 := by
        have hh := congrArg Spec.prefix hc6_0
        simpa using hh
      rw [hg6] at hsum6
      have hf6 := fit_two_api K6 0 5 4 (columnSum e6 K6)
        (canonical_admissible _ _ _ he6) (by decide) hg6 hp6.1 hp6.2
      have hchain : PhysicalChain (older 1) [⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
        refine ⟨hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
        · intro i hi
          change i < K6 + 0 at hi
          exact hcols6 i (by omega)
        · intro i hi
          change i < K5 + 1 at hi
          exact hcols5 i (by omega)
        · intro i hi
          change i < K4 + 0 at hi
          exact hcols4 i (by omega)
        · intro i hi
          change i < K3 + 0 at hi
          exact hcols3 i (by omega)
        · intro i hi
          change i < K2 + 0 at hi
          exact hcols2 i (by omega)
        · intro i hi
          change i < K1 + 0 at hi
          exact hcols1 i (by omega)
      have hinit : physicalCells (older 1) [⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 1 := by
        rw [physical_initials_api _ _ _ hchain]
        change [initialCell 0 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 1
        rw [hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
        rfl
      refine ⟨1,[⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
      · exact ⟨⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hK6
        · exact hK5
        · exact hK4
        · exact hK3
        · exact hK2
        · exact hK1
      · intro i
        by_cases hi : i=2
        · subst i
          change Agent124.Forward.Mem Agent124.FwdW3.fset [5,4,columnSum e6 K6 2]
          have hm := (ForwardPrefix.late_prefix_mem (t-6) K6 e6 he6 (by omega)).2
          simpa only [prefix_three,hp6.1,hp6.2] using hm
        · simp [Allowed,hi]
    ·
      have hg6 : DecimalDigits.carry (columnSum e6 K6) K6=1 := congrArg Spec.grow hc6_1
      have hp6 : columnSum e6 K6 0=9 ∧ columnSum e6 K6 1=9 := by
        have hh := congrArg Spec.prefix hc6_1
        simpa using hh
      rw [hg6] at hsum6
      have hf6 := fit_two_api K6 1 9 9 (columnSum e6 K6)
        (canonical_admissible _ _ _ he6) (by decide) hg6 hp6.1 hp6.2
      obtain ⟨e7,K7,he7,hK7,hchoice7,hsum7,hcols7⟩ :=
        actual_pair_before 6 (t-6) K6 e6 (by decide) (by omega) he6 hp6
      rw [show t-6-1=t-7 by omega] at he7
      simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice7
      rcases hchoice7 with hc7_0 | hc7_1 | hc7_2 | hc7_3
      ·
        have hg7 : DecimalDigits.carry (columnSum e7 K7) K7=0 := congrArg Spec.grow hc7_0
        have hp7 : columnSum e7 K7 0=4 ∧ columnSum e7 K7 1=9 := by
          have hh := congrArg Spec.prefix hc7_0
          simpa using hh
        rw [hg7] at hsum7
        have hf7 := fit_two_api K7 0 4 9 (columnSum e7 K7)
          (canonical_admissible _ _ _ he7) (by decide) hg7 hp7.1 hp7.2
        obtain ⟨e8,K8,he8,hK8,hchoice8,hsum8,hcols8⟩ :=
          actual_pair_before 7 (t-7) K7 e7 (by decide) (by omega) he7 hp7
        rw [show t-7-1=t-8 by omega] at he8
        simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice8
        rcases hchoice8 with hc8_0 | hc8_1 | hc8_2
        ·
          have hg8 : DecimalDigits.carry (columnSum e8 K8) K8=0 := congrArg Spec.grow hc8_0
          have hp8 : columnSum e8 K8 0=2 ∧ columnSum e8 K8 1=4 := by
            have hh := congrArg Spec.prefix hc8_0
            simpa using hh
          rw [hg8] at hsum8
          have hf8 := fit_two_api K8 0 2 4 (columnSum e8 K8)
            (canonical_admissible _ _ _ he8) (by decide) hg8 hp8.1 hp8.2
          obtain ⟨e9,K9,he9,hK9,hchoice9,hsum9,hcols9⟩ :=
            actual_pair_before 9 (t-8) K8 e8 (by decide) (by omega) he8 hp8
          rw [show t-8-1=t-9 by omega] at he9
          simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice9
          rcases hchoice9 with hc9_0 | hc9_1 | hc9_2
          ·
            have hg9 : DecimalDigits.carry (columnSum e9 K9) K9=0 := congrArg Spec.grow hc9_0
            have hp9 : columnSum e9 K9 0=1 ∧ columnSum e9 K9 1=2 := by
              have hh := congrArg Spec.prefix hc9_0
              simpa using hh
            rw [hg9] at hsum9
            have hf9 := fit_two_api K9 0 1 2 (columnSum e9 K9)
              (canonical_admissible _ _ _ he9) (by decide) hg9 hp9.1 hp9.2
            obtain ⟨e10,K10,he10,hK10,hchoice10,hsum10,hcols10⟩ :=
              actual_pair_before 11 (t-9) K9 e9 (by decide) (by omega) he9 hp9
            rw [show t-9-1=t-10 by omega] at he10
            simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice10
            rcases hchoice10 with hc10_0 | hc10_1
            ·
              have hg10 : DecimalDigits.carry (columnSum e10 K10) K10=1 := congrArg Spec.grow hc10_0
              have hp10 : columnSum e10 K10 0=10 ∧ columnSum e10 K10 1=1 := by
                have hh := congrArg Spec.prefix hc10_0
                simpa using hh
              rw [hg10] at hsum10
              have hf10 := fit_two_api K10 1 10 1 (columnSum e10 K10)
                (canonical_admissible _ _ _ he10) (by decide) hg10 hp10.1 hp10.2
              have hchain : PhysicalChain (older 11) [⟨K10,columnSum e10 K10⟩,⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
                refine ⟨hf10,?_,hf9,?_,hf8,?_,hf7,?_,hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
                · intro i hi
                  change i < K10 + 1 at hi
                  exact hcols10 i (by omega)
                · intro i hi
                  change i < K9 + 0 at hi
                  exact hcols9 i (by omega)
                · intro i hi
                  change i < K8 + 0 at hi
                  exact hcols8 i (by omega)
                · intro i hi
                  change i < K7 + 0 at hi
                  exact hcols7 i (by omega)
                · intro i hi
                  change i < K6 + 1 at hi
                  exact hcols6 i (by omega)
                · intro i hi
                  change i < K5 + 1 at hi
                  exact hcols5 i (by omega)
                · intro i hi
                  change i < K4 + 0 at hi
                  exact hcols4 i (by omega)
                · intro i hi
                  change i < K3 + 0 at hi
                  exact hcols3 i (by omega)
                · intro i hi
                  change i < K2 + 0 at hi
                  exact hcols2 i (by omega)
                · intro i hi
                  change i < K1 + 0 at hi
                  exact hcols1 i (by omega)
              have hinit : physicalCells (older 11) [⟨K10,columnSum e10 K10⟩,⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 11 := by
                rw [physical_initials_api _ _ _ hchain]
                change [initialCell 1 (columnSum e10 K10 0) (columnSum e9 K9 0),initialCell 0 (columnSum e9 K9 0) (columnSum e8 K8 0),initialCell 0 (columnSum e8 K8 0) (columnSum e7 K7 0),initialCell 0 (columnSum e7 K7 0) (columnSum e6 K6 0),initialCell 1 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 11
                rw [hp10.1,hp9.1,hp8.1,hp7.1,hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
                rfl
              refine ⟨11,[⟨K10,columnSum e10 K10⟩,⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
              · exact ⟨⟨e10,he10,rfl⟩,⟨e9,he9,rfl⟩,⟨e8,he8,rfl⟩,⟨e7,he7,rfl⟩,⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
              · intro q hq
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hK10
                · exact hK9
                · exact hK8
                · exact hK7
                · exact hK6
                · exact hK5
                · exact hK4
                · exact hK3
                · exact hK2
                · exact hK1
              · intro i
                simp [Allowed]
            ·
              have hg10 : DecimalDigits.carry (columnSum e10 K10) K10=1 := congrArg Spec.grow hc10_1
              have hp10 : columnSum e10 K10 0=10 ∧ columnSum e10 K10 1=10 := by
                have hh := congrArg Spec.prefix hc10_1
                simpa using hh
              rw [hg10] at hsum10
              have hf10 := fit_two_api K10 1 10 10 (columnSum e10 K10)
                (canonical_admissible _ _ _ he10) (by decide) hg10 hp10.1 hp10.2
              have hchain : PhysicalChain (older 12) [⟨K10,columnSum e10 K10⟩,⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
                refine ⟨hf10,?_,hf9,?_,hf8,?_,hf7,?_,hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
                · intro i hi
                  change i < K10 + 1 at hi
                  exact hcols10 i (by omega)
                · intro i hi
                  change i < K9 + 0 at hi
                  exact hcols9 i (by omega)
                · intro i hi
                  change i < K8 + 0 at hi
                  exact hcols8 i (by omega)
                · intro i hi
                  change i < K7 + 0 at hi
                  exact hcols7 i (by omega)
                · intro i hi
                  change i < K6 + 1 at hi
                  exact hcols6 i (by omega)
                · intro i hi
                  change i < K5 + 1 at hi
                  exact hcols5 i (by omega)
                · intro i hi
                  change i < K4 + 0 at hi
                  exact hcols4 i (by omega)
                · intro i hi
                  change i < K3 + 0 at hi
                  exact hcols3 i (by omega)
                · intro i hi
                  change i < K2 + 0 at hi
                  exact hcols2 i (by omega)
                · intro i hi
                  change i < K1 + 0 at hi
                  exact hcols1 i (by omega)
              have hinit : physicalCells (older 12) [⟨K10,columnSum e10 K10⟩,⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 12 := by
                rw [physical_initials_api _ _ _ hchain]
                change [initialCell 1 (columnSum e10 K10 0) (columnSum e9 K9 0),initialCell 0 (columnSum e9 K9 0) (columnSum e8 K8 0),initialCell 0 (columnSum e8 K8 0) (columnSum e7 K7 0),initialCell 0 (columnSum e7 K7 0) (columnSum e6 K6 0),initialCell 1 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 12
                rw [hp10.1,hp9.1,hp8.1,hp7.1,hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
                rfl
              refine ⟨12,[⟨K10,columnSum e10 K10⟩,⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
              · exact ⟨⟨e10,he10,rfl⟩,⟨e9,he9,rfl⟩,⟨e8,he8,rfl⟩,⟨e7,he7,rfl⟩,⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
              · intro q hq
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hK10
                · exact hK9
                · exact hK8
                · exact hK7
                · exact hK6
                · exact hK5
                · exact hK4
                · exact hK3
                · exact hK2
                · exact hK1
              · intro i
                simp [Allowed]
          ·
            have hg9 : DecimalDigits.carry (columnSum e9 K9) K9=1 := congrArg Spec.grow hc9_1
            have hp9 : columnSum e9 K9 0=11 ∧ columnSum e9 K9 1=2 := by
              have hh := congrArg Spec.prefix hc9_1
              simpa using hh
            rw [hg9] at hsum9
            have hf9 := fit_two_api K9 1 11 2 (columnSum e9 K9)
              (canonical_admissible _ _ _ he9) (by decide) hg9 hp9.1 hp9.2
            have hchain : PhysicalChain (older 6) [⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
              refine ⟨hf9,?_,hf8,?_,hf7,?_,hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
              · intro i hi
                change i < K9 + 1 at hi
                exact hcols9 i (by omega)
              · intro i hi
                change i < K8 + 0 at hi
                exact hcols8 i (by omega)
              · intro i hi
                change i < K7 + 0 at hi
                exact hcols7 i (by omega)
              · intro i hi
                change i < K6 + 1 at hi
                exact hcols6 i (by omega)
              · intro i hi
                change i < K5 + 1 at hi
                exact hcols5 i (by omega)
              · intro i hi
                change i < K4 + 0 at hi
                exact hcols4 i (by omega)
              · intro i hi
                change i < K3 + 0 at hi
                exact hcols3 i (by omega)
              · intro i hi
                change i < K2 + 0 at hi
                exact hcols2 i (by omega)
              · intro i hi
                change i < K1 + 0 at hi
                exact hcols1 i (by omega)
            have hinit : physicalCells (older 6) [⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 6 := by
              rw [physical_initials_api _ _ _ hchain]
              change [initialCell 1 (columnSum e9 K9 0) (columnSum e8 K8 0),initialCell 0 (columnSum e8 K8 0) (columnSum e7 K7 0),initialCell 0 (columnSum e7 K7 0) (columnSum e6 K6 0),initialCell 1 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 6
              rw [hp9.1,hp8.1,hp7.1,hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
              rfl
            refine ⟨6,[⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
            · exact ⟨⟨e9,he9,rfl⟩,⟨e8,he8,rfl⟩,⟨e7,he7,rfl⟩,⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
            · intro q hq
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hK9
              · exact hK8
              · exact hK7
              · exact hK6
              · exact hK5
              · exact hK4
              · exact hK3
              · exact hK2
              · exact hK1
            · intro i
              simp [Allowed]
          ·
            have hg9 : DecimalDigits.carry (columnSum e9 K9) K9=1 := congrArg Spec.grow hc9_2
            have hp9 : columnSum e9 K9 0=11 ∧ columnSum e9 K9 1=11 := by
              have hh := congrArg Spec.prefix hc9_2
              simpa using hh
            rw [hg9] at hsum9
            have hf9 := fit_two_api K9 1 11 11 (columnSum e9 K9)
              (canonical_admissible _ _ _ he9) (by decide) hg9 hp9.1 hp9.2
            have hchain : PhysicalChain (older 7) [⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
              refine ⟨hf9,?_,hf8,?_,hf7,?_,hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
              · intro i hi
                change i < K9 + 1 at hi
                exact hcols9 i (by omega)
              · intro i hi
                change i < K8 + 0 at hi
                exact hcols8 i (by omega)
              · intro i hi
                change i < K7 + 0 at hi
                exact hcols7 i (by omega)
              · intro i hi
                change i < K6 + 1 at hi
                exact hcols6 i (by omega)
              · intro i hi
                change i < K5 + 1 at hi
                exact hcols5 i (by omega)
              · intro i hi
                change i < K4 + 0 at hi
                exact hcols4 i (by omega)
              · intro i hi
                change i < K3 + 0 at hi
                exact hcols3 i (by omega)
              · intro i hi
                change i < K2 + 0 at hi
                exact hcols2 i (by omega)
              · intro i hi
                change i < K1 + 0 at hi
                exact hcols1 i (by omega)
            have hinit : physicalCells (older 7) [⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 7 := by
              rw [physical_initials_api _ _ _ hchain]
              change [initialCell 1 (columnSum e9 K9 0) (columnSum e8 K8 0),initialCell 0 (columnSum e8 K8 0) (columnSum e7 K7 0),initialCell 0 (columnSum e7 K7 0) (columnSum e6 K6 0),initialCell 1 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 7
              rw [hp9.1,hp8.1,hp7.1,hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
              rfl
            refine ⟨7,[⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
            · exact ⟨⟨e9,he9,rfl⟩,⟨e8,he8,rfl⟩,⟨e7,he7,rfl⟩,⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
            · intro q hq
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hK9
              · exact hK8
              · exact hK7
              · exact hK6
              · exact hK5
              · exact hK4
              · exact hK3
              · exact hK2
              · exact hK1
            · intro i
              simp [Allowed]
        ·
          have hg8 : DecimalDigits.carry (columnSum e8 K8) K8=1 := congrArg Spec.grow hc8_1
          have hp8 : columnSum e8 K8 0=13 ∧ columnSum e8 K8 1=5 := by
            have hh := congrArg Spec.prefix hc8_1
            simpa using hh
          rw [hg8] at hsum8
          have hf8 := fit_two_api K8 1 13 5 (columnSum e8 K8)
            (canonical_admissible _ _ _ he8) (by decide) hg8 hp8.1 hp8.2
          have hchain : PhysicalChain (older 4) [⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
            refine ⟨hf8,?_,hf7,?_,hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
            · intro i hi
              change i < K8 + 1 at hi
              exact hcols8 i (by omega)
            · intro i hi
              change i < K7 + 0 at hi
              exact hcols7 i (by omega)
            · intro i hi
              change i < K6 + 1 at hi
              exact hcols6 i (by omega)
            · intro i hi
              change i < K5 + 1 at hi
              exact hcols5 i (by omega)
            · intro i hi
              change i < K4 + 0 at hi
              exact hcols4 i (by omega)
            · intro i hi
              change i < K3 + 0 at hi
              exact hcols3 i (by omega)
            · intro i hi
              change i < K2 + 0 at hi
              exact hcols2 i (by omega)
            · intro i hi
              change i < K1 + 0 at hi
              exact hcols1 i (by omega)
          have hinit : physicalCells (older 4) [⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 4 := by
            rw [physical_initials_api _ _ _ hchain]
            change [initialCell 1 (columnSum e8 K8 0) (columnSum e7 K7 0),initialCell 0 (columnSum e7 K7 0) (columnSum e6 K6 0),initialCell 1 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 4
            rw [hp8.1,hp7.1,hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
            rfl
          refine ⟨4,[⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
          · exact ⟨⟨e8,he8,rfl⟩,⟨e7,he7,rfl⟩,⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hK8
            · exact hK7
            · exact hK6
            · exact hK5
            · exact hK4
            · exact hK3
            · exact hK2
            · exact hK1
          · intro i
            simp [Allowed]
        ·
          have hg8 : DecimalDigits.carry (columnSum e8 K8) K8=1 := congrArg Spec.grow hc8_2
          have hp8 : columnSum e8 K8 0=13 ∧ columnSum e8 K8 1=14 := by
            have hh := congrArg Spec.prefix hc8_2
            simpa using hh
          rw [hg8] at hsum8
          have hf8 := fit_two_api K8 1 13 14 (columnSum e8 K8)
            (canonical_admissible _ _ _ he8) (by decide) hg8 hp8.1 hp8.2
          have hchain : PhysicalChain (older 5) [⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
            refine ⟨hf8,?_,hf7,?_,hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
            · intro i hi
              change i < K8 + 1 at hi
              exact hcols8 i (by omega)
            · intro i hi
              change i < K7 + 0 at hi
              exact hcols7 i (by omega)
            · intro i hi
              change i < K6 + 1 at hi
              exact hcols6 i (by omega)
            · intro i hi
              change i < K5 + 1 at hi
              exact hcols5 i (by omega)
            · intro i hi
              change i < K4 + 0 at hi
              exact hcols4 i (by omega)
            · intro i hi
              change i < K3 + 0 at hi
              exact hcols3 i (by omega)
            · intro i hi
              change i < K2 + 0 at hi
              exact hcols2 i (by omega)
            · intro i hi
              change i < K1 + 0 at hi
              exact hcols1 i (by omega)
          have hinit : physicalCells (older 5) [⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 5 := by
            rw [physical_initials_api _ _ _ hchain]
            change [initialCell 1 (columnSum e8 K8 0) (columnSum e7 K7 0),initialCell 0 (columnSum e7 K7 0) (columnSum e6 K6 0),initialCell 1 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 5
            rw [hp8.1,hp7.1,hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
            rfl
          refine ⟨5,[⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
          · exact ⟨⟨e8,he8,rfl⟩,⟨e7,he7,rfl⟩,⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hK8
            · exact hK7
            · exact hK6
            · exact hK5
            · exact hK4
            · exact hK3
            · exact hK2
            · exact hK1
          · intro i
            simp [Allowed]
      ·
        have hg7 : DecimalDigits.carry (columnSum e7 K7) K7=0 := congrArg Spec.grow hc7_1
        have hp7 : columnSum e7 K7 0=4 ∧ columnSum e7 K7 1=14 := by
          have hh := congrArg Spec.prefix hc7_1
          simpa using hh
        rw [hg7] at hsum7
        have hf7 := fit_two_api K7 0 4 14 (columnSum e7 K7)
          (canonical_admissible _ _ _ he7) (by decide) hg7 hp7.1 hp7.2
        obtain ⟨e8,K8,he8,hK8,hchoice8,hsum8,hcols8⟩ :=
          actual_pair_before 8 (t-7) K7 e7 (by decide) (by omega) he7 hp7
        rw [show t-7-1=t-8 by omega] at he8
        simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice8
        have hg8 : DecimalDigits.carry (columnSum e8 K8) K8=0 := congrArg Spec.grow hchoice8
        have hp8 : columnSum e8 K8 0=2 ∧ columnSum e8 K8 1=7 := by
          have hh := congrArg Spec.prefix hchoice8
          simpa using hh
        rw [hg8] at hsum8
        have hf8 := fit_two_api K8 0 2 7 (columnSum e8 K8)
          (canonical_admissible _ _ _ he8) (by decide) hg8 hp8.1 hp8.2
        obtain ⟨e9,K9,he9,hK9,hchoice9,hsum9,hcols9⟩ :=
          actual_pair_before 10 (t-8) K8 e8 (by decide) (by omega) he8 hp8
        rw [show t-8-1=t-9 by omega] at he9
        simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hchoice9
        rcases hchoice9 with hc9_0 | hc9_1 | hc9_2
        ·
          have hg9 : DecimalDigits.carry (columnSum e9 K9) K9=0 := congrArg Spec.grow hc9_0
          have hp9 : columnSum e9 K9 0=1 ∧ columnSum e9 K9 1=3 := by
            have hh := congrArg Spec.prefix hc9_0
            simpa using hh
          rw [hg9] at hsum9
          have hf9 := fit_two_api K9 0 1 3 (columnSum e9 K9)
            (canonical_admissible _ _ _ he9) (by decide) hg9 hp9.1 hp9.2
          have hchain : PhysicalChain (older 8) [⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
            refine ⟨hf9,?_,hf8,?_,hf7,?_,hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
            · intro i hi
              change i < K9 + 0 at hi
              exact hcols9 i (by omega)
            · intro i hi
              change i < K8 + 0 at hi
              exact hcols8 i (by omega)
            · intro i hi
              change i < K7 + 0 at hi
              exact hcols7 i (by omega)
            · intro i hi
              change i < K6 + 1 at hi
              exact hcols6 i (by omega)
            · intro i hi
              change i < K5 + 1 at hi
              exact hcols5 i (by omega)
            · intro i hi
              change i < K4 + 0 at hi
              exact hcols4 i (by omega)
            · intro i hi
              change i < K3 + 0 at hi
              exact hcols3 i (by omega)
            · intro i hi
              change i < K2 + 0 at hi
              exact hcols2 i (by omega)
            · intro i hi
              change i < K1 + 0 at hi
              exact hcols1 i (by omega)
          have hinit : physicalCells (older 8) [⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 8 := by
            rw [physical_initials_api _ _ _ hchain]
            change [initialCell 0 (columnSum e9 K9 0) (columnSum e8 K8 0),initialCell 0 (columnSum e8 K8 0) (columnSum e7 K7 0),initialCell 0 (columnSum e7 K7 0) (columnSum e6 K6 0),initialCell 1 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 8
            rw [hp9.1,hp8.1,hp7.1,hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
            rfl
          refine ⟨8,[⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
          · exact ⟨⟨e9,he9,rfl⟩,⟨e8,he8,rfl⟩,⟨e7,he7,rfl⟩,⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hK9
            · exact hK8
            · exact hK7
            · exact hK6
            · exact hK5
            · exact hK4
            · exact hK3
            · exact hK2
            · exact hK1
          · intro i
            by_cases hi : i=2
            · subst i
              change Agent124.Forward.Mem Agent124.FwdW3.fset [1,3,columnSum e9 K9 2]
              have hm := (ForwardPrefix.late_prefix_mem (t-9) K9 e9 he9 (by omega)).2
              simpa only [prefix_three,hp9.1,hp9.2] using hm
            · simp [Allowed,hi]
        ·
          have hg9 : DecimalDigits.carry (columnSum e9 K9) K9=1 := congrArg Spec.grow hc9_1
          have hp9 : columnSum e9 K9 0=11 ∧ columnSum e9 K9 1=5 := by
            have hh := congrArg Spec.prefix hc9_1
            simpa using hh
          rw [hg9] at hsum9
          have hf9 := fit_two_api K9 1 11 5 (columnSum e9 K9)
            (canonical_admissible _ _ _ he9) (by decide) hg9 hp9.1 hp9.2
          have hchain : PhysicalChain (older 9) [⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
            refine ⟨hf9,?_,hf8,?_,hf7,?_,hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
            · intro i hi
              change i < K9 + 1 at hi
              exact hcols9 i (by omega)
            · intro i hi
              change i < K8 + 0 at hi
              exact hcols8 i (by omega)
            · intro i hi
              change i < K7 + 0 at hi
              exact hcols7 i (by omega)
            · intro i hi
              change i < K6 + 1 at hi
              exact hcols6 i (by omega)
            · intro i hi
              change i < K5 + 1 at hi
              exact hcols5 i (by omega)
            · intro i hi
              change i < K4 + 0 at hi
              exact hcols4 i (by omega)
            · intro i hi
              change i < K3 + 0 at hi
              exact hcols3 i (by omega)
            · intro i hi
              change i < K2 + 0 at hi
              exact hcols2 i (by omega)
            · intro i hi
              change i < K1 + 0 at hi
              exact hcols1 i (by omega)
          have hinit : physicalCells (older 9) [⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 9 := by
            rw [physical_initials_api _ _ _ hchain]
            change [initialCell 1 (columnSum e9 K9 0) (columnSum e8 K8 0),initialCell 0 (columnSum e8 K8 0) (columnSum e7 K7 0),initialCell 0 (columnSum e7 K7 0) (columnSum e6 K6 0),initialCell 1 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 9
            rw [hp9.1,hp8.1,hp7.1,hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
            rfl
          refine ⟨9,[⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
          · exact ⟨⟨e9,he9,rfl⟩,⟨e8,he8,rfl⟩,⟨e7,he7,rfl⟩,⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hK9
            · exact hK8
            · exact hK7
            · exact hK6
            · exact hK5
            · exact hK4
            · exact hK3
            · exact hK2
            · exact hK1
          · intro i
            simp [Allowed]
        ·
          have hg9 : DecimalDigits.carry (columnSum e9 K9) K9=1 := congrArg Spec.grow hc9_2
          have hp9 : columnSum e9 K9 0=11 ∧ columnSum e9 K9 1=14 := by
            have hh := congrArg Spec.prefix hc9_2
            simpa using hh
          rw [hg9] at hsum9
          have hf9 := fit_two_api K9 1 11 14 (columnSum e9 K9)
            (canonical_admissible _ _ _ he9) (by decide) hg9 hp9.1 hp9.2
          have hchain : PhysicalChain (older 10) [⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
            refine ⟨hf9,?_,hf8,?_,hf7,?_,hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
            · intro i hi
              change i < K9 + 1 at hi
              exact hcols9 i (by omega)
            · intro i hi
              change i < K8 + 0 at hi
              exact hcols8 i (by omega)
            · intro i hi
              change i < K7 + 0 at hi
              exact hcols7 i (by omega)
            · intro i hi
              change i < K6 + 1 at hi
              exact hcols6 i (by omega)
            · intro i hi
              change i < K5 + 1 at hi
              exact hcols5 i (by omega)
            · intro i hi
              change i < K4 + 0 at hi
              exact hcols4 i (by omega)
            · intro i hi
              change i < K3 + 0 at hi
              exact hcols3 i (by omega)
            · intro i hi
              change i < K2 + 0 at hi
              exact hcols2 i (by omega)
            · intro i hi
              change i < K1 + 0 at hi
              exact hcols1 i (by omega)
          have hinit : physicalCells (older 10) [⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 10 := by
            rw [physical_initials_api _ _ _ hchain]
            change [initialCell 1 (columnSum e9 K9 0) (columnSum e8 K8 0),initialCell 0 (columnSum e8 K8 0) (columnSum e7 K7 0),initialCell 0 (columnSum e7 K7 0) (columnSum e6 K6 0),initialCell 1 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 10
            rw [hp9.1,hp8.1,hp7.1,hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
            rfl
          refine ⟨10,[⟨K9,columnSum e9 K9⟩,⟨K8,columnSum e8 K8⟩,⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
          · exact ⟨⟨e9,he9,rfl⟩,⟨e8,he8,rfl⟩,⟨e7,he7,rfl⟩,⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hK9
            · exact hK8
            · exact hK7
            · exact hK6
            · exact hK5
            · exact hK4
            · exact hK3
            · exact hK2
            · exact hK1
          · intro i
            by_cases hi : i=2
            · subst i
              change Agent124.Forward.Mem Agent124.FwdW3.fset [11,14,columnSum e9 K9 2]
              have hm := (ForwardPrefix.late_prefix_mem (t-9) K9 e9 he9 (by omega)).2
              simpa only [prefix_three,hp9.1,hp9.2] using hm
            · simp [Allowed,hi]
      ·
        have hg7 : DecimalDigits.carry (columnSum e7 K7) K7=1 := congrArg Spec.grow hc7_2
        have hp7 : columnSum e7 K7 0=18 ∧ columnSum e7 K7 1=0 := by
          have hh := congrArg Spec.prefix hc7_2
          simpa using hh
        rw [hg7] at hsum7
        have hf7 := fit_two_api K7 1 18 0 (columnSum e7 K7)
          (canonical_admissible _ _ _ he7) (by decide) hg7 hp7.1 hp7.2
        have hchain : PhysicalChain (older 2) [⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
          refine ⟨hf7,?_,hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
          · intro i hi
            change i < K7 + 1 at hi
            exact hcols7 i (by omega)
          · intro i hi
            change i < K6 + 1 at hi
            exact hcols6 i (by omega)
          · intro i hi
            change i < K5 + 1 at hi
            exact hcols5 i (by omega)
          · intro i hi
            change i < K4 + 0 at hi
            exact hcols4 i (by omega)
          · intro i hi
            change i < K3 + 0 at hi
            exact hcols3 i (by omega)
          · intro i hi
            change i < K2 + 0 at hi
            exact hcols2 i (by omega)
          · intro i hi
            change i < K1 + 0 at hi
            exact hcols1 i (by omega)
        have hinit : physicalCells (older 2) [⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 2 := by
          rw [physical_initials_api _ _ _ hchain]
          change [initialCell 1 (columnSum e7 K7 0) (columnSum e6 K6 0),initialCell 1 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 2
          rw [hp7.1,hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
          rfl
        refine ⟨2,[⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
        · exact ⟨⟨e7,he7,rfl⟩,⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hK7
          · exact hK6
          · exact hK5
          · exact hK4
          · exact hK3
          · exact hK2
          · exact hK1
        · intro i
          simp [Allowed]
      ·
        have hg7 : DecimalDigits.carry (columnSum e7 K7) K7=1 := congrArg Spec.grow hc7_3
        have hp7 : columnSum e7 K7 0=18 ∧ columnSum e7 K7 1=9 := by
          have hh := congrArg Spec.prefix hc7_3
          simpa using hh
        rw [hg7] at hsum7
        have hf7 := fit_two_api K7 1 18 9 (columnSum e7 K7)
          (canonical_admissible _ _ _ he7) (by decide) hg7 hp7.1 hp7.2
        have hchain : PhysicalChain (older 3) [⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
          refine ⟨hf7,?_,hf6,?_,hf5,?_,hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
          · intro i hi
            change i < K7 + 1 at hi
            exact hcols7 i (by omega)
          · intro i hi
            change i < K6 + 1 at hi
            exact hcols6 i (by omega)
          · intro i hi
            change i < K5 + 1 at hi
            exact hcols5 i (by omega)
          · intro i hi
            change i < K4 + 0 at hi
            exact hcols4 i (by omega)
          · intro i hi
            change i < K3 + 0 at hi
            exact hcols3 i (by omega)
          · intro i hi
            change i < K2 + 0 at hi
            exact hcols2 i (by omega)
          · intro i hi
            change i < K1 + 0 at hi
            exact hcols1 i (by omega)
        have hinit : physicalCells (older 3) [⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 3 := by
          rw [physical_initials_api _ _ _ hchain]
          change [initialCell 1 (columnSum e7 K7 0) (columnSum e6 K6 0),initialCell 1 (columnSum e6 K6 0) (columnSum e5 K5 0),initialCell 1 (columnSum e5 K5 0) (columnSum e4 K4 0),initialCell 0 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 3
          rw [hp7.1,hp6.1,hp5.1,hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
          rfl
        refine ⟨3,[⟨K7,columnSum e7 K7⟩,⟨K6,columnSum e6 K6⟩,⟨K5,columnSum e5 K5⟩,⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
        · exact ⟨⟨e7,he7,rfl⟩,⟨e6,he6,rfl⟩,⟨e5,he5,rfl⟩,⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hK7
          · exact hK6
          · exact hK5
          · exact hK4
          · exact hK3
          · exact hK2
          · exact hK1
        · intro i
          simp [Allowed]
  ·
    have hg4 : DecimalDigits.carry (columnSum e4 K4) K4=1 := congrArg Spec.grow hc4_1
    have hp4 : columnSum e4 K4 0=11 ∧ columnSum e4 K4 1=9 := by
      have hh := congrArg Spec.prefix hc4_1
      simpa using hh
    rw [hg4] at hsum4
    have hf4 := fit_two_api K4 1 11 9 (columnSum e4 K4)
      (canonical_admissible _ _ _ he4) (by decide) hg4 hp4.1 hp4.2
    have hchain : PhysicalChain (older 0) [⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] (columnSum d L) := by
      refine ⟨hf4,?_,hf3,?_,hf2,?_,hf1,?_,True.intro⟩
      · intro i hi
        change i < K4 + 1 at hi
        exact hcols4 i (by omega)
      · intro i hi
        change i < K3 + 0 at hi
        exact hcols3 i (by omega)
      · intro i hi
        change i < K2 + 0 at hi
        exact hcols2 i (by omega)
      · intro i hi
        change i < K1 + 0 at hi
        exact hcols1 i (by omega)
    have hinit : physicalCells (older 0) [⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩] 1=olderInitial 0 := by
      rw [physical_initials_api _ _ _ hchain]
      change [initialCell 1 (columnSum e4 K4 0) (columnSum e3 K3 0),initialCell 0 (columnSum e3 K3 0) (columnSum e2 K2 0),initialCell 0 (columnSum e2 K2 0) (columnSum e1 K1 0),initialCell 0 (columnSum e1 K1 0) (columnSum d L 0)]=olderInitial 0
      rw [hp4.1,hp3.1,hp2.1,hp1.1,hp.1]
      rfl
    refine ⟨0,[⟨K4,columnSum e4 K4⟩,⟨K3,columnSum e3 K3⟩,⟨K2,columnSum e2 K2⟩,⟨K1,columnSum e1 K1⟩],by decide,by simp,?_,hchain,?_,hinit,?_⟩
    · exact ⟨⟨e4,he4,rfl⟩,⟨e3,he3,rfl⟩,⟨e2,he2,rfl⟩,⟨e1,he1,rfl⟩,True.intro⟩
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact hK4
      · exact hK3
      · exact hK2
      · exact hK1
    · intro i
      simp [Allowed]

#print axioms actual_older_catalogue

end Actual196AZeroTagTwoSmallReturnCatalogue
