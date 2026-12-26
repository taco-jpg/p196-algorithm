import P196.DigitCarry.RunDynamics.SharpReserves.Ordinary

/-! The literal source family, in units-first digit order:
`0^r (9-c)^r 9^r c^r`. Its integer has the source's most-significant-first
display `c^r 9^r (9-c)^r 0^r`, with no existential digit realization. -/

namespace PaperSharpReserves

open DecimalDigits FoldedDecimal PaperCompanionRuns PaperBandBudgets
open OverflowCarryNormalization CarryHistory Lychrel196

def familyDigits (c r i : Nat) : Nat :=
  if i<r then 0 else if i<2*r then 9-c else if i<3*r then 9 else c

def familyNumber (c r : Nat) : Nat := value (familyDigits c r) (4*r)

def familyColumns (c r i : Nat) : Nat :=
  if i<r then c else if i<3*r then 18-c else c

theorem family_blocks (c r i : Nat) (hi : i<r) :
    familyDigits c r i=0 ∧ familyDigits c r (r+i)=9-c ∧
      familyDigits c r (2*r+i)=9 ∧ familyDigits c r (3*r+i)=c := by
  simp only [familyDigits,hi,if_true,show ¬r+i<r by omega,if_false,
    show r+i<2*r by omega,show ¬2*r+i<r by omega,
    show ¬2*r+i<2*r by omega,show 2*r+i<3*r by omega,
    show ¬3*r+i<r by omega,show ¬3*r+i<2*r by omega,show ¬3*r+i<3*r by omega]
  trivial

theorem family_digit_bounds (c r i : Nat) (hc : c≤9) : familyDigits c r i≤9 := by
  unfold familyDigits
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem family_lead (c r : Nat) (hr : 0<r) : familyDigits c r (4*r-1)=c := by
  simp only [familyDigits,show ¬4*r-1<r by omega,show ¬4*r-1<2*r by omega,
    show ¬4*r-1<3*r by omega,if_false]

theorem family_canonical (c r : Nat) (hc : 1≤c) (hb : c≤9) (hr : 0<r) :
    Canonical (familyNumber c r) (familyDigits c r) (4*r) := by
  exact ⟨by omega,fun i _=>family_digit_bounds c r i hb,by rw [family_lead c r hr]; omega,rfl⟩

theorem family_positive (c r : Nat) (hc : 1≤c) (hb : c≤9) (hr : 0<r) :
    0<familyNumber c r := by
  exact value_positive _ _ (by omega) (by rw [family_lead c r hr]; omega)

theorem family_columns (c r i : Nat) (hc : c≤9) (hi : i<4*r) :
    columnSum (familyDigits c r) (4*r) i=familyColumns c r i := by
  by_cases h0 : i<r
  · simp only [columnSum,reflected,familyDigits,familyColumns,h0,if_true,
      show ¬4*r-1-i<r by omega,show ¬4*r-1-i<2*r by omega,
      show ¬4*r-1-i<3*r by omega,if_false,Nat.zero_add]
  · by_cases h1 : i<2*r
    · simp only [columnSum,reflected,familyDigits,familyColumns,h0,if_false,h1,
        show i<3*r by omega,show ¬4*r-1-i<r by omega,
        show ¬4*r-1-i<2*r by omega,show 4*r-1-i<3*r by omega,if_true]
      omega
    · by_cases h2 : i<3*r
      · simp only [columnSum,reflected,familyDigits,familyColumns,h0,h1,if_false,h2,
          show ¬4*r-1-i<r by omega,show 4*r-1-i<2*r by omega,if_true]
        omega
      · simp only [columnSum,reflected,familyDigits,familyColumns,h0,h1,h2,if_false,
          show 4*r-1-i<r by omega,if_true,Nat.add_zero]

theorem family_admissible (c r : Nat) (hc : 1≤c) (hb : c≤9) (hr : 0<r) :
    Admissible (4*r) (familyColumns c r) :=
  NormalizationBridge.admissible_congr _ _ _
    (NormalizationBridge.canonical_admissible _ _ _ (family_canonical c r hc hb hr))
    (fun i hi=>family_columns c r i hb hi)

theorem family_initial_bands (c r : Nat) :
    Band (familyColumns c r) 0 r c ∧ Band (familyColumns c r) r (3*r) (18-c) ∧
      Band (familyColumns c r) (3*r) (4*r) c := by
  refine ⟨?_,?_,?_⟩
  · intro i hi hj
    simp [familyColumns,hj]
  · intro i hi hj
    simp [familyColumns,show ¬i<r by omega,hj]
  · intro i hi hj
    simp [familyColumns,show ¬i<r by omega,show ¬i<3*r by omega]

theorem family_initial_nonpalindrome (c r : Nat) (hc : 1≤c) (hb : c≤9) (hr : 0<r) :
    ¬Palindrome (familyNumber c r) := by
  intro hp
  have hcan:=family_canonical c r hc hb hr
  have he:=(palindrome_value_iff (familyDigits c r) (4*r) hcan.2.1 (Or.inr hcan.2.2.1)).mp hp
  have h0:=he 0 (by omega)
  rw [Nat.sub_zero,family_lead c r hr] at h0
  simp only [familyDigits,hr,if_true] at h0
  omega

theorem iter_phase_admissible (s t : Nat) (hs : P196.Agent3.Admissible s) :
    P196.Agent3.Admissible (P196.Agent3.iterPhase t s) := by
  induction t with
  | zero => exact hs
  | succ t ih => rw [iterPhase_succ_right]; exact P196.Agent3.phase_admissible _ ih

theorem iter_complement (s t : Nat) (hs : P196.Agent3.Admissible s) :
    P196.Agent3.iterPhase t (18-s)=18-P196.Agent3.iterPhase t s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterPhase_succ_right,iterPhase_succ_right,ih]
    have hh:=P196.Agent3.complementary_phases _ (iter_phase_admissible s t hs)
    omega

theorem family_stage_safe (c r t : Nat) (hc : 1≤c) (hb : c≤8) (hr : 0<r)
    (h0 : ∃i,i<(iterPairs (familyColumns c r) (4*r) t).1 ∧
      (iterPairs (familyColumns c r) (4*r) t).2 i=P196.Agent3.iterPhase t c)
    (h1 : ∃j,j<(iterPairs (familyColumns c r) (4*r) t).1 ∧
      (iterPairs (familyColumns c r) (4*r) t).2 j=P196.Agent3.iterPhase t (18-c)) :
    ¬Palindrome (orbit (familyNumber c r) (t+1)) := by
  have hs : P196.Agent3.Admissible c := ⟨hc,by omega,by omega⟩
  have ht:=iter_phase_admissible c t hs
  obtain ⟨e,hcan,hrep⟩:=iterPairs_representation (familyNumber c r) (familyDigits c r)
    (familyColumns c r) (4*r) t (family_canonical c r hc (by omega) hr)
    (fun i hi=>family_columns c r i (by omega) hi)
  rw [iter_complement c t hs] at h1
  exact ordinary_complementary_safe _ e _ _ _ hcan hrep ht.1 ht.2.1 ht.2.2 h0 h1

theorem family_fast_cores (r t : Nat) (hr : reserveFast t<r) :
    (∃i,i<(iterPairs (familyColumns 6 r) (4*r) t).1 ∧
      (iterPairs (familyColumns 6 r) (4*r) t).2 i=P196.Agent3.iterPhase t 6) ∧
    (∃j,j<(iterPairs (familyColumns 6 r) (4*r) t).1 ∧
      (iterPairs (familyColumns 6 r) (4*r) t).2 j=P196.Agent3.iterPhase t 12) := by
  have ha:=family_admissible 6 r (by decide) (by decide) (by omega)
  have hw:=iter_width (familyColumns 6 r) (4*r) t ha
  obtain ⟨l0,r0,m0,hsel0,hb0,hpos0,hband0,hlen0⟩:=fast_protected_core _ _ 0 r 6 t ha
    (by omega) (family_initial_bands 6 r).1 (by decide) (by omega)
  obtain ⟨l1,r1,m1,hsel1,hb1,hpos1,hband1,hlen1⟩:=fast_protected_core _ _ r (3*r) 12 t ha
    (by omega) (family_initial_bands 6 r).2.1 (by decide) (by omega)
  exact ⟨⟨0+l0,by omega,hband0 (0+l0) (by omega) hpos0⟩,
    ⟨r+l1,by omega,hband1 (r+l1) (by omega) hpos1⟩⟩

theorem family_six_cores (r t : Nat) (hr : reserveSix t<r) :
    (∃i,i<(iterPairs (familyColumns 2 r) (4*r) t).1 ∧
      (iterPairs (familyColumns 2 r) (4*r) t).2 i=P196.Agent3.iterPhase t 2) ∧
    (∃j,j<(iterPairs (familyColumns 2 r) (4*r) t).1 ∧
      (iterPairs (familyColumns 2 r) (4*r) t).2 j=P196.Agent3.iterPhase t 16) := by
  have ha:=family_admissible 2 r (by decide) (by decide) (by omega)
  have hw:=iter_width (familyColumns 2 r) (4*r) t ha
  obtain ⟨l0,r0,m0,hsel0,hb0,hpos0,hband0,hlen0⟩:=six_protected_core _ _ 0 r 2 t ha
    (by omega) (family_initial_bands 2 r).1 (by decide) (by omega)
  obtain ⟨l1,r1,m1,hsel1,hb1,hpos1,hband1,hlen1⟩:=six_protected_core _ _ r (3*r) 16 t ha
    (by omega) (family_initial_bands 2 r).2.1 (by decide) (by omega)
  exact ⟨⟨0+l0,by omega,hband0 (0+l0) (by omega) hpos0⟩,
    ⟨r+l1,by omega,hband1 (r+l1) (by omega) hpos1⟩⟩

/-- The exact source 3/2 family, including time zero and the final time T+1. -/
theorem family_fast_horizon (r T : Nat) (hr : reserveFast T+1≤r) :
    0<familyNumber 6 r ∧ ∀t,t≤T+1→¬Palindrome (orbit (familyNumber 6 r) t) := by
  refine ⟨family_positive 6 r (by decide) (by decide) (by omega),?_⟩
  intro t ht
  cases t with
  | zero => exact family_initial_nonpalindrome 6 r (by decide) (by decide) (by omega)
  | succ t =>
    have hm:=reserveFast_mono t T (by omega)
    have hh:=family_fast_cores r t (by omega)
    exact family_stage_safe 6 r t (by decide) (by decide) (by omega) hh.1 hh.2

/-- The exact source 5/3 family, with no asserted infinite fixed seed. -/
theorem family_six_horizon (r T : Nat) (hr : reserveSix T+1≤r) :
    0<familyNumber 2 r ∧ ∀t,t≤T+1→¬Palindrome (orbit (familyNumber 2 r) t) := by
  refine ⟨family_positive 2 r (by decide) (by decide) (by omega),?_⟩
  intro t ht
  cases t with
  | zero => exact family_initial_nonpalindrome 2 r (by decide) (by decide) (by omega)
  | succ t =>
    have hm:=reserveSix_mono t T (by omega)
    have hh:=family_six_cores r t (by omega)
    exact family_stage_safe 2 r t (by decide) (by decide) (by omega) hh.1 hh.2

theorem every_finite_horizon (T : Nat) :
    ∃n,0<n ∧ ∀t,t≤T+1→¬Palindrome (orbit n t) :=
  ⟨familyNumber 6 (reserveFast T+1),family_fast_horizon (reserveFast T+1) T (Nat.le_refl _)⟩

end PaperSharpReserves
