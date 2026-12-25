import P196.Direct196Nongrowth.FutureSixLowSeventh

/-! Arbitrary-width whole-word completions of [11,2,7,9,...,9].
This concerns arbitrary starts, not occurrence on the orbit of196.
No general modulo11 claim is asserted. -/
namespace P196.Direct196Nongrowth.Q1127NineRunCompletion
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

macro "profile_arith" : tactic => `(tactic|
  (
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals (first | rfl | omega | (simp only [or_true, true_or, not_true_eq_false, not_false_eq_true, false_or, or_false] at * <;> omega) | (split at *))
    all_goals omega))

private def q0 (k i : Nat) : Nat :=
  if i=0 ∨ i=2*k+8 then 11 else
  if i=1 ∨ i=2*k+7 then 2 else
  if i=2 ∨ i=2*k+6 then 7 else
  if i=k+4 then 10 else 9
#check q0

private def q1 (k i : Nat) : Nat :=
  if i=0 ∨ i=2*k+9 then 2 else
  if i=1 ∨ i=2*k+8 then 4 else
  if i=3 ∨ i=2*k+6 then 17 else
  if i=k+4 ∨ i=k+5 then 0 else 9
#check q1

private def q2 (k i : Nat) : Nat :=
  if i=0 ∨ i=2*k+9 then 4 else
  if i=3 ∨ i=2*k+6 then 14 else
  if i=k+4 ∨ i=k+5 then 1 else 9
#check q2

private def q3 (k i : Nat) : Nat :=
  if i=3 ∨ i=2*k+6 then 8 else
  if i=k+4 ∨ i=k+5 then 3 else 9
#check q3

private def c0 (k i : Nat) : Nat :=
  if i=1 ∨ i=2*k+9 ∨ (k+5≤i ∧ i≤2*k+6) then 1 else 0
#check c0

private def c1 (k i : Nat) : Nat :=
  if (4≤i ∧ i≤k+4) ∨ (2*k+7≤i ∧ i≤2*k+8) then 1 else 0
#check c1

private def c2 (k i : Nat) : Nat :=
  if (4≤i ∧ i≤k+4) ∨ (2*k+7≤i ∧ i≤2*k+9) then 1 else 0

#check c2

private theorem carry_profile (q c : Nat → Nat) (L : Nat)
    (hzero : c 0=0)
    (hstep : ∀ i : Nat, i<L → c (i+1)=(q i+c i)/10) :
    ∀ i : Nat, i≤L → carry q i=c i := by
  intro i
  induction i with
  | zero => intro _; exact hzero.symm
  | succ i ih =>
    intro hi
    rw [carry,ih (by omega)]
    exact (hstep i (by omega)).symm

#check carry_profile

private theorem carry0 (k i : Nat) (hi : i≤2*k+9) :
    carry (q0 k) i=c0 k i := by
  apply carry_profile (q0 k) (c0 k) (2*k+9) ?_ ?_ i hi
  · simp only [c0]
    profile_arith
  · intro j hj
    simp only [q0,c0]
    profile_arith

#check carry0

private theorem carry1 (k i : Nat) (hi : i≤2*k+10) :
    carry (q1 k) i=c1 k i := by
  apply carry_profile (q1 k) (c1 k) (2*k+10) ?_ ?_ i hi
  · simp only [c1]
    profile_arith
  · intro j hj
    simp only [q1,c1]
    profile_arith

#check carry1

private theorem carry2 (k i : Nat) (hi : i≤2*k+10) :
    carry (q2 k) i=c2 k i := by
  apply carry_profile (q2 k) (c2 k) (2*k+10) ?_ ?_ i hi
  · simp only [c2]
    profile_arith
  · intro j hj
    simp only [q2,c2]
    profile_arith

#check carry2

private theorem carry3 (k i : Nat) (hi : i≤2*k+10) :
    carry (q3 k) i=0 := by
  apply carry_profile (q3 k) (fun _ => 0) (2*k+10) rfl ?_ i hi
  intro j hj
  simp only [q3]
  profile_arith

#check carry3

private theorem end0 (k : Nat) : carry (q0 k) (2*k+9)=1 := by
  rw [carry0 k _ (by omega)]
  simp only [c0]
  profile_arith
#check end0

private theorem end1 (k : Nat) : carry (q1 k) (2*k+10)=0 := by
  rw [carry1 k _ (by omega)]
  simp only [c1]
  profile_arith
#check end1

private theorem end2 (k : Nat) : carry (q2 k) (2*k+10)=0 := by
  rw [carry2 k _ (by omega)]
  simp only [c2]
  profile_arith

#check end2

private theorem sym0 (k i : Nat) (hi : i<2*k+9) :
    q0 k i=q0 k (2*k+9-1-i) := by
  simp only [q0]
  profile_arith
#check sym0

private theorem sym1 (k i : Nat) (hi : i<2*k+10) :
    q1 k i=q1 k (2*k+10-1-i) := by
  simp only [q1]
  profile_arith
#check sym1

private theorem sym2 (k i : Nat) (hi : i<2*k+10) :
    q2 k i=q2 k (2*k+10-1-i) := by
  simp only [q2]
  profile_arith

#check sym2

private theorem next01 (k i : Nat) (hi : i<2*k+10) :
    nextColumns (q0 k) (2*k+9) i=q1 k i := by
  by_cases hz : i=0
  · subst i
    have h := next_column_overflow_outer (q0 k) (2*k+9) (by omega) (end0 k)
    rw [carry0 k 1 (by omega)] at h
    generalize hx : nextColumns (q0 k) (2*k+9) 0=x at h ⊢
    simp only [q0,c0,q1] at h ⊢
    profile_arith
  by_cases hl : i=2*k+9
  · subst i
    have hind : (2*k+9+1)-1-(2*k+9)=0 := by omega
    simp only [nextColumns,end0 k,Nat.one_ne_zero,if_false,columnSum,reflected,hind]
    have heHi : extended (q0 k) (2*k+9) (2*k+9)=1 := by
      simpa only [extended,Nat.lt_irrefl,if_false] using end0 k
    have heLo : extended (q0 k) (2*k+9) 0=1 := by
      have hp : 0<2*k+9 := by omega
      simp only [extended,if_pos hp,output,carry]
      simp [q0]
    simp [heHi,heLo,q1]
  have h := next_column_overflow_interior (q0 k) (2*k+9) i
    (by omega) (by omega) (sym0 k) (end0 k)
  rw [carry0 k (i+1) (by omega),carry0 k (2*k+9-i+1) (by omega),
    carry0 k i (by omega),carry0 k (2*k+9-i) (by omega)] at h
  generalize hx : nextColumns (q0 k) (2*k+9) i=x at h ⊢
  simp only [q0,c0,q1] at h ⊢
  profile_arith

#check next01

private theorem next12 (k i : Nat) (hi : i<2*k+10) :
    nextColumns (q1 k) (2*k+10) i=q2 k i := by
  have h := next_column_no_overflow (q1 k) (2*k+10) i hi (sym1 k) (end1 k)
  rw [carry1 k (i+1) (by omega),carry1 k (2*k+10-i) (by omega),
    carry1 k i (by omega),carry1 k (2*k+10-1-i) (by omega)] at h
  generalize hx : nextColumns (q1 k) (2*k+10) i=x at h ⊢
  simp only [q1,c1,q2] at h ⊢
  profile_arith

#check next12

private theorem next23 (k i : Nat) (hi : i<2*k+10) :
    nextColumns (q2 k) (2*k+10) i=q3 k i := by
  have h := next_column_no_overflow (q2 k) (2*k+10) i hi (sym2 k) (end2 k)
  rw [carry2 k (i+1) (by omega),carry2 k (2*k+10-i) (by omega),
    carry2 k i (by omega),carry2 k (2*k+10-1-i) (by omega)] at h
  generalize hx : nextColumns (q2 k) (2*k+10) i=x at h ⊢
  simp only [q2,c2,q3] at h ⊢
  profile_arith

#check next23

private theorem bad0 (k : Nat) : ¬ BadWord (2*k+9) (q0 k) := by
  rintro (h | ⟨_,h⟩)
  · have hh := h 0 (by omega)
    simp only [q0] at hh
    profile_arith
  · have hh := h 1 (by omega)
    simp only [q0] at hh
    profile_arith
#check bad0

private theorem bad1 (k : Nat) : ¬ BadWord (2*k+10) (q1 k) := by
  rintro (h | ⟨h,_⟩)
  · have hh := h 3 (by omega)
    simp only [q1] at hh
    profile_arith
  · simp only [q1] at h
    profile_arith
#check bad1

private theorem bad2 (k : Nat) : ¬ BadWord (2*k+10) (q2 k) := by
  rintro (h | ⟨h,_⟩)
  · have hh := h 3 (by omega)
    simp only [q2] at hh
    profile_arith
  · simp only [q2] at h
    profile_arith

#check bad2

private theorem next_nonpal (n L : Nat) (d q : Nat → Nat)
    (hd : Canonical n d L)
    (hr : ∀ i : Nat, i<L → columnSum d L i=q i)
    (hb : ¬ BadWord L q) : ¬ Palindrome (step n) := by
  apply representedBy_next_not_palindrome (fun W r => W=L ∧ r=q) ?_ n ?_
  · rintro W r ⟨rfl,rfl⟩
    exact hb
  · exact ⟨L,q,d,hd,hr,rfl,rfl⟩

#check next_nonpal

private theorem uniform_completion (k n : Nat) (d : Nat → Nat)
    (hd : Canonical n d (2*k+9))
    (hr : ∀ i : Nat, i<2*k+9 → columnSum d (2*k+9) i=q0 k i) :
    ∃ e1 e2 e3 : Nat → Nat,
      Canonical (orbit n 1) e1 (2*k+10) ∧
      Canonical (orbit n 2) e2 (2*k+10) ∧
      Canonical (orbit n 3) e3 (2*k+10) ∧
      carry (columnSum d (2*k+9)) (2*k+9)=1 ∧
      carry (columnSum e1 (2*k+10)) (2*k+10)=0 ∧
      carry (columnSum e2 (2*k+10)) (2*k+10)=0 ∧
      carry (columnSum e3 (2*k+10)) (2*k+10)=0 ∧
      (∀ j : Nat, j<4 → ¬ Palindrome (orbit n j)) ∧
      Palindrome (orbit n 4) := by
  have hw0 : nextWidth (q0 k) (2*k+9)=2*k+10 := by
    simp only [nextWidth,end0 k,Nat.one_ne_zero,if_false]
  have hw1 : nextWidth (q1 k) (2*k+10)=2*k+10 := by simp [nextWidth,end1 k]
  have hw2 : nextWidth (q2 k) (2*k+10)=2*k+10 := by simp [nextWidth,end2 k]
  obtain ⟨e1,h1,r1⟩ := representation_next n d (q0 k) (2*k+9) hd hr
  rw [hw0] at h1 r1
  have r1' : ∀ i : Nat, i<2*k+10 → columnSum e1 (2*k+10) i=q1 k i :=
    fun i hi => (r1 i hi).trans (next01 k i hi)
  obtain ⟨e2,h2,r2⟩ := representation_next (step n) e1 (q1 k) (2*k+10) h1 r1'
  rw [hw1] at h2 r2
  have r2' : ∀ i : Nat, i<2*k+10 → columnSum e2 (2*k+10) i=q2 k i :=
    fun i hi => (r2 i hi).trans (next12 k i hi)
  obtain ⟨e3,h3,r3⟩ := representation_next (step (step n)) e2 (q2 k) (2*k+10) h2 r2'
  rw [hw2] at h3 r3
  have r3' : ∀ i : Nat, i<2*k+10 → columnSum e3 (2*k+10) i=q3 k i :=
    fun i hi => (r3 i hi).trans (next23 k i hi)
  have hzero : ¬ Palindrome n := by
    intro hp
    have hpv : Palindrome (value d (2*k+9)) := by simpa only [hd.2.2.2] using hp
    have hs := (palindrome_value_iff d (2*k+9) hd.2.1 (Or.inr hd.2.2.1)).mp hpv 0 hd.1
    have hq := hr 0 hd.1
    simp only [columnSum,reflected,Nat.sub_zero,q0] at hq
    simp only [Nat.sub_zero] at hs
    profile_arith
  have hone := next_nonpal n (2*k+9) d (q0 k) hd hr (bad0 k)
  have htwo := next_nonpal (step n) (2*k+10) e1 (q1 k) h1 r1' (bad1 k)
  have hthree := next_nonpal (step (step n)) (2*k+10) e2 (q2 k) h2 r2' (bad2 k)
  have hfour : Palindrome (step (step (step (step n)))) := by
    rw [←h3.2.2.2]
    apply (step_palindrome_iff e3 (2*k+10) h3.1 h3.2.1 h3.2.2.1).mpr
    left
    intro i hi
    rw [r3' i hi]
    simp only [q3]
    profile_arith
  refine ⟨e1,e2,e3,h1,h2,h3,?_,?_,?_,?_,?_,hfour⟩
  · exact (carry_congr_upto _ _ _ hr _ (by omega)).trans (end0 k)
  · exact (carry_congr_upto _ _ _ r1' _ (by omega)).trans (end1 k)
  · exact (carry_congr_upto _ _ _ r2' _ (by omega)).trans (end2 k)
  · exact (carry_congr_upto _ _ _ r3' _ (by omega)).trans (carry3 k _ (by omega))
  · intro j hj
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · exact hzero
    · exact hone
    · exact htwo
    · exact hthree

#check uniform_completion

theorem arbitrarily_long_nine_completion (k : Nat) :
    ∃ (n : Nat) (d e1 e2 e3 : Nat → Nat),
      Canonical n d (2*k+9) ∧
      [columnSum d (2*k+9) 0,columnSum d (2*k+9) 1,columnSum d (2*k+9) 2]=[11,2,7] ∧
      (∀ i : Nat, 3≤i → i<k+4 → columnSum d (2*k+9) i=9) ∧
      columnSum d (2*k+9) (k+4)=10 ∧
      Canonical (orbit n 1) e1 (2*k+10) ∧
      Canonical (orbit n 2) e2 (2*k+10) ∧
      Canonical (orbit n 3) e3 (2*k+10) ∧
      carry (columnSum d (2*k+9)) (2*k+9)=1 ∧
      carry (columnSum e1 (2*k+10)) (2*k+10)=0 ∧
      carry (columnSum e2 (2*k+10)) (2*k+10)=0 ∧
      carry (columnSum e3 (2*k+10)) (2*k+10)=0 ∧
      (∀ j : Nat, j<4 → ¬ Palindrome (orbit n j)) ∧
      Palindrome (orbit n 4) := by
  have hbound : ∀ i : Nat, i<2*k+9 → q0 k i≤18 := by
    intro i hi
    simp only [q0]
    profile_arith
  have houter : 0<q0 k 0 := by
    simp only [q0]
    profile_arith
  have hcenter : ∀ i : Nat, i<2*k+9 → i=2*k+9-1-i → q0 k i%2=0 := by
    intro i hi he
    simp only [q0]
    profile_arith
  obtain ⟨n,d,_hn,hd,hr⟩ := valid_word_realizable (q0 k) (2*k+9)
    (by omega) houter hbound (sym0 k) hcenter
  obtain ⟨e1,e2,e3,hrest⟩ := uniform_completion k n d hd hr
  refine ⟨n,d,e1,e2,e3,hd,?_,?_,?_,hrest⟩
  · rw [hr 0 (by omega),hr 1 (by omega),hr 2 (by omega)]
    simp only [q0]
    profile_arith
  · intro i hi hlo
    rw [hr i (by omega)]
    simp only [q0]
    profile_arith

  · rw [hr (k+4) (by omega)]
    simp only [q0]
    profile_arith

#check arbitrarily_long_nine_completion

#print axioms arbitrarily_long_nine_completion
end P196.Direct196Nongrowth.Q1127NineRunCompletion
