import P196.Periodic.ReturnConstraints.SaturatedReturn.Digits

/-! Exact forward and backward binary decimal carry streams. -/

namespace PaperTwoEndedBoundary

open DecimalDigits

def reset (q : Nat) : Nat := if 10 ≤ q then 1 else 0

theorem reset_bit (q : Nat) : reset q ≤ 1 := by unfold reset; split <;> omega

theorem carry_reset (q b : Nat) (hq : q ≤ 18) (hb : b ≤ 1) (hn : q ≠ 9) :
    (q+b)/10 = reset q := by unfold reset; split <;> omega

theorem carry_nine (b : Nat) (hb : b ≤ 1) : (9+b)/10=b := by omega

def HasReset (q : Nat → Nat) (i : Nat) : Prop := ∃ j, i ≤ j ∧ q j ≠ 9

private theorem least_nat (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  have h : ∀ n, P n → ∃ a, P a ∧ ∀ m, P m → a ≤ m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hs : ∃ m, m<n ∧ P m
      · obtain ⟨m,hm,hp⟩ := hs
        exact ih m hm hp
      · exact ⟨n,hn,fun m hp => by
          by_cases hle : n≤m
          · exact hle
          · exact False.elim (hs ⟨m,by omega,hp⟩)⟩
  obtain ⟨n,hn⟩ := hex
  exact h n hn

noncomputable def firstReset (q : Nat → Nat) (i : Nat) (h : HasReset q i) : Nat :=
  Classical.choose (least_nat (fun j=>i≤j ∧ q j≠9) h)

theorem firstReset_spec (q : Nat → Nat) (i : Nat) (h : HasReset q i) :
    i ≤ firstReset q i h ∧ q (firstReset q i h) ≠ 9 :=
  (Classical.choose_spec (least_nat (fun j=>i≤j ∧ q j≠9) h)).1

theorem firstReset_min (q : Nat → Nat) (i : Nat) (h : HasReset q i)
    (j : Nat) (hij : i ≤ j) (hj : q j ≠ 9) : firstReset q i h ≤ j :=
  (Classical.choose_spec (least_nat (fun j=>i≤j ∧ q j≠9) h)).2 j ⟨hij,hj⟩

/-- The carry at distance i outgoing toward the leading end. If no inward
reset exists, tau is the unresolved-center bit. In particular i=0 is
the full overflow, and i+1 enters high column i. -/
noncomputable def highCarry (q : Nat → Nat) (tau i : Nat) : Nat := by
  classical
  exact if h : HasReset q i then reset (q (firstReset q i h)) else tau

theorem highCarry_bit (q : Nat → Nat) (tau i : Nat) (ht : tau ≤ 1) :
    highCarry q tau i ≤ 1 := by
  classical
  unfold highCarry
  split
  · exact reset_bit _
  · exact ht

theorem highCarry_at_reset (q : Nat → Nat) (tau i : Nat) (hi : q i ≠ 9) :
    highCarry q tau i = reset (q i) := by
  classical
  have he : HasReset q i := ⟨i,by omega,hi⟩
  have h1 := firstReset_spec q i he
  have h2 := firstReset_min q i he i (by omega) hi
  have hidx : firstReset q i he=i := by omega
  simp only [highCarry,dif_pos he,hidx]

theorem hasReset_nine (q : Nat → Nat) (i : Nat) (hi : q i=9) :
    HasReset q i ↔ HasReset q (i+1) := by
  constructor
  · rintro ⟨j,hj,hr⟩
    have h : i≠j := by
      intro he
      subst j
      exact hr hi
    exact ⟨j,by omega,hr⟩
  · rintro ⟨j,hj,hr⟩
    exact ⟨j,by omega,hr⟩

theorem highCarry_through_nine (q : Nat → Nat) (tau i : Nat) (hi : q i=9) :
    highCarry q tau i=highCarry q tau (i+1) := by
  classical
  by_cases he : HasReset q i
  · have hn := (hasReset_nine q i hi).mp he
    have h0 := firstReset_spec q i he
    have h1 := firstReset_spec q (i+1) hn
    have hpos : i+1 ≤ firstReset q i he := by
      by_cases hh : firstReset q i he=i
      · rw [hh,hi] at h0
        exact False.elim (h0.2 rfl)
      · omega
    have ha := firstReset_min q i he _ (by omega) h1.2
    have hb := firstReset_min q (i+1) hn _ hpos h0.2
    have hh : firstReset q i he=firstReset q (i+1) hn := by omega
    simp only [highCarry,dif_pos he,dif_pos hn,hh]
  · have hn : ¬HasReset q (i+1) := fun h=>he ((hasReset_nine q i hi).mpr h)
    simp only [highCarry,dif_neg he,dif_neg hn]

def High (q r : Nat → Nat) : Prop :=
  (∀ i,r i≤1) ∧ ∀ i,r i=(q i+r (i+1))/10

theorem highCarry_valid (q : Nat → Nat) (tau : Nat)
    (hq : ∀ i,q i≤18) (ht : tau≤1) : High q (highCarry q tau) := by
  refine ⟨fun i=>highCarry_bit q tau i ht,?_⟩
  intro i
  by_cases hi : q i=9
  · rw [highCarry_through_nine q tau i hi,hi,carry_nine _ (highCarry_bit q tau (i+1) ht)]
  · rw [highCarry_at_reset q tau i hi,
      carry_reset _ _ (hq i) (highCarry_bit q tau (i+1) ht) hi]

theorem backward_agree (q p r s : Nat → Nat) (J : Nat)
    (hr : High q r) (hs : High p s) (hq : ∀ i,i<J → q i=p i) (he : r J=s J) :
    ∀ i,i≤J → r i=s i := by
  induction J with
  | zero =>
    intro i hi
    have hz:i=0:=by omega
    subst i
    exact he
  | succ J ih =>
    have hJ : r J=s J := by rw [hr.2 J,hs.2 J,hq J (by omega),he]
    have hh := ih (fun i hi=>hq i (by omega)) hJ
    intro i hi
    by_cases h : i=J+1
    · subst i; exact he
    · exact hh i (by omega)

theorem reset_forces_prefix (q p r s : Nat → Nat) (J : Nat)
    (hq : ∀ i,q i≤18) (hr : High q r) (hs : High p s)
    (heq : ∀ i,i≤J → q i=p i) (hj : q J≠9) :
    ∀ i,i≤J → r i=s i := by
  have hp : p J≤18 := by rw [←heq J (by omega)]; exact hq J
  have hn : p J≠9 := by rw [←heq J (by omega)]; exact hj
  have hJ : r J=s J := by
    rw [hr.2 J,hs.2 J,carry_reset _ _ (hq J) (hr.1 (J+1)) hj,
      carry_reset _ _ hp (hs.1 (J+1)) hn,heq J (by omega)]
  exact backward_agree q p r s J hr hs (fun i hi=>heq i (by omega)) hJ

theorem forward_agree (q p : Nat → Nat) (J : Nat)
    (hq : ∀ i,i<J → q i=p i) : ∀ i,i≤J → carry q i=carry p i := by
  induction J with
  | zero =>
    intro i hi
    have hz:i=0:=by omega
    subst i
    rfl
  | succ J ih =>
    have hh := ih (fun i hi=>hq i (by omega))
    intro i hi
    by_cases he : i=J+1
    · subst i
      rw [carry,carry,hq J (by omega),hh J (by omega)]
    · exact hh i (by omega)

theorem output_agree (q p : Nat → Nat) (J : Nat)
    (hq : ∀ i,i<J → q i=p i) : ∀ i,i<J → output q i=output p i := by
  intro i hi
  rw [output,output,hq i hi,forward_agree q p J hq i (by omega)]

end PaperTwoEndedBoundary
