import P196.DigitCarry.Centres.LowCenters.Quantitative

/-! REPORT_216 Theorems4--6. Centered maximal blocks are defined on the
actual full folded word. Empty target runs are represented by a failed
central coefficient, not by an arbitrarily selected empty interval. -/

namespace PaperCompanionRuns

open DecimalDigits FoldedDecimal PaperLowCenters RunAncestry

def MaxBlock (q : Nat → Nat) (L : Nat) (P : Nat → Prop) (a : Nat) : Prop :=
  2*a < L ∧ (∀ i, a ≤ i → i < L-a → P (q i)) ∧
    (a = 0 ∨ ¬P (q (a-1)))

def Run (q : Nat → Nat) (L s a : Nat) : Prop := MaxBlock q L (fun x => x=s) a

def Length (q : Nat → Nat) (L s r : Nat) : Prop :=
  if r=0 then center q L ≠ s else ∃ a, Run q L s a ∧ r=L-2*a

theorem block_center (q : Nat → Nat) (L : Nat) (P : Nat → Prop) (a : Nat)
    (h : MaxBlock q L P a) : P (center q L) :=
  h.2.1 _ (by have := h.1; omega)
    (by have := h.1; omega)

theorem block_unique (q : Nat → Nat) (L : Nat) (P : Nat → Prop) (a b : Nat)
    (ha : MaxBlock q L P a) (hb : MaxBlock q L P b) : a=b := by
  have h0 := ha.1
  have h1 := hb.1
  by_cases hab : a < b
  · have hx := ha.2.1 (b-1) (by omega) (by omega)
    rcases hb.2.2 with hz | hn
    · omega
    · exact False.elim (hn hx)
  · by_cases hba : b < a
    · have hx := hb.2.1 (a-1) (by omega) (by omega)
      rcases ha.2.2 with hz | hn
      · omega
      · exact False.elim (hn hx)
    · omega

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

theorem maximal_block_exists (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (P : Nat → Prop) (hc : P (center q L)) : ∃ a, MaxBlock q L P a := by
  let B := fun a => 2*a<L ∧ ∀ i, a≤i → i<L-a → P (q i)
  let m := (L-1)/2
  have hL := ha.1
  have hex : ∃ a, B a := by
    refine ⟨m,by dsimp [m]; omega,?_⟩
    intro i hlo hhi
    by_cases he : i=m
    · subst i; exact hc
    · have hi : L-1-i=m := by dsimp [m] at *; omega
      rw [ha.2.2.2.1 i (by omega),hi]
      exact hc
  obtain ⟨a,hb,hmin⟩ := least_nat B hex
  refine ⟨a,hb.1,hb.2,?_⟩
  by_cases hz : a=0
  · exact Or.inl hz
  · right
    intro hp
    have hprev : B (a-1) := by
      refine ⟨by have := hb.1; omega,?_⟩
      intro i hi hj
      by_cases hl : i<a
      · have he : i=a-1 := by omega
        simpa only [he] using hp
      · by_cases hh : i<L-a
        · exact hb.2 i (by omega) hh
        · have he : i=L-a := by have := hb.1; omega
          have he' : L-1-i=a-1 := by have := hb.1; omega
          rw [ha.2.2.2.1 i (by have := hb.1; omega),he']
          exact hp
    have hbad := hmin (a-1) hprev
    omega

theorem run_iff_maximal (q : Nat → Nat) (L s a : Nat) (ha : Admissible L q) :
    Run q L s a ↔ MaximalRun q L s a (L-a) := by
  constructor
  · rintro ⟨hsize,hmem,hleft⟩
    refine ⟨by omega,by omega,hmem,hleft,?_⟩
    rcases hleft with hz | hn
    · left; omega
    · by_cases hz : a=0
      · left; omega
      · right
        intro h
        have hs := ha.2.2.2.1 (L-a) (by omega)
        rw [show L-1-(L-a)=a-1 by omega] at hs
        exact hn (hs.symm.trans h)
  · rintro ⟨hsize,_,hmem,hleft,_⟩
    exact ⟨by omega,hmem,hleft⟩

theorem run_length (q : Nat → Nat) (L s a : Nat) (h : Run q L s a) :
    Length q L s (L-2*a) := by
  have hz : L-2*a ≠ 0 := by have := h.1; omega
  exact (by simpa only [Length,hz,if_false] using (show ∃ b, Run q L s b ∧ L-2*a=L-2*b from ⟨a,h,rfl⟩))

theorem length_unique (q : Nat → Nat) (L s r t : Nat)
    (hr : Length q L s r) (ht : Length q L s t) : r=t := by
  unfold Length at hr ht
  split at hr
  · split at ht
    · omega
    · obtain ⟨a,ha,_⟩ := ht
      exact False.elim (hr (block_center q L (fun x => x=s) a ha))
  · obtain ⟨a,ha,hr⟩ := hr
    split at ht
    · exact False.elim (ht (block_center q L (fun x => x=s) a ha))
    · obtain ⟨b,hb,ht⟩ := ht
      have he := block_unique q L (fun x => x=s) a b ha hb
      omega

theorem length_exists (q : Nat → Nat) (L s : Nat) (ha : Admissible L q) :
    ∃ r, Length q L s r := by
  by_cases he : center q L=s
  · obtain ⟨a,hr⟩ := maximal_block_exists q L ha (fun x => x=s) he
    exact ⟨L-2*a,run_length q L s a hr⟩
  · exact ⟨0,by simpa only [Length,if_true] using he⟩

theorem block_contains (q : Nat → Nat) (L : Nat) (P Q : Nat → Prop) (a b : Nat)
    (ha : MaxBlock q L P a) (hb : MaxBlock q L Q b) (h : ∀ x, P x → Q x) : b≤a := by
  by_cases hle : b≤a
  · exact hle
  · have hx := h _ (ha.2.1 (b-1) (by omega) (by have := ha.1; have := hb.1; omega))
    rcases hb.2.2 with hz | hn
    · omega
    · exact False.elim (hn hx)

end PaperCompanionRuns
