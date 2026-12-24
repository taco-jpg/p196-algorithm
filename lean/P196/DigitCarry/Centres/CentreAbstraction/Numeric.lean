import P196.DigitCarry.Centres.CentreAbstraction.Actual

namespace PaperCentreAbstraction

open DecimalDigits FoldedDecimal PaperLowCenters

/-- An edge means an actual ordinary addition between positive canonical
integers. The source and successor may have arbitrary exterior digits. -/
def ConcreteEdge (s t : State) : Prop :=
  ∃ n d e L K, Canonical n d L ∧ Canonical (Lychrel196.step n) e K ∧
    Matches s L (columnSum d L) ∧ Matches t K (columnSum e K)

theorem canonical_matches_iff (s : State) (n : Nat) (d e : Nat → Nat) (L K : Nat)
    (hd : Canonical n d L) (he : Canonical n e K) :
    Matches s L (columnSum d L) ↔ Matches s K (columnSum e K) := by
  have hL := DecimalQuantitativeMass.decimalLength_of_canonical n d L hd
  have hK := DecimalQuantitativeMass.decimalLength_of_canonical n e K he
  have hLK : L = K := hL.symm.trans hK
  clear hL hK
  subst K
  have hv := value_injective d e L hd.2.1 he.2.1 (hd.2.2.2.trans he.2.2.2.symm)
  apply matches_congr s L _ _ hd.1
  intro i hi
  simp only [columnSum, reflected, hv i hi, hv (L-1-i) (by omega)]

theorem numeric_transition_sound (s t : State) (h : ConcreteEdge s t) : Edge s t := by
  rcases h with ⟨n,d,e,L,K,hd,he,hs,ht⟩
  have ha := NormalizationBridge.canonical_admissible n d L hd
  obtain ⟨f,hf,hr⟩ := representation_next n d (columnSum d L) L hd (fun _ _ => rfl)
  have hm := (canonical_matches_iff t (Lychrel196.step n) e f K
    (nextWidth (columnSum d L) L) he hf).mp ht
  have hm' := (matches_congr t _ _ _ hf.1 hr).mp hm
  exact transition_sound _ _ ha s t hs hm'

theorem concrete_of_word (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (s t : State) (hs : Matches s L q)
    (ht : Matches t (nextWidth q L) (nextColumns q L)) : ConcreteEdge s t := by
  obtain ⟨n,d,_,hd,hr⟩ := valid_word_realizable q L ha.1 ha.2.1
    ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  obtain ⟨e,he,hr'⟩ := representation_next n d q L hd hr
  exact ⟨n,d,e,L,nextWidth q L,hd,he,
    (matches_congr s L _ _ ha.1 hr).mpr hs,
    (matches_congr t _ _ _ he.1 hr').mpr ht⟩

def Safe (s : State) : Prop := 10 ≤ coeff s ∧ coeff s ≠ 11
instance (s : State) : Decidable (Safe s) := inferInstanceAs (Decidable (_ ∧ _))

def UniversallySafe (s : State) : Prop :=
  ∀ n d L, Canonical n d L → Matches s L (columnSum d L) →
    ¬ Lychrel196.Palindrome (Lychrel196.step n)

theorem safe_word (s : State) (L : Nat) (q : Nat → Nat) (hL : 0 < L)
    (hs : Safe s) (hm : Matches s L q) : ¬ BadWord L q := by
  have hi := center_index L hL
  intro hb
  rcases hb with hb | ⟨_,hb⟩
  · have h := hb _ hi
    change center q L ≤ 9 at h
    rw [hm.2] at h
    have hlo := hs.1
    omega
  · have h := hb _ hi
    change center q L = 0 ∨ center q L = 11 at h
    rw [hm.2] at h
    rcases hs with ⟨hs,hne⟩
    omega

theorem safe_universal (s : State) (hs : Safe s) : UniversallySafe s := by
  intro n d L hc hm hp
  have hb := (step_palindrome_iff d L hc.1 hc.2.1 hc.2.2.1).mp
    (by simpa only [hc.2.2.2] using hp)
  exact safe_word s L _ hc.1 hs hm hb

theorem bad_word_counterexample (s : State) (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hm : Matches s L q) (hb : BadWord L q) :
    ∃ n d, 0 < n ∧ Canonical n d L ∧ Matches s L (columnSum d L) ∧
      Lychrel196.Palindrome (Lychrel196.step n) := by
  obtain ⟨n,d,hn,hd,hr⟩ := valid_word_realizable q L ha.1 ha.2.1
    ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  refine ⟨n,d,hn,hd,(matches_congr s L _ _ ha.1 hr).mpr hm,?_⟩
  rw [←hd.2.2.2]
  apply (step_palindrome_iff d L hd.1 hd.2.1 hd.2.2.1).mpr
  rcases hb with hb | ⟨hz,hb⟩
  · exact Or.inl (fun i hi => by rw [hr i hi]; exact hb i hi)
  · exact Or.inr ⟨by rw [hr 0 ha.1]; exact hz,
      fun i hi => by rw [hr i hi]; exact hb i hi⟩

end PaperCentreAbstraction
