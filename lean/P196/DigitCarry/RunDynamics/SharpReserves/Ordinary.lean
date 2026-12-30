import P196.DigitCarry.RunDynamics.SharpReserves.Closure

/-! Canonical ordinary bridges and the existing exact palindrome criterion.
All clocks and pair words below are computed from actual ordinary digits. -/

namespace PaperSharpReserves

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets
open OverflowCarryNormalization CarryHistory Lychrel196

theorem ordinary_palindrome_iff (n : Nat) (d q : Nat→Nat) (L : Nat)
    (hc : Canonical n d L) (he : ∀i,i<L→columnSum d L i=q i) :
    Palindrome (step n) ↔ BadWord L q := by
  have hh:=step_palindrome_iff d L hc.1 hc.2.1 hc.2.2.1
  rw [hc.2.2.2] at hh
  rw [hh]
  unfold BadWord
  constructor
  · rintro (h|⟨h0,h⟩)
    · exact Or.inl (fun i hi=>by simpa only [he i hi] using h i hi)
    · exact Or.inr ⟨by simpa only [he 0 hc.1] using h0,
        fun i hi=>by simpa only [he i hi] using h i hi⟩
  · rintro (h|⟨h0,h⟩)
    · exact Or.inl (fun i hi=>by simpa only [he i hi] using h i hi)
    · exact Or.inr ⟨by simpa only [he 0 hc.1] using h0,
        fun i hi=>by simpa only [he i hi] using h i hi⟩

theorem complementary_not_bad (q : Nat→Nat) (L s : Nat)
    (hs : 1≤s) (hb : s≤17) (hn : s≠9)
    (h0 : ∃i,i<L ∧ q i=s) (h1 : ∃j,j<L ∧ q j=18-s) : ¬BadWord L q := by
  obtain ⟨i,hi,hei⟩:=h0
  obtain ⟨j,hj,hej⟩:=h1
  rintro (hl|⟨_,hh⟩)
  · have ha:=hl i hi
    have hc:=hl j hj
    omega
  · have ha:=hh i hi
    have hc:=hh j hj
    omega

theorem ordinary_complementary_safe (n : Nat) (d q : Nat→Nat) (L s : Nat)
    (hc : Canonical n d L) (he : ∀i,i<L→columnSum d L i=q i)
    (hs : 1≤s) (hb : s≤17) (hn : s≠9)
    (h0 : ∃i,i<L ∧ q i=s) (h1 : ∃j,j<L ∧ q j=18-s) : ¬Palindrome (step n) := by
  intro hp
  exact complementary_not_bad q L s hs hb hn h0 h1
    ((ordinary_palindrome_iff n d q L hc he).mp hp)

theorem low_carry_zero (q : Nat→Nat) (L : Nat) (hl : ∀i,i<L→q i≤9)
    (i : Nat) (hi : i≤L) : carry q i=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [carry,ih (by omega)]
    have hh:=hl i (by omega)
    omega

theorem componentwise_possible_iff (q : Nat→Nat) (L : Nat) (ha : Admissible L q)
    (hn : ∀i,i<L→q i≠9) :
    (carry q L=0 ∧ ∀i,i<L→nextColumns q L i=F (q i)) ↔ ∀i,i<L→q i≤8 := by
  constructor
  · intro ⟨hg,he⟩
    exact (componentwise_iff_low q L ha hn hg).mp he
  · intro he
    have hz:=low_carry_zero q L (fun i hi=>by have:=he i hi; omega) L (Nat.le_refl _)
    exact ⟨hz,(componentwise_iff_low q L ha hn hz).mpr he⟩

theorem ordinary_componentwise_palindrome (n : Nat) (d : Nat→Nat) (L : Nat)
    (hc : Canonical n d L) (hn : ∀i,i<L→columnSum d L i≠9)
    (hg : carry (columnSum d L) L=0)
    (he : ∀i,i<L→nextColumns (columnSum d L) L i=F (columnSum d L i)) :
    Palindrome (step n) := by
  have hl:=(componentwise_iff_low _ _ (NormalizationBridge.canonical_admissible n d L hc) hn hg).mp he
  apply (ordinary_palindrome_iff n d (columnSum d L) L hc (fun _ _=>rfl)).mpr
  exact Or.inl (fun i hi=>by have:=hl i hi; omega)

theorem ordinary_core_transport (n : Nat) (d q : Nat→Nat) (L a b s t : Nat)
    (hc : Canonical n d L) (he : ∀i,i<L→columnSum d L i=q i)
    (hb : b≤(iterPairs q L t).1) (hr : Band (iterPairs q L t).2 a b s) :
    ∃e,Canonical (orbit n t) e (iterPairs q L t).1 ∧
      Band (columnSum e (iterPairs q L t).1) a b s := by
  obtain ⟨e,hcan,hrep⟩:=iterPairs_representation n d q L t hc he
  exact ⟨e,hcan,fun i hi hj=>by rw [hrep i (by omega)]; exact hr i hi hj⟩

theorem ordinary_fast_reserve (n : Nat) (d : Nat→Nat) (L a b s t : Nat)
    (hc : Canonical n d L) (hb : b≤L) (hr : Band (columnSum d L) a b s)
    (hs : FastCycle s) (hsize : a+reserveFast t<b) :
    ∃e l r,Canonical (orbit n t) e (L+overflows (columnSum d L) L t) ∧
      l+r≤reserveFast t ∧ a+l<b-r ∧
      Band (columnSum e (L+overflows (columnSum d L) L t)) (a+l) (b-r)
        (P196.Agent3.iterPhase t s) ∧
      (b-a)-reserveFast t≤(b-r)-(a+l) := by
  have ha:=NormalizationBridge.canonical_admissible n d L hc
  obtain ⟨l,r,m,hsel,hbudget,hpos,hband,hlen⟩:=fast_protected_core _ L a b s t ha hb hr hs hsize
  have hw:=iter_width (columnSum d L) L t ha
  obtain ⟨e,hcan,hreal⟩:=ordinary_core_transport n d (columnSum d L) L (a+l) (b-r)
    (P196.Agent3.iterPhase t s) t hc (fun _ _=>rfl) (by omega) hband
  rw [hw] at hcan hreal
  exact ⟨e,l,r,hcan,hbudget,hpos,hreal,hlen⟩

theorem ordinary_six_reserve (n : Nat) (d : Nat→Nat) (L a b s t : Nat)
    (hc : Canonical n d L) (hb : b≤L) (hr : Band (columnSum d L) a b s)
    (hs : SixCycle s) (hsize : a+reserveSix t<b) :
    ∃e l r,Canonical (orbit n t) e (L+overflows (columnSum d L) L t) ∧
      l+r≤reserveSix t ∧ a+l<b-r ∧
      Band (columnSum e (L+overflows (columnSum d L) L t)) (a+l) (b-r)
        (P196.Agent3.iterPhase t s) ∧
      (b-a)-reserveSix t≤(b-r)-(a+l) := by
  have ha:=NormalizationBridge.canonical_admissible n d L hc
  obtain ⟨l,r,m,hsel,hbudget,hpos,hband,hlen⟩:=six_protected_core _ L a b s t ha hb hr hs hsize
  have hw:=iter_width (columnSum d L) L t ha
  obtain ⟨e,hcan,hreal⟩:=ordinary_core_transport n d (columnSum d L) L (a+l) (b-r)
    (P196.Agent3.iterPhase t s) t hc (fun _ _=>rfl) (by omega) hband
  rw [hw] at hcan hreal
  exact ⟨e,l,r,hcan,hbudget,hpos,hreal,hlen⟩

theorem ordinary_pure_complementary_not_closed (n : Nat) (d : Nat→Nat) (L c : Nat)
    (hc : Canonical n d L) (hcl : 1≤c) (hch : c≤8)
    (hp : ∀i,i<L→columnSum d L i=c ∨ columnSum d L i=18-c)
    (hlow : ∃i,i<L ∧ columnSum d L i=c)
    (hhigh : ∃i,i<L ∧ columnSum d L i=18-c)
    (hl : LongRuns (columnSum d L) L) :
    ∃e J i j k,Canonical (step n) e J ∧ i<J ∧ j<J ∧ k<J ∧
      columnSum e J i=2*c ∧ columnSum e J j=18-2*c ∧ columnSum e J k%2=1 ∧
      columnSum e J i≠columnSum e J j ∧ columnSum e J i≠columnSum e J k ∧
      columnSum e J j≠columnSum e J k := by
  obtain ⟨i,j,k,hi,hj,hk,h0,h1,h2,h3,h4,h5⟩:=pure_complementary_not_closed (columnSum d L) L c
    (NormalizationBridge.canonical_admissible n d L hc) hcl hch hp hlow hhigh hl
  obtain ⟨e,hcan,hrep⟩:=representation_next n d (columnSum d L) L hc (fun _ _=>rfl)
  exact ⟨e,nextWidth (columnSum d L) L,i,j,k,hcan,hi,hj,hk,
    by rwa [hrep i hi],by rwa [hrep j hj],by rwa [hrep k hk],
    by rwa [hrep i hi,hrep j hj],by rwa [hrep i hi,hrep k hk],by rwa [hrep j hj,hrep k hk]⟩

end PaperSharpReserves
