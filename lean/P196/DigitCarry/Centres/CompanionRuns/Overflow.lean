import P196.DigitCarry.Centres.CompanionRuns.NoOverflow

namespace PaperCompanionRuns

open DecimalDigits FoldedDecimal PaperLowCenters RunAncestry

/-- Exact equation (4): a maximal centered companion block of length B
produces exactly B-1 central copies of 2a, including B=1 and whole words. -/
theorem overflow_exact (q : Nat → Nat) (L a u : Nat) (ha : Admissible L q)
    (hal : 1≤a) (hah : a≤8) (hb : MaxBlock q L (Companion a) u)
    (hov : carry q L=1) :
    Length (nextColumns q L) (nextWidth q L) (2*a) (L-2*u-1) := by
  have hsize := hb.1
  have hw : nextWidth q L=L+1 := by simp [nextWidth,hov]
  rw [hw]
  by_cases hone : L-2*u=1
  · have hz : L-2*u-1=0 := by omega
    rw [hz]
    simp only [Length,if_true,center,show (L+1-1)/2=u by omega]
    exact companion_outer q L a u ha hal hah hb hov
  · have he : L-2*u-1=L+1-2*(u+1) := by omega
    rw [he]
    apply run_length
    refine ⟨by omega,?_,Or.inr ?_⟩
    · intro i hi hj
      exact companion_interior q L a u i ha hal hah hb hov (by omega) (by omega)
    · simpa only [Nat.add_sub_cancel] using companion_outer q L a u ha hal hah hb hov

theorem companion_exists (q : Nat → Nat) (L s p : Nat) (ha : Admissible L q)
    (hr : Run q L s p) (hn : s≠9) :
    ∃ u, MaxBlock q L (Companion (base s)) u ∧ u≤p := by
  have hc := block_center q L (fun x => x=s) p hr
  have hs : s≤18 := by
    have h := center_bound q L ha
    change center q L=s at hc
    omega
  obtain ⟨u,hb⟩ := maximal_block_exists q L ha (Companion (base s))
    (by change Companion (base s) (center q L); rw [hc]; exact own_companion s hs hn)
  refine ⟨u,hb,block_contains q L (fun x => x=s) (Companion (base s)) p u hr hb ?_⟩
  intro x hx
  rw [hx]
  exact own_companion s hs hn

theorem companion_gain (q : Nat → Nat) (L s p u : Nat) (ha : Admissible L q)
    (hr : Run q L s p) (hn : s≠9) (hb : MaxBlock q L (Companion (base s)) u) :
    u≤p ∧ L-2*u=(L-2*p)+2*(p-u) := by
  have hc := block_center q L (fun x => x=s) p hr
  have hs : s≤18 := by have h := center_bound q L ha; omega
  have hup := block_contains q L (fun x => x=s) (Companion (base s)) p u hr hb
    (fun x hx => by rw [hx]; exact own_companion s hs hn)
  exact ⟨hup,by have := hr.1; omega⟩

theorem other_companion_odd (s x : Nat) (hs : s≤17) (hs0 : 1≤s) (hn : s≠9)
    (he : s%2=0) (hx : Companion (base s) x) (hxs : x≠s) : x%2=1 := by
  have _ := hn
  unfold Companion base kap at hx
  split at hx <;> omega

/-- Strict companion absorption begins with actual odd coefficients on
both sides whenever the current nonextreme bulk symbol is even. -/
theorem strict_absorption_odd (q : Nat → Nat) (L s p u : Nat) (ha : Admissible L q)
    (hr : Run q L s p) (hs0 : 1≤s) (hs : s≤17) (hn : s≠9) (he : s%2=0)
    (hb : MaxBlock q L (Companion (base s)) u) (hg : L-2*p<L-2*u) :
    0<p ∧ q (p-1)%2=1 ∧ q (L-p)%2=1 := by
  have hsize := hr.1
  have hcomp := hb.1
  have hup : u<p := by omega
  have hx := hb.2.1 (p-1) (by omega) (by omega)
  have hxs := hr.2.2.resolve_left (by omega : p≠0)
  have hodd := other_companion_odd s _ hs hs0 hn he hx hxs
  have hsym := ha.2.2.2.1 (L-p) (by omega)
  rw [show L-1-(L-p)=p-1 by omega] at hsym
  exact ⟨by omega,hodd,by rw [hsym]; exact hodd⟩

/-- Both displayed bulk cycles, and entry into their eight symbols after
one step for every nonextreme nonneutral source symbol. -/
theorem bulk_cycles :
    [F 2,F 4,F 8,F 16,F 14,F 10]=[4,8,16,14,10,2] ∧ [F 6,F 12]=[12,6] ∧
    ∀ s : Fin 18, 1≤s.val → s.val≠9 → F s.val ∈ [2,4,6,8,10,12,14,16] := by
  decide

theorem whole_companion_profile (q : Nat → Nat) (L a : Nat) (ha : Admissible L q)
    (hal : 1≤a) (hah : a≤8) (hq : ∀ i, i<L → Companion a (q i))
    (houter : q 0=a+9) :
    carry q L=1 ∧ nextWidth q L=L+1 ∧
      ∀ i, i<L+1 → nextColumns q L i = if i=0 ∨ i=L then a else 2*a := by
  have ht := carry_top q L ha
  have hb := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hov : carry q L=1 := by rw [houter] at ht; omega
  have hblock : MaxBlock q L (Companion a) 0 :=
    ⟨by simpa using ha.1,fun i _ hi => hq i (by omega),Or.inl rfl⟩
  refine ⟨hov,by simp [nextWidth,hov],?_⟩
  intro i hi
  by_cases h0 : i=0
  · subst i
    simp only [true_or,if_true,next_overflow_zero q L ha hov,houter]
    omega
  · by_cases hL : i=L
    · subst i
      simp only [or_true,if_true,next_overflow_top q L ha hov,houter]
      omega
    · simp only [h0,hL,or_self,if_false]
      exact companion_interior q L a 0 i ha hal hah hblock hov (by omega) (by omega)

theorem whole_companion_two_steps (n : Nat) (d : Nat → Nat) (L a : Nat)
    (hc : Canonical n d L) (hal : 1≤a) (hah : a≤4)
    (hq : ∀ i, i<L → Companion a (columnSum d L i)) (ho : columnSum d L 0=a+9) :
    Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step n)) := by
  have ha := NormalizationBridge.canonical_admissible n d L hc
  obtain ⟨_,hw,hfull⟩ := whole_companion_profile (columnSum d L) L a ha hal (by omega) hq ho
  obtain ⟨e,he,hr⟩ := representation_next n d (columnSum d L) L hc (fun _ _ => rfl)
  rw [←he.2.2.2]
  apply (step_palindrome_iff e _ he.1 he.2.1 he.2.2.1).mpr
  left
  intro i hi
  rw [hr i hi,hfull i (by rw [hw] at hi; exact hi)]
  split <;> omega

theorem growing_center_control :
    Lychrel196.step 2119=11231 ∧ Lychrel196.step 11231=24442 ∧
    ¬Lychrel196.Palindrome 11231 ∧ Lychrel196.Palindrome 24442 := by decide

end PaperCompanionRuns
