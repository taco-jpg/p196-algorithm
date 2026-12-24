import P196.DigitCarry.Centres.ThreeRun.Survivors

/-! Full width-at-least-five escape theorem, before specializing the
existing word normalizer to canonical ordinary integers. -/

namespace PaperThreeRun

open Agent109

def TwoEscape (q : List Nat) : Prop :=
  PalNext q ∨ PalNext (stepWord q) ∨
    5≤runCount (stepWord q) ∨ 5≤runCount (stepWord (stepWord q))

theorem two_escape_of_fold (q v : List Nat) (hf : stepWord q=v)
    (he : Escapes v) : TwoEscape q := by
  rcases he with he | he
  · exact Or.inr (Or.inl (by rwa [hf]))
  · exact Or.inr (Or.inr (Or.inr (by rwa [hf])))

theorem two_escape_of_count (q v : List Nat) (hf : stepWord q=v)
    (he : 5≤runCount v) : TwoEscape q :=
  Or.inr (Or.inr (Or.inl (by rwa [hf])))

theorem lowHigh_two_escape (q : List Nat) (a B U V : Nat)
    (hf : stepWord q=lowHighFold a B U V) (ha : 1≤a) (ha8 : a≤8)
    (hw : 5≤2*(U+1)+(V+2)) : TwoEscape q := by
  rcases lowHigh_count_gap a B U V with hc | hc
  · exact two_escape_of_fold q _ hf (lowHigh_second_escape a B U V ha ha8 hw hc)
  · exact two_escape_of_count q _ hf hc

theorem high_two_escape (q : List Nat) (A B U V : Nat)
    (hf : stepWord q=highFold A B U V) (hA : 1≤A) (hA9 : A≤9)
    (hw : 5≤2*(U+1)+(V+1)) : TwoEscape q := by
  rcases high_count_gap A B U V (by omega) with hc | hc
  · exact two_escape_of_fold q _ hf (high_second_escape A B U V hA hA9 hw hc)
  · exact two_escape_of_count q _ hf hc

/-- All seven carry regimes, with the exact u=1, v=1 and v=2 boundary
cases included. Distinctness of the two labels is not needed for this result. -/
theorem three_escape (a b u v : Nat) (ha : 1≤a) (ha18 : a≤18) (hb18 : b≤18)
    (hu : 0<u) (hv : 0<v) (hw : 5≤2*u+v) : TwoEscape (three a b u v) := by
  obtain ⟨U,rfl⟩ : ∃ U,u=U+1 := ⟨u-1,by omega⟩
  obtain ⟨V,rfl⟩ : ∃ V,v=V+1 := ⟨v-1,by omega⟩
  by_cases ha8 : a≤8
  · by_cases hb9 : b≤9
    · exact Or.inl (low_three_pal a b (U+1) (V+1) (by omega) hb9)
    · have hb : b-10+10=b := by omega
      cases V with
      | zero =>
        have hf := fold_case_II_one a (b-10) U ha8 (by omega)
        rw [hb] at hf
        exact two_escape_of_count _ _ hf (by
          rw [count_lowHigh_one a (b-10) U (by omega)]
          omega)
      | succ V =>
        have hf := fold_case_II a (b-10) U V ha8 (by omega)
        rw [hb] at hf
        exact lowHigh_two_escape _ a (b-10) U V hf ha ha8 (by omega)
  · by_cases ha9 : a=9
    · subst a
      by_cases hb9 : b≤9
      · exact Or.inl (low_three_pal 9 b (U+1) (V+1) (by decide) hb9)
      · have hf := fold_case_IV (b-9) U V (by omega) (by omega)
        rw [show b-9+9=b by omega] at hf
        exact two_escape_of_count _ _ hf (neutralHigh_escape (b-9) U V (by omega) (by omega) hw)
    · have hA : 1≤a-9 := by omega
      have hA9 : a-9≤9 := by omega
      have haEq : a-9+9=a := by omega
      by_cases hb8 : b≤8
      · have hf := fold_case_V (a-9) b U V hA hA9 hb8
        rw [haEq] at hf
        exact high_two_escape _ (a-9) b U V hf hA hA9 hw
      · by_cases hb9 : b=9
        · subst b
          have hf := fold_case_VI (a-9) U V hA hA9
          rw [haEq] at hf
          exact high_two_escape _ (a-9) 0 U V hf hA hA9 hw
        · have hf := fold_case_VII (a-9) (b-9) U V hA hA9 (by omega) (by omega)
          rw [haEq,show b-9+9=b by omega] at hf
          exact high_two_escape _ (a-9) (b-9) U V hf hA hA9 hw

theorem one_escape (a L : Nat) (ha : 1≤a) (ha18 : a≤18) (hL : 5≤L) :
    TwoEscape (List.replicate L a) := by
  by_cases ha9 : a≤9
  · exact Or.inl (low_one_pal a L ha9)
  · have hf := fold_one_high (a-9) (L-1) (by omega) (by omega)
    rw [show a-9+9=a by omega,show L-1+1=L by omega] at hf
    exact two_escape_of_fold _ _ hf (ridge_escape (a-9) (L-1) (by omega) (by omega) (by omega))

/-- The paper's complete finite-word theorem: only symmetry, bounds,
positive exterior, width and the actual maximal-run count are hypotheses.
No one/three-run template decomposition or carry itinerary is assumed. -/
theorem word_two_step_escape (q : List Nat) (hs : q.reverse=q) (hq : Bounded q)
    (houter : ∀ a, q.head?=some a → 0<a) (hwidth : 5≤q.length) (hc : runCount q≤3) :
    TwoEscape q := by
  have hne : q≠[] := by intro he; rw [he] at hwidth; simp at hwidth
  rcases symmetric_small_shape q hne hs (by omega) with
    ⟨a,L,hL,rfl⟩ | ⟨a,b,u,v,hu,hv,hab,rfl⟩
  · have ha : 0<a := houter a (by simp [List.head?_replicate,show L≠0 by omega])
    have ha18 : a≤18 := hq a (by simp [List.mem_replicate,show L≠0 by omega])
    have hL5 : 5≤L := by simpa using hwidth
    exact one_escape a L (by omega) ha18 hL5
  · have ha : 0<a := houter a (by
      simp [three,List.head?_append,List.head?_replicate,show u≠0 by omega])
    have ha18 : a≤18 := hq a (by simp [three,List.mem_replicate,show u≠0 by omega])
    have hb18 : b≤18 := hq b (by simp [three,List.mem_replicate,show v≠0 by omega])
    rw [three_length] at hwidth
    exact three_escape a b u v (by omega) ha18 hb18 hu hv hwidth

end PaperThreeRun
