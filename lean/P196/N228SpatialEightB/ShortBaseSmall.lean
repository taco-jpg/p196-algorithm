import P196.N228SpatialEightB.ShortBaseCover
import P196.N228SpatialEightB.ShortBase012
import P196.N228SpatialEightB.ShortBases.Width3Cut0
import P196.N228SpatialEightB.ShortBases.Width3Cut1
import P196.N228SpatialEightB.ShortBases.Width3Cut2
import P196.N228SpatialEightB.ShortBases.Width3Cut3

/-! Exact full-root base cases of widths0 through3. No graph-domain
membership is needed for these cases; every bounded root is enumerated. -/
namespace N228SpatialEightB
open ShortBases
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem short_three_check : ∀ (s : Fin 4) (a b c : Fin 19),
    rightRunB 8 0 s.val [a.val,b.val,c.val]=false := by
  intro s a b c
  have hs : s.val=0 ∨ s.val=1 ∨ s.val=2 ∨ s.val=3 := by omega
  rcases hs with hs | hs | hs | hs
  · simpa only [hs] using cut0_width3_check a b c
  · simpa only [hs] using cut1_width3_check a b c
  · simpa only [hs] using cut2_width3_check a b c
  · simpa only [hs] using cut3_width3_check a b c

private theorem short_list_cases (Q : List Nat) (h : Q.length≤3) :
    Q=[] ∨ (∃ a,Q=[a]) ∨ (∃ a b,Q=[a,b]) ∨ (∃ a b c,Q=[a,b,c]) := by
  cases Q with
  | nil => exact Or.inl rfl
  | cons a Q =>
    cases Q with
    | nil => exact Or.inr (Or.inl ⟨a,rfl⟩)
    | cons b Q =>
      cases Q with
      | nil => exact Or.inr (Or.inr (Or.inl ⟨a,b,rfl⟩))
      | cons c Q =>
        cases Q with
        | nil => exact Or.inr (Or.inr (Or.inr ⟨a,b,c,rfl⟩))
        | cons d Q => simp only [List.length_cons] at h; omega

theorem no_right_caps228_width_le_three (R : Nat → List Nat) (s : Nat)
    (hs : s<4) (hn : (R 0).length≤3) : ¬RightCaps228 R s := by
  intro h
  have hb := rightCaps228_free_bound R s h 0 (by decide)
  refine no_right_caps228_of_root_check R s ?_ h
  rcases short_list_cases (R 0) hn with hq | ⟨a,hq⟩ | ⟨a,b,hq⟩ | ⟨a,b,c,hq⟩
  · rw [hq]
    exact short_zero_check ⟨s,hs⟩
  · have ha : a<19 := by have hh := hb a (by rw [hq]; simp); omega
    rw [hq]
    exact short_one_check ⟨s,hs⟩ ⟨a,ha⟩
  · have ha : a<19 := by have hh := hb a (by rw [hq]; simp); omega
    have hbb : b<19 := by have hh := hb b (by rw [hq]; simp); omega
    rw [hq]
    exact short_two_check ⟨s,hs⟩ ⟨a,ha⟩ ⟨b,hbb⟩
  · have ha : a<19 := by have hh := hb a (by rw [hq]; simp); omega
    have hbb : b<19 := by have hh := hb b (by rw [hq]; simp); omega
    have hc : c<19 := by have hh := hb c (by rw [hq]; simp); omega
    rw [hq]
    exact short_three_check ⟨s,hs⟩ ⟨a,ha⟩ ⟨b,hbb⟩ ⟨c,hc⟩

#print axioms short_three_check
#print axioms no_right_caps228_width_le_three
end N228SpatialEightB
