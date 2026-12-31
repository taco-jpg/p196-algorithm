import P196.CarrySwitchCofinalMaximal

/-! A maximal infinite mask bounds literal realizations outside that mask.
The cutoff applies to every sufficiently late realization with all mask
coordinates simultaneously large, not only to limiting profiles. -/
namespace N152CarrySeparation.CarrySwitchLiteralCutoff
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every coordinate outside the maximal infinite mask has a literal
cutoff, uniformly over all late realizations of the same family. -/
theorem maximal_coordinate_cutoff {d : Nat}
    (R : Nat → Nat → Prop) (x : Nat → Fin d → Nat)
    (p : Fin d → Option Nat) (hDown : Downward R)
    (hp : MaximalProfile R x p) (i : Fin d) :
    ∃ H, ∀ n, H≤n → R H n →
      (∀ j, p j=none → H≤x n j) →
      p i≠none → x n i<H := by
  classical
  by_cases hi : p i=none
  · refine ⟨0,?_⟩
    intro n hn hR hMask hFinite
    exact False.elim (hFinite hi)
  · let S : Nat → Nat → Prop := fun K n =>
      R K n ∧ (∀ j, p j=none → K≤x n j) ∧ K≤x n i
    have hSDown : Downward S := by
      intro A B n hAB h
      refine ⟨hDown A B n hAB h.1,?_,Nat.le_trans hAB h.2.2⟩
      intro j hj
      exact Nat.le_trans hAB (h.2.1 j hj)
    have hNotLive : ¬ Live S := by
      intro hLive
      obtain ⟨r,hr⟩ := live_vector_profile d S x hSDown hLive
      have hrR : Profile R x r := by
        intro K
        obtain ⟨n,hn,hS,hMatch⟩ := hr K
        exact ⟨n,hn,hS.1,hMatch⟩
      have hForced : ∀ j, (∀ K n, S K n → K≤x n j) → r j=none := by
        intro j hLarge
        cases hj : r j with
        | none => rfl
        | some a =>
            obtain ⟨n,hn,hS,hMatch⟩ := hr (a+1)
            have hFixed : x n j=a := by
              simpa only [hj,coordinateMatch] using hMatch j
            have hTooLarge : a+1≤x n j := hLarge (a+1) n hS
            omega
      have hpr : Extends p r := by
        intro j hj
        exact hForced j (fun K n h => h.2.1 j hj)
      have hri : r i=none := hForced i (fun K n h => h.2.2)
      exact hi (hp.2 r hrR hpr i hri)
    change ¬ (∀ K, ∃ n, K≤n ∧ S K n) at hNotLive
    obtain ⟨H,hH⟩ := Classical.not_forall.mp hNotLive
    refine ⟨H,?_⟩
    intro n hn hR hMask hFinite
    by_cases hLarge : H≤x n i
    · exact False.elim (hH ⟨n,hn,hR,hMask,hLarge⟩)
    · omega

private theorem cutoff_on_list {d : Nat}
    (R : Nat → Nat → Prop) (x : Nat → Fin d → Nat)
    (p : Fin d → Option Nat) (hDown : Downward R)
    (hp : MaximalProfile R x p) (as : List (Fin d)) :
    ∃ H, ∀ n, H≤n → R H n →
      (∀ j, p j=none → H≤x n j) →
      ∀ i ∈ as, p i≠none → x n i<H := by
  induction as with
  | nil =>
      refine ⟨0,?_⟩
      intro n hn hR hMask i hi
      exact False.elim (List.not_mem_nil hi)
  | cons i as ih =>
      obtain ⟨A,hA⟩ := ih
      obtain ⟨B,hB⟩ := maximal_coordinate_cutoff R x p hDown hp i
      refine ⟨max A B,?_⟩
      intro n hn hR hMask j hj hFinite
      have hAn : A≤n := Nat.le_trans (Nat.le_max_left A B) hn
      have hBn : B≤n := Nat.le_trans (Nat.le_max_right A B) hn
      have hRA : R A n := hDown A (max A B) n (Nat.le_max_left A B) hR
      have hRB : R B n := hDown B (max A B) n (Nat.le_max_right A B) hR
      have hMaskA : ∀ k, p k=none → A≤x n k := by
        intro k hk
        exact Nat.le_trans (Nat.le_max_left A B) (hMask k hk)
      have hMaskB : ∀ k, p k=none → B≤x n k := by
        intro k hk
        exact Nat.le_trans (Nat.le_max_right A B) (hMask k hk)
      rcases List.mem_cons.mp hj with hji | hj
      · subst j
        have hBound : x n i<B := hB n hBn hRB hMaskB hFinite
        have hLe : B≤max A B := Nat.le_max_right A B
        omega
      · have hBound : x n j<A := hA n hAn hRA hMaskA j hj hFinite
        have hLe : A≤max A B := Nat.le_max_left A B
        omega

/-- One common time/depth cutoff bounds every literal finite collar.
No transition or recurrent-control assumption is needed. -/
theorem maximal_literal_cutoff {d : Nat}
    (R : Nat → Nat → Prop) (x : Nat → Fin d → Nat)
    (p : Fin d → Option Nat) (hDown : Downward R)
    (hp : MaximalProfile R x p) :
    ∃ H, ∀ n, H≤n → R H n →
      (∀ j, p j=none → H≤x n j) →
      ∀ i, p i≠none → x n i<H := by
  obtain ⟨H,hH⟩ := cutoff_on_list R x p hDown hp
    (List.ofFn (fun i : Fin d => i))
  refine ⟨H,?_⟩
  intro n hn hR hMask i hi
  exact hH n hn hR hMask i (List.mem_ofFn.mpr ⟨i,rfl⟩) hi

#print axioms maximal_coordinate_cutoff
#print axioms maximal_literal_cutoff
end N152CarrySeparation.CarrySwitchLiteralCutoff
