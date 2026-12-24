import P196.N228RootPrefix173Third.Basic
import P196.N228RootPrefix1730.Exclusion
import P196.N228RootPrefix173117.First228
import P196.N228ClosingPrefix173.First228
import P196.N228ClosingPrefix173.MinimumWidth

/- Source recovery of the pending combined endpoint after an executor outage.
   All finite input families are reused unchanged. No new path search is used. -/
namespace N228RootPrefix173Combined
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def ninePairs : List (Nat × Nat) :=
  [(1,13),(1,14),(1,15),(1,16),(6,0),(6,1),(6,2),(6,10),(6,11)]

private theorem allowed_bounded (c d : Nat)
    (hp : (c,d) ∈ N228RootPrefix173Third.allowedPairs) : c<19 ∧ d<19 := by
  have hb : ∀ p ∈ N228RootPrefix173Third.allowedPairs, p.1<19 ∧ p.2<19 := by
    simp [N228RootPrefix173Third.allowedPairs]
  exact hb (c,d) hp

theorem classify_nine_checked : ∀ c d : Fin 19,
    (c.val,d.val) ∈ N228RootPrefix173Third.allowedPairs →
    c.val≤10 →
    (c.val=1 → d.val=9 ∨ 11≤d.val) →
    (c.val=5 → d.val=9 ∨ d.val=15 ∨ d.val=16 ∨ d.val=17 ∨ d.val=18) →
    (c.val=7 → d.val=9 ∨ d.val=17 ∨ d.val=18) →
    (c.val=10 → d.val=0) →
    ¬(c.val=1 ∧ d.val=17) →
    (c.val,d.val) ∈ ninePairs := by
  intro c d hp hc h1 h5 h7 h10 hn
  simp only [N228RootPrefix173Third.allowedPairs, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  all_goals
    rcases hp with ⟨hc',hd'⟩
    simp_all [ninePairs]

/-- Remove the old width premise using the same two actual incoming edges. -/
theorem first228_no_prefix173117 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,3,1,17] ++ T := by
  intro hroot
  have hw := N228ClosingPrefix173.first228_prefix173_minimum_width
    Q h k (1::17::T) hroot
  exact N228RootPrefix173117.first228_no_prefix173117_width_five Q h k T hw hroot

/-- Nine possible third/fourth pairs at each independent original return root.
    The physical width, suffix, carries, and entry class are unrestricted. -/
theorem first228_pair173_nine_all_widths (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c d : Nat) (T : List Nat)
    (hroot : Q (76*k.val) = [17,3,c,d] ++ T) :
    (c,d) ∈ ninePairs := by
  have hc : c≠0 := by
    intro hzero
    subst c
    exact N228RootPrefix1730.first228_no_prefix1730 Q h k (d::T) hroot
  have hp := N228RootPrefix173Third.first228_pair173_allowed Q h k c d T hc hroot
  obtain ⟨hcb,hdb⟩ := allowed_bounded c d hp
  have hthird := N228ClosingPrefix173.first228_prefix173_third_le_ten
    Q h k c (d::T) hroot
  obtain ⟨h1,h5,h7,h10⟩ :=
    N228ClosingPrefix173.first228_prefix173_quartets Q h k c d T hroot
  have hnot : ¬(c=1 ∧ d=17) := by
    rintro ⟨rfl,rfl⟩
    exact first228_no_prefix173117 Q h k T hroot
  exact classify_nine_checked ⟨c,hcb⟩ ⟨d,hdb⟩ hp hthird h1 h5 h7 h10 hnot

/-- Expose the actual fifth cell as well as the nine-pair constraint. -/
theorem first228_prefix173_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val) = 17::3::T) :
    ∃ c d e U, T=c::d::e::U ∧ (c,d) ∈ ninePairs := by
  have hw := N228ClosingPrefix173.first228_prefix173_minimum_width Q h k T hroot
  cases T with
  | nil => simp [hroot] at hw
  | cons c C =>
    cases C with
    | nil => simp [hroot] at hw
    | cons d D =>
      cases D with
      | nil => simp [hroot] at hw
      | cons e U =>
        exact ⟨c,d,e,U,rfl,first228_pair173_nine_all_widths Q h k c d (e::U) hroot⟩

#print axioms classify_nine_checked
#print axioms first228_no_prefix173117
#print axioms first228_pair173_nine_all_widths
#print axioms first228_prefix173_shape
end N228RootPrefix173Combined
