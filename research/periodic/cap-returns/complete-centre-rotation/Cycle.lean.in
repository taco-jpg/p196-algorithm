import Inner

/-! A cap-free search equivalence. The chain predicate has no guards on
unknown lists. The incoming edge implies the bounds for each source. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump P8ReturnReachability

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def InnerCycle (F : Nat → List Nat) : Prop :=
  F 30 = F 0 ∧ ∀ j, j < 30 → run (F j) 8 = frame (1 + gain j) (F (j+1))

theorem bare_edge_iff {C : List Nat} (h : Bounded C) (q e : Nat) (D : List Nat) :
    wordIter 8 (template 0 (q+1) C) = template 0 (q+1+e) D ↔
      run C 8 = frame (1+e) D := by
  have he := (run_aligned h 8 (by decide)).2.2 q
  rw [phaseIter_period 0 8 (by decide)] at he
  rw [he, Nat.add_assoc q 1 e, template_add_core 0 q (1+e) D]
  exact ⟨template_injective_core 0 q, congrArg (template 0 q)⟩

theorem one_lifts : Lifts 1 := by
  rintro p hp N F ⟨ht,hb,he⟩
  obtain _ | q := p
  · omega
  refine ⟨ht,hb,?_⟩
  intro j hj
  have h := hb j (by omega)
  exact (bare_edge_iff h q _ _).mpr ((bare_edge_iff h 0 _ _).mp (he j hj))

/-- At q=1 an intermediate word may no longer have a whole tile.
The established next cap still contains an odd pair coefficient. -/
theorem one_safe : ShortSafe 1 := by
  intro p hp C h n hn hpal
  obtain _ | q := p
  · omega
  obtain ⟨v,hv,hodd⟩ := cap_has_odd (phaseIter 0 (n+1))
  have hm : v ∈ wordIter (n+1) (template 0 (q+1) C) := by
    rw [(run_aligned h (n+1) hn).2.2 q]
    simp [template,hv]
  rw [wordIter,wordStep,pairs] at hm
  unfold IsPal at hpal
  rw [← hpal,List.zipWith_self] at hm
  obtain ⟨a,_,ha⟩ := List.mem_map.mp hm
  omega

theorem inside_bound (t : Fin 8) (C : List Nat) : Bounded (inside t C) := by
  have hd : ∀ x ∈ (norm 10 C (lowCarry t)).1 ++ marker t, x < 10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) C _ x hx
    · exact marker_bounded t x hx
  unfold inside pairs Bounded
  apply Agent2Exterior.zip_digit_bound
  · intro x hx
    have := hd x hx
    omega
  · intro x hx
    have := hd x (List.mem_reverse.mp hx)
    omega

theorem bare_target {C D : List Nat} {e : Nat}
    (he : run C 8 = frame (1+e) D) : Bounded D ∧ D.reverse = D := by
  have hb : Bounded (run C 8) := inside_bound _ _
  have hs : (run C 8).reverse = run C 8 := pairs_reverse _
  rw [he] at hs
  refine ⟨frame_inner he hb,frame_cancel (1+e) ?_⟩
  simpa only [frame,List.reverse_append,reverse_rp,List.reverse_reverse,
    List.append_assoc] using hs

theorem cycle_bounds {F : Nat → List Nat} (hf : InnerCycle F) (j : Nat)
    (hj : j ≤ 30) : Bounded (F j) ∧ (F j).reverse = F j := by
  cases j with
  | zero =>
    rw [← hf.1]
    exact bare_target (hf.2 29 (by decide))
  | succ j => exact bare_target (hf.2 j hj)

theorem cycle_chain {F : Nat → List Nat} (hf : InnerCycle F) : Chain 1 30 F := by
  refine ⟨hf.1,fun j hj => (cycle_bounds hf j hj).1,?_⟩
  intro j hj
  exact (bare_edge_iff (cycle_bounds hf j (by omega)).1 0 _ _).mpr (hf.2 j hj)

theorem cycle_of_chain {F : Nat → List Nat} {q : Nat} (hf : Chain (q+1) 30 F) :
    InnerCycle F := by
  refine ⟨hf.1,?_⟩
  intro j hj
  exact (bare_edge_iff (hf.2.1 j (by omega)) q _ _).mp (hf.2.2 j hj)

theorem cycle_exact {F : Nat → List Nat} (hf : InnerCycle F)
    (q : Nat) (hq : 1 ≤ q) :
    wordIter 240 (template 0 q (F 0)) = template 0 (q+3) (F 0) := by
  simpa only [Nat.mul_one] using replay_blocks one_lifts (cycle_chain hf) q hq 1

theorem cycle_seed {F : Nat → List Nat} (hf : InnerCycle F)
    (q : Nat) (hq : 1 ≤ q) :
    0 < val 10 (template 0 q (F 0)) ∧ Lychrel 10 (val 10 (template 0 q (F 0))) :=
  short_seed one_lifts one_safe (cycle_chain hf) q hq

theorem t240_inner_iff :
    (∃ C, wordIter 240 (template 0 240 C) = template 0 243 C) ↔
    ∃ F, InnerCycle F := by
  constructor
  · intro hex
    obtain ⟨F,_,hf⟩ := t240_two_iff.mp hex
    exact ⟨F,cycle_of_chain (q := 1) hf⟩
  · rintro ⟨F,hf⟩
    exact ⟨F 0,cycle_exact hf 240 (by decide)⟩

end Rec0Rotation
