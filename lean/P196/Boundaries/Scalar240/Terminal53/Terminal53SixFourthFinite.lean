import P196.Boundaries.Scalar240.Terminal53.Terminal53Finite

/-!
A symbolic consequence of the seven existing terminal52 triples and one
original five-cell partial edge. The sharp upper bound is14, not13.
Equality identifies the same fourth/fifth source coefficients and the
same omitted-suffix inlet. No joint predicate, additional census, or
independent replacement carry is used.
SOURCE-ONLY: compilation, official replay, and axiom audit remain pending.
-/
namespace W20ScalarT240.Terminal53SixFourth
open ExceptionalPrefix PrefixWindow45.Terminal53

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- Two exact raw coordinates after the original moving52 crop. -/
private theorem edge_last_two (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 52 [13,a,z,x,y] dst c = true) :
    dst.getD 2 0 =
      (x + (z + (a+1)/10)/10)%10 +
        (z + (x + (y+c)/10)/10)%10 ∧
    dst.getD 3 0 =
      (y + (x + (z + (a+1)/10)/10)/10)%10 +
        (x + (y+c)/10)%10 := by
  have ha : advance 52 = 1 := by decide
  simp only [partialEdgeB, ha, if_pos, Bool.and_eq_true,
    decide_eq_true_eq] at he
  have hout : (partialRaw 52 [13,a,z,x,y] c).drop 1 = dst := he.2.2
  constructor <;> rw [← hout] <;> rfl

/-- The four possible third/low-carry pairs reduce to linear arithmetic.
The exceptional value14 requires the same literal nine and inlet1. -/
private theorem six_arithmetic (z l x y c : Nat)
    (hzl : (z=2 ∧ l=0) ∨ (z=6 ∧ l=0) ∨
      (z=11 ∧ l=1) ∨ (z=15 ∧ l=1))
    (hx : x ≤ 18) (hy : y ≤ 18) (hc : c ≤ 1)
    (hsix : (x+l)%10 + (z + (x + (y+c)/10)/10)%10 = 6) :
    (y + (x+l)/10)%10 + (x + (y+c)/10)%10 ≤ 14 ∧
    ((y + (x+l)/10)%10 + (x + (y+c)/10)%10 = 14 →
      x=4 ∧ y=9 ∧ c=1 ∧ (z=2 ∨ z=11)) := by
  have hin : (y+c)/10 ≤ 1 := by omega
  have hnear : (x + (y+c)/10)/10 ≤ 1 := by omega
  have hbits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  have hnear_bits : (x + (y+c)/10)/10=0 ∨
      (x + (y+c)/10)/10=1 := by omega
  rcases hzl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hcases : x=4 ∨ x=13 := by
      rcases hnear_bits with hn | hn <;> rw [hn] at hsix <;> omega
    rcases hcases with rfl | rfl <;>
      rcases hbits with hbit | hbit <;>
      simp [hbit] at hsix ⊢ <;> omega
  · have hx0 : x=0 := by
      rcases hnear_bits with hn | hn <;> rw [hn] at hsix <;> omega
    subst x
    rcases hbits with hbit | hbit <;>
      simp [hbit] at hsix ⊢ <;> omega
  · have hcases : x=4 ∨ x=13 := by
      rcases hnear_bits with hn | hn <;> rw [hn] at hsix <;> omega
    rcases hcases with rfl | rfl <;>
      rcases hbits with hbit | hbit <;>
      simp [hbit] at hsix ⊢ <;> omega
  · have hcases : x=0 ∨ x=9 := by
      rcases hnear_bits with hn | hn <;> rw [hn] at hsix <;> omega
    rcases hcases with rfl | rfl <;>
      rcases hbits with hbit | hbit <;>
      simp [hbit] at hsix ⊢ <;> omega

private theorem six_edge_data (q dst : List Nat) (x y c : Nat)
    (hq : q ∈ terminalDomain 52)
    (hx : x ≤ 18) (hy : y ≤ 18) (hc : c ≤ 1)
    (he : partialEdgeB 52 (q ++ [x,y]) dst c = true)
    (hz6 : dst.getD 2 0 = 6) :
    dst.getD 3 0 ≤ 14 ∧
    (dst.getD 3 0 = 14 →
      x=4 ∧ y=9 ∧ c=1 ∧
        (q=[13,8,11] ∨ q=[13,17,2] ∨ q=[13,17,11])) := by
  have combine (a z l : Nat) (hshape : q = [13,a,z])
      (hlow : (z + (a+1)/10)/10 = l)
      (hzl : (z=2 ∧ l=0) ∨ (z=6 ∧ l=0) ∨
        (z=11 ∧ l=1) ∨ (z=15 ∧ l=1))
      (hexception : (z=2 ∨ z=11) →
        q=[13,8,11] ∨ q=[13,17,2] ∨ q=[13,17,11]) :
      dst.getD 3 0 ≤ 14 ∧
      (dst.getD 3 0 = 14 →
        x=4 ∧ y=9 ∧ c=1 ∧
          (q=[13,8,11] ∨ q=[13,17,2] ∨ q=[13,17,11])) := by
    have he' := he
    rw [hshape] at he'
    have hp := edge_last_two a z x y c dst he'
    rw [hlow] at hp
    have hsix : (x+l)%10 + (z + (x + (y+c)/10)/10)%10 = 6 :=
      hp.1.symm.trans hz6
    have harith := six_arithmetic z l x y c hzl hx hy hc hsix
    constructor
    · rw [hp.2]
      exact harith.1
    · intro h14
      obtain ⟨hx4, hy9, hc1, hz⟩ := harith.2 (hp.2.symm.trans h14)
      exact ⟨hx4, hy9, hc1, hexception hz⟩
  simp only [terminalDomain, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact combine 8 6 0 rfl rfl (by decide) (by decide)
  · exact combine 8 11 1 rfl rfl (by decide) (by decide)
  · exact combine 8 15 1 rfl rfl (by decide) (by decide)
  · exact combine 17 2 0 rfl rfl (by decide) (by decide)
  · exact combine 17 6 0 rfl rfl (by decide) (by decide)
  · exact combine 17 11 1 rfl rfl (by decide) (by decide)
  · exact combine 17 15 1 rfl rfl (by decide) (by decide)

/-- A target third6 forces fourth at most14 from the original partial edge.
The stronger bound13 is false under these premises. -/
theorem fourth_bound_of_six_edge (q dst : List Nat) (x y c : Nat)
    (hq : q ∈ terminalDomain 52)
    (hx : x ≤ 18) (hy : y ≤ 18) (hc : c ≤ 1)
    (he : partialEdgeB 52 (q ++ [x,y]) dst c = true)
    (hz6 : dst.getD 2 0 = 6) :
    dst.getD 3 0 ≤ 14 :=
  (six_edge_data q dst x y c hq hx hy hc he hz6).1

/-- Equality in the bound identifies the exact source prefix and actual
inlet responsible for the surviving fourteen. -/
theorem fourteen_of_six_edge (q dst : List Nat) (x y c : Nat)
    (hq : q ∈ terminalDomain 52)
    (hx : x ≤ 18) (hy : y ≤ 18) (hc : c ≤ 1)
    (he : partialEdgeB 52 (q ++ [x,y]) dst c = true)
    (hz6 : dst.getD 2 0 = 6) (hz14 : dst.getD 3 0 = 14) :
    x=4 ∧ y=9 ∧ c=1 ∧
      (q=[13,8,11] ∨ q=[13,17,2] ∨ q=[13,17,11]) :=
  (six_edge_data q dst x y c hq hx hy hc he hz6).2 hz14

/-- A closed original partial edge attains14. This is not an actual cap
or a full return, and it does not assert realizability of the full orbit. -/
theorem terminal_prefix_alone_counterexample :
    ([13,17,2] : List Nat) ∈ terminalDomain 52 ∧
    partialEdgeB 52 [13,17,2,4,9] [12,10,6,14] 1 = true ∧
    ([12,10,6,14] : List Nat).getD 2 0 = 6 ∧
    ¬ ([12,10,6,14] : List Nat).getD 3 0 ≤ 13 := by
  decide +kernel

#print axioms fourth_bound_of_six_edge
#print axioms fourteen_of_six_edge
#print axioms terminal_prefix_alone_counterexample
end W20ScalarT240.Terminal53SixFourth
