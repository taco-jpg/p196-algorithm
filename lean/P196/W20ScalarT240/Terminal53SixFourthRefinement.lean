import P196.W20ScalarT240.Terminal53SixFourthFinite

/-!
Conditional source classification for one original five-cell partial edge.
The target lower bound12 remains an ordinary explicit hypothesis. No
forward fourth-domain theorem or actual-cap existence premise is imported.

The private edge_last_two declaration below is copied unchanged from
Terminal53SixFourthFinite (ca2e42e3), solely because its exact coordinate
identity is private there. The upper14 theorem is not reproved.
-/
namespace W20ScalarT240.Terminal53SixFourthRefinement
open ExceptionalPrefix PrefixWindow45.Terminal53

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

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

/-- The existing four third/low-carry cases, now with target fourth at
least12, force the two displayed source-coordinate alternatives. -/
private theorem six_lower_arithmetic (z l x y c : Nat)
    (hzl : (z=2 ∧ l=0) ∨ (z=6 ∧ l=0) ∨
      (z=11 ∧ l=1) ∨ (z=15 ∧ l=1))
    (hx : x ≤ 18) (hy : y ≤ 18) (hc : c ≤ 1)
    (hsix : (x+l)%10 + (z + (x + (y+c)/10)/10)%10 = 6)
    (hlower : 12 ≤
      (y + (x+l)/10)%10 + (x + (y+c)/10)%10) :
    (z=2 ∨ z=11) ∧
      ((x=4 ∧ (y=8 ∨ y=9 ∨ y=17 ∨ y=18)) ∨
        (x=13 ∧ (y=8 ∨ y=17 ∨ y=18))) := by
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
      simp [hbit] at hsix hlower ⊢ <;> omega
  · have hx0 : x=0 := by
      rcases hnear_bits with hn | hn <;> rw [hn] at hsix <;> omega
    subst x
    rcases hbits with hbit | hbit <;>
      simp [hbit] at hsix hlower ⊢ <;> omega
  · have hcases : x=4 ∨ x=13 := by
      rcases hnear_bits with hn | hn <;> rw [hn] at hsix <;> omega
    rcases hcases with rfl | rfl <;>
      rcases hbits with hbit | hbit <;>
      simp [hbit] at hsix hlower ⊢ <;> omega
  · have hcases : x=0 ∨ x=9 := by
      rcases hnear_bits with hn | hn <;> rw [hn] at hsix <;> omega
    rcases hcases with rfl | rfl <;>
      rcases hbits with hbit | hbit <;>
      simp [hbit] at hsix hlower ⊢ <;> omega

/-- Conditional classification on the SAME five-cell source, target and
omitted-suffix bit. The target lower bound is not supplied by this theorem. -/
theorem source_of_six_fourth_ge_twelve (q dst : List Nat) (x y c : Nat)
    (hq : q ∈ terminalDomain 52)
    (hx : x ≤ 18) (hy : y ≤ 18) (hc : c ≤ 1)
    (he : partialEdgeB 52 (q ++ [x,y]) dst c = true)
    (hsix : dst.getD 2 0 = 6)
    (hlower : 12 ≤ dst.getD 3 0) :
    (q=[13,8,11] ∨ q=[13,17,2] ∨ q=[13,17,11]) ∧
      ((x=4 ∧ (y=8 ∨ y=9 ∨ y=17 ∨ y=18)) ∨
        (x=13 ∧ (y=8 ∨ y=17 ∨ y=18))) := by
  have combine (a z l : Nat) (hshape : q = [13,a,z])
      (hlow : (z + (a+1)/10)/10 = l)
      (hzl : (z=2 ∧ l=0) ∨ (z=6 ∧ l=0) ∨
        (z=11 ∧ l=1) ∨ (z=15 ∧ l=1))
      (hexception : (z=2 ∨ z=11) →
        q=[13,8,11] ∨ q=[13,17,2] ∨ q=[13,17,11]) :
      (q=[13,8,11] ∨ q=[13,17,2] ∨ q=[13,17,11]) ∧
        ((x=4 ∧ (y=8 ∨ y=9 ∨ y=17 ∨ y=18)) ∨
          (x=13 ∧ (y=8 ∨ y=17 ∨ y=18))) := by
    have he' := he
    rw [hshape] at he'
    have hp := edge_last_two a z x y c dst he'
    rw [hlow] at hp
    have hsix' : (x+l)%10 + (z + (x + (y+c)/10)/10)%10 = 6 :=
      hp.1.symm.trans hsix
    have hlower' : 12 ≤
        (y + (x+l)/10)%10 + (x + (y+c)/10)%10 := by
      rw [← hp.2]
      exact hlower
    have hresult := six_lower_arithmetic z l x y c hzl hx hy hc hsix' hlower'
    exact ⟨hexception hresult.1, hresult.2⟩
  simp only [terminalDomain, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact combine 8 6 0 rfl rfl (by decide) (by decide)
  · exact combine 8 11 1 rfl rfl (by decide) (by decide)
  · exact combine 8 15 1 rfl rfl (by decide) (by decide)
  · exact combine 17 2 0 rfl rfl (by decide) (by decide)
  · exact combine 17 6 0 rfl rfl (by decide) (by decide)
  · exact combine 17 11 1 rfl rfl (by decide) (by decide)
  · exact combine 17 15 1 rfl rfl (by decide) (by decide)

#print axioms source_of_six_fourth_ge_twelve
end W20ScalarT240.Terminal53SixFourthRefinement
