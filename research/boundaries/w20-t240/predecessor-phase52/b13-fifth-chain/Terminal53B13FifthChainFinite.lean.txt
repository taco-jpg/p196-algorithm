import P196.W20ScalarT240.Terminal53B13FifthsFinite

/-!
Retain source52 fifth's exact correlation with original49/50/51 fifths and
carries. Existing phase51/50 theorems are reused; the same phase49 coordinate
is projected here. SOURCE ONLY: compilation/replay/audit pending.
-/
namespace W20ScalarT240.Terminal53B13FifthChain
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t ≠ 1) (he : partialEdgeB t Q Z c = true) :
    partialRaw t Q c = Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

/-- Three SAME consecutive partial edges retain their correlated fifths. -/
theorem fifth_chain_exact (z y x Y c49 c50 c51 : Nat)
    (hz : z=5 ∨ z=7) (hy : y≤18) (hx : x≤18)
    (hY : Y=8 ∨ Y=17 ∨ Y=18)
    (hc49 : c49≤1) (hc50 : c50≤1) (hc51 : c51≤1)
    (he49 : partialEdgeB 49 [10,8,6,6,z] [0,17,12,12,y] c49=true)
    (he50 : partialEdgeB 50 [0,17,12,12,y] [6,8,11,6,x] c50=true)
    (he51 : partialEdgeB 51 [6,8,11,6,x] [13,17,2,13,Y] c51=true) :
    (Y=8 ∧ z=5 ∧ c49=0 ∧ y=10 ∧ x=4 ∧ c51=0) ∨
    (Y=17 ∧ z=7 ∧ c49=0 ∧ y=14 ∧ x=8 ∧ c51=1) ∨
    (Y=18 ∧ z=7 ∧ c49=1 ∧ y=15 ∧ x=9 ∧ c51=0) := by
  have h51 := Terminal53B13Fifths.phase51_fifth Y x c51 hY hx hc51 he51
  have hx' : x=4 ∨ x=8 ∨ x=9 := by
    rcases h51 with ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> omega
  have h50 := Terminal53B13Fifths.phase50_fifth 12 x y c50
    (by decide) hx' hy hc50 he50
  have hout := stationary_output 49 [10,8,6,6,z]
    [0,17,12,12,y] c49 (by decide) he49
  have e49 := congrArg (fun A : List Nat => A.getD 4 0) hout
  change z%10+(z+c49)%10=y at e49
  rcases h51 with ⟨hY8,hx4,hc510⟩ | ⟨hY17,hx8,hc511⟩ | ⟨hY18,hx9,hc510⟩
  · have hy10 : y=10 := by rcases hz with rfl | rfl <;> omega
    have hz5 : z=5 := by rcases hz with rfl | rfl <;> omega
    have hc490 : c49=0 := by rw [hz5] at e49; omega
    exact Or.inl ⟨hY8,hz5,hc490,hy10,hx4,hc510⟩
  · have hy14 : y=14 := by rcases hz with rfl | rfl <;> omega
    have hz7 : z=7 := by rcases hz with rfl | rfl <;> omega
    have hc490 : c49=0 := by rw [hz7] at e49; omega
    exact Or.inr (Or.inl ⟨hY17,hz7,hc490,hy14,hx8,hc511⟩)
  · have hy15 : y=15 := by rcases hz with rfl | rfl <;> omega
    have hz7 : z=7 := by rcases hz with rfl | rfl <;> omega
    have hc491 : c49=1 := by rw [hz7] at e49; omega
    exact Or.inr (Or.inr ⟨hY18,hz7,hc491,hy15,hx9,hc510⟩)

#print axioms fifth_chain_exact
end W20ScalarT240.Terminal53B13FifthChain
