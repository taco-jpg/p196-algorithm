import P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryHead

/-! The first seven actual nonmoving edges and the original moving edge
at phase7 determine the complete eight-head trajectory. A head can become
neutral before phase7; no persistent first-defect position is assumed. -/
namespace NeutralNineCap.FixedCarryOpeningTrace

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private abbrev headAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).headD 0
private abbrev tailCarry (Q : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry (Q t).tail.reverse (tableFrame (t%76)).highIn

private theorem row_eq (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (t : Nat) (ht : t<228) :
    Q t=headAt Q t::(Q t).tail := by
  cases he : Q t with
  | nil => exact False.elim (returning_neutral_rows_nonempty C Q h t ht he)
  | cons x T => simp [headAt,he]

private theorem bounds_at (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (t : Nat) (ht : t<228) :
    headAt Q t≤18 ∧ tailCarry Q t≤1 := by
  cases he : Q t with
  | nil => exact False.elim (returning_neutral_rows_nonempty C Q h t ht he)
  | cons x T =>
    have ha := (h t ht).2
    have hx : x≤18 := ha.1 x (by simp [he])
    have hb : bounded T.reverse := by
      intro a ham
      exact ha.1 a (by simp [he,List.mem_reverse.mp ham])
    have ht' := exit_bound T.reverse (tableFrame (t%76)).highIn
      (original_high_in_le (t%76) (Nat.mod_lt _ (by decide))) hb
    simpa [headAt,tailCarry,he] using
      (show x≤18 ∧ exitCarry T.reverse (tableFrame (t%76)).highIn≤1 from ⟨hx,ht'⟩)

private theorem opposition_at (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (t : Nat) (ht : t<228) :
    C t+(headAt Q t+tailCarry Q t)/10=1 := by
  have ho := returning_neutral_actual_opposition C Q h t ht
  rw [row_eq C Q h t ht] at ho
  simpa only [List.reverse_cons,exit_append,exitCarry] using ho

private theorem nonmoving_equation (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (t : Nat) (ht : t<7) (H : Bool)
    (hH : (tableFrame (t%76)).highLeft0.length=if H then 1 else 0)
    (hm : (tableFrame (t%76)).targetLeft.length=0) :
    headAt Q (t+1)=(headAt Q t+C t)%10+
      (if H then 9*C t else (headAt Q t+tailCarry Q t)%10) := by
  have ht' : t<228 := by omega
  have hn : t+1<228 := by omega
  have ha : Accept (rightFrame (tableFrame (t%76)) (C t) (9*C t) 9)
      (9::9::headAt Q t::(Q t).tail)
      (9::9::headAt Q (t+1)::(Q (t+1)).tail) := by
    have hh := (h t ht').2
    rw [Nat.mod_eq_of_lt hn] at hh
    rw [row_eq C Q h t ht',row_eq C Q h (t+1) hn] at hh
    exact hh
  exact (accepted_head_equations (tableFrame (t%76)) H false
    (C t) (headAt Q t) (headAt Q (t+1)) (Q t).tail (Q (t+1)).tail
    (h t ht').1 (original_high_in_le (t%76) (Nat.mod_lt _ (by decide)))
    hH hm ha).2

private structure OpeningEight (C X B : Nat → Nat) : Prop where
  bounds : ∀ t, t<8 → X t≤18 ∧ B t≤1
  opposition : ∀ t, t<8 → C t+(X t+B t)/10=1
  step0 : X 1=(X 0+C 0)%10+9*C 0
  step1 : X 2=(X 1+C 1)%10+(X 1+B 1)%10
  step2 : X 3=(X 2+C 2)%10+9*C 2
  step3 : X 4=(X 3+C 3)%10+(X 3+B 3)%10
  step4 : X 5=(X 4+C 4)%10+9*C 4
  step5 : X 6=(X 5+C 5)%10+(X 5+B 5)%10
  step6 : X 7=(X 6+C 6)%10+9*C 6
  moving : X 7=9 ∨ (X 7=4 ∧ B 7=0) ∨ (X 7=14 ∧ B 7=1)

private theorem actual_opening (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) :
    OpeningEight C (headAt Q) (tailCarry Q) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact bounds_at C Q h t (by omega)
  · intro t ht
    exact opposition_at C Q h t (by omega)
  · exact nonmoving_equation C Q h 0 (by decide) true (by decide) (by decide)
  · exact nonmoving_equation C Q h 1 (by decide) false (by decide) (by decide)
  · exact nonmoving_equation C Q h 2 (by decide) true (by decide) (by decide)
  · exact nonmoving_equation C Q h 3 (by decide) false (by decide) (by decide)
  · exact nonmoving_equation C Q h 4 (by decide) true (by decide) (by decide)
  · exact nonmoving_equation C Q h 5 (by decide) false (by decide) (by decide)
  · exact nonmoving_equation C Q h 6 (by decide) true (by decide) (by decide)
  · have ha : Accept (rightFrame (tableFrame 7) (C 7) (9*C 7) 9)
        (9::9::headAt Q 7::(Q 7).tail)
        (9::9::headAt Q 8::(Q 8).tail) := by
      have hh := (h 7 (by decide)).2
      rw [row_eq C Q h 7 (by decide),row_eq C Q h 8 (by decide)] at hh
      exact hh
    exact original_unshifted_moving_head_options 7 (C 7)
      (headAt Q 7) (headAt Q 8) (Q 7).tail (Q 8).tail
      (by decide) (by decide) (h 7 (by decide)).1 ha

private def ZeroTrace (X : Nat → Nat) : Prop :=
  (X 0=4 ∧ X 1=14 ∧ X 2=9 ∧ X 3=9 ∧ X 4=9 ∧ X 5=9 ∧ X 6=9 ∧ X 7=9) ∨
  (X 0=5 ∧ X 1=15 ∧ X 2=11 ∧ X 3=1 ∧ X 4=4 ∧ X 5=14 ∧ X 6=9 ∧ X 7=9) ∨
  (X 0=6 ∧ X 1=16 ∧ X 2=13 ∧ X 3=3 ∧ X 4=7 ∧ X 5=17 ∧ X 6=14 ∧ X 7=4) ∨
  (X 0=7 ∧ X 1=17 ∧ X 2=14 ∧ X 3=4 ∧ X 4=9 ∧ X 5=9 ∧ X 6=9 ∧ X 7=9) ∨
  (X 0=9 ∧ X 1=9 ∧ X 2=9 ∧ X 3=9 ∧ X 4=9 ∧ X 5=9 ∧ X 6=9 ∧ X 7=9)

private theorem zero_arithmetic (X B : Nat → Nat)
    (h : OpeningEight (fixedCarry 0) X B) (hx : X 0∈[4,5,6,7,9]) :
    ZeroTrace X := by
  rcases h.bounds 0 (by decide) with ⟨hx0,hb0⟩
  rcases h.bounds 1 (by decide) with ⟨hx1,hb1⟩
  rcases h.bounds 2 (by decide) with ⟨hx2,hb2⟩
  rcases h.bounds 3 (by decide) with ⟨hx3,hb3⟩
  rcases h.bounds 4 (by decide) with ⟨hx4,hb4⟩
  rcases h.bounds 5 (by decide) with ⟨hx5,hb5⟩
  rcases h.bounds 6 (by decide) with ⟨hx6,hb6⟩
  rcases h.bounds 7 (by decide) with ⟨hx7,hb7⟩
  have op0 := h.opposition 0 (by decide)
  have op1 := h.opposition 1 (by decide)
  have op2 := h.opposition 2 (by decide)
  have op3 := h.opposition 3 (by decide)
  have op4 := h.opposition 4 (by decide)
  have op5 := h.opposition 5 (by decide)
  have op6 := h.opposition 6 (by decide)
  have op7 := h.opposition 7 (by decide)
  change 1+(X 0+B 0)/10=1 at op0
  change 0+(X 1+B 1)/10=1 at op1
  change 0+(X 2+B 2)/10=1 at op2
  change 1+(X 3+B 3)/10=1 at op3
  change 1+(X 4+B 4)/10=1 at op4
  change 0+(X 5+B 5)/10=1 at op5
  change 0+(X 6+B 6)/10=1 at op6
  change 1+(X 7+B 7)/10=1 at op7
  simp only [Nat.zero_add] at op1 op2 op5 op6
  have e0 := h.step0
  have e1 := h.step1
  have e2 := h.step2
  have e3 := h.step3
  have e4 := h.step4
  have e5 := h.step5
  have e6 := h.step6
  change X 1=(X 0+1)%10+9 at e0
  change X 2=X 1%10+(X 1+B 1)%10 at e1
  change X 3=X 2%10 at e2
  change X 4=(X 3+1)%10+(X 3+B 3)%10 at e3
  change X 5=(X 4+1)%10+9 at e4
  change X 6=X 5%10+(X 5+B 5)%10 at e5
  change X 7=X 6%10 at e6
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
  rcases hx with h0|h0|h0|h0|h0
  · have h1 : X 1=14 := by omega
    have h2 : X 2=9 := by omega
    have h3 : X 3=9 := by omega
    have h4 : X 4=9 := by omega
    have h5 : X 5=9 := by omega
    have h6 : X 6=9 := by omega
    have h7 : X 7=9 := by omega
    exact Or.inl ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  · have h1 : X 1=15 := by omega
    have h2 : X 2=10+B 1 := by omega
    have h3 : X 3=B 1 := by omega
    have h4 : X 4=1+2*B 1+B 3 := by omega
    have h4b : 1≤X 4 ∧ X 4≤4 := by omega
    have h5 : X 5=X 4+10 := by omega
    have h6 : X 6=2*X 4+B 5 := by omega
    have h6v : X 6=9 := by omega
    have h4v : X 4=4 := by omega
    have h7 : X 7=9 := by omega
    apply Or.inr
    apply Or.inl
    refine ⟨h0,h1,?_,?_,h4v,?_,h6v,h7⟩ <;> omega
  · have h1 : X 1=16 := by omega
    have h2 : X 2=12+B 1 := by omega
    have h3 : X 3=2+B 1 := by omega
    have h4 : X 4=5+2*B 1+B 3 := by omega
    have h4b : 5≤X 4 ∧ X 4≤8 := by omega
    have h5 : X 5=X 4+10 := by omega
    have h6 : X 6=2*X 4+B 5 := by omega
    have h7 : X 7+10=X 6 := by omega
    have h7v : X 7=4 := by
      rcases h.moving with hm|⟨hm,_⟩|⟨hm,_⟩ <;> omega
    have h4v : X 4=7 := by omega
    apply Or.inr
    apply Or.inr
    apply Or.inl
    refine ⟨h0,h1,?_,?_,h4v,?_,?_,h7v⟩ <;> omega
  · have h1 : X 1=17 := by omega
    have h2 : X 2=14+B 1 := by omega
    have h3 : X 3=4+B 1 := by omega
    have h4 : X 4=9+2*B 1+B 3 := by omega
    have h4v : X 4=9 := by omega
    have h5 : X 5=9 := by omega
    have h6 : X 6=9 := by omega
    have h7 : X 7=9 := by omega
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    refine ⟨h0,h1,?_,?_,h4v,h5,h6,h7⟩ <;> omega
  · have h1 : X 1=9 := by omega
    have h2 : X 2=9 := by omega
    have h3 : X 3=9 := by omega
    have h4 : X 4=9 := by omega
    have h5 : X 5=9 := by omega
    have h6 : X 6=9 := by omega
    have h7 : X 7=9 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩)))

private def mirrorHeads (X : Nat → Nat) (t : Nat) : Nat := 18-X t
private def mirrorBits (B : Nat → Nat) (t : Nat) : Nat := 1-B t

private theorem complementary_inlets : ∀ t : Fin 8,
    fixedCarry 0 t.val+fixedCarry 2 t.val=1 := by decide

private theorem mirror_opening (X B : Nat → Nat)
    (h : OpeningEight (fixedCarry 2) X B) :
    OpeningEight (fixedCarry 0) (mirrorHeads X) (mirrorBits B) := by
  rcases h.bounds 0 (by decide) with ⟨hx0,hb0⟩
  rcases h.bounds 1 (by decide) with ⟨hx1,hb1⟩
  rcases h.bounds 2 (by decide) with ⟨hx2,hb2⟩
  rcases h.bounds 3 (by decide) with ⟨hx3,hb3⟩
  rcases h.bounds 4 (by decide) with ⟨hx4,hb4⟩
  rcases h.bounds 5 (by decide) with ⟨hx5,hb5⟩
  rcases h.bounds 6 (by decide) with ⟨hx6,hb6⟩
  rcases h.bounds 7 (by decide) with ⟨hx7,hb7⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rcases h.bounds t ht with ⟨hXt,hBt⟩
    dsimp only [mirrorHeads,mirrorBits]
    omega
  · intro t ht
    rcases h.bounds t ht with ⟨hXt,hBt⟩
    have ho := h.opposition t ht
    have hc := complementary_inlets ⟨t,ht⟩
    dsimp only [mirrorHeads,mirrorBits]
    change fixedCarry 0 t+fixedCarry 2 t=1 at hc
    omega
  · have he := h.step0
    change X 1=X 0%10 at he
    change 18-X 1=(18-X 0+1)%10+9
    omega
  · have he := h.step1
    change X 2=(X 1+1)%10+(X 1+B 1)%10 at he
    change 18-X 2=(18-X 1)%10+(18-X 1+(1-B 1))%10
    omega
  · have he := h.step2
    change X 3=(X 2+1)%10+9 at he
    change 18-X 3=(18-X 2)%10
    omega
  · have he := h.step3
    change X 4=X 3%10+(X 3+B 3)%10 at he
    change 18-X 4=(18-X 3+1)%10+(18-X 3+(1-B 3))%10
    omega
  · have he := h.step4
    change X 5=X 4%10 at he
    change 18-X 5=(18-X 4+1)%10+9
    omega
  · have he := h.step5
    change X 6=(X 5+1)%10+(X 5+B 5)%10 at he
    change 18-X 6=(18-X 5)%10+(18-X 5+(1-B 5))%10
    omega
  · have he := h.step6
    change X 7=(X 6+1)%10+9 at he
    change 18-X 7=(18-X 6)%10
    omega
  · dsimp only [mirrorHeads,mirrorBits]
    rcases h.moving with hm|⟨hm,hb⟩|⟨hm,hb⟩ <;> omega

/-- The eight actual free-RIGHT heads, without identifying independent rows. -/
def openingHeads (Q : Nat → List Nat) : List Nat :=
  [headAt Q 0,headAt Q 1,headAt Q 2,headAt Q 3,
   headAt Q 4,headAt Q 5,headAt Q 6,headAt Q 7]

def zeroTrajectories : List (List Nat) :=
  [[4,14,9,9,9,9,9,9],
   [5,15,11,1,4,14,9,9],
   [6,16,13,3,7,17,14,4],
   [7,17,14,4,9,9,9,9],
   [9,9,9,9,9,9,9,9]]

def twoTrajectories : List (List Nat) :=
  [[14,4,9,9,9,9,9,9],
   [13,3,7,17,14,4,9,9],
   [12,2,5,15,11,1,4,14],
   [11,1,4,14,9,9,9,9],
   [9,9,9,9,9,9,9,9]]

/-- Neutralization remains explicit in every symbolic branch. -/
theorem fixed_zero_opening_heads (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q) :
    openingHeads Q∈zeroTrajectories := by
  have hd := actual_opening (fixedCarry 0) Q h
  have hx := FixedCarryHead.fixed_zero_root_head Q h
    (headAt Q 0) (Q 0).tail (row_eq (fixedCarry 0) Q h 0 (by decide))
  have hs := zero_arithmetic (headAt Q) (tailCarry Q) hd hx
  simpa [openingHeads,zeroTrajectories,ZeroTrace] using hs

/-- Offset two is the exact scalar complement of the same eight-edge data. -/
theorem fixed_two_opening_heads (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 2) Q) :
    openingHeads Q∈twoTrajectories := by
  let X := headAt Q
  let B := tailCarry Q
  have hd := actual_opening (fixedCarry 2) Q h
  have hx := FixedCarryHead.fixed_two_root_head Q h
    (headAt Q 0) (Q 0).tail (row_eq (fixedCarry 2) Q h 0 (by decide))
  have hm : mirrorHeads X 0∈[4,5,6,7,9] := by
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx ⊢
    dsimp only [mirrorHeads,X]
    omega
  have hs := zero_arithmetic (mirrorHeads X) (mirrorBits B) (mirror_opening X B hd) hm
  rcases hd.bounds 0 (by decide) with ⟨hx0,hb0⟩
  rcases hd.bounds 1 (by decide) with ⟨hx1,hb1⟩
  rcases hd.bounds 2 (by decide) with ⟨hx2,hb2⟩
  rcases hd.bounds 3 (by decide) with ⟨hx3,hb3⟩
  rcases hd.bounds 4 (by decide) with ⟨hx4,hb4⟩
  rcases hd.bounds 5 (by decide) with ⟨hx5,hb5⟩
  rcases hd.bounds 6 (by decide) with ⟨hx6,hb6⟩
  rcases hd.bounds 7 (by decide) with ⟨hx7,hb7⟩
  simp [ZeroTrace,mirrorHeads,X,openingHeads,twoTrajectories,headAt] at hs hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 ⊢
  rcases hs with hs | hs | hs | hs | hs
  · rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    refine Or.inl ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    refine Or.inr (Or.inl ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩) <;> omega
  · rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    refine Or.inr (Or.inr (Or.inl ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩)) <;> omega
  · rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩))) <;> omega
  · rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩))) <;> omega

/-- The only nonneutral phase-seven head in offset zero comes from root6. -/
theorem fixed_zero_phase_seven (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q) :
    ((Q 0).headD 0=6 ↔ (Q 7).headD 0=4) ∧
    ((Q 0).headD 0≠6 → (Q 7).headD 0=9) := by
  have hs := fixed_zero_opening_heads Q h
  simp [openingHeads,zeroTrajectories,headAt] at hs ⊢
  omega

/-- The complementary surviving defect is root12, consumed as14 at phase7. -/
theorem fixed_two_phase_seven (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 2) Q) :
    ((Q 0).headD 0=12 ↔ (Q 7).headD 0=14) ∧
    ((Q 0).headD 0≠12 → (Q 7).headD 0=9) := by
  have hs := fixed_two_opening_heads Q h
  simp [openingHeads,twoTrajectories,headAt] at hs ⊢
  omega

#print axioms fixed_zero_opening_heads
#print axioms fixed_two_opening_heads
#print axioms fixed_zero_phase_seven
#print axioms fixed_two_phase_seven
end NeutralNineCap.FixedCarryOpeningTrace
