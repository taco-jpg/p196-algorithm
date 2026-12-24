import P196.NeutralNineCap.TransparentSecondNine

namespace NeutralNineCap.TransparentSecondNineCycle
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHeadCycle
open NeutralNineCap.TransparentStripCycle
open NeutralNineCap.TransparentSecondHead NeutralNineCap.TransparentSecondCycle
open NeutralNineCap.TransparentSecondNine
set_option Elab.async false
set_option maxHeartbeats 4000000

macro "nineStepLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentHeadCycle
    `NeutralNineCap.TransparentHeadCycle.step_length))

/-- The two actual edges from a width-at-least-three second-nine row
force a particular next prefix, not merely a bound on the coefficient. -/
theorem nine_pair (x : Nat) (A Y Z : List Nat) (c k : Nat)
    (h0 : TransparentStep 1 1 c (0::9::x::A) Y)
    (h1 : TransparentStep 0 0 k Y Z)
    (hY : Y.headD 0=10) (hZ : Z.headD 0=0) :
    x%10=0 ∧ ∃ D, Z=0::9::9::D := by
  have l1 := nineStepLength _ _ _ _ _ h0
  have l2 := nineStepLength _ _ _ _ _ h1
  cases Y with
  | nil => simp at l1
  | cons a T =>
    cases T with
    | nil => simp at l1
    | cons b T =>
      cases T with
      | nil => simp at l1
      | cons y B =>
        cases Z with
        | nil => simp at l2
        | cons q T =>
          cases T with
          | nil => simp at l2
          | cons d T =>
            cases T with
            | nil => simp at l2
            | cons z D =>
              simp at hY hZ
              subst a; subst q
              have H := third_of_second_nine x b y d z A B D c k h0 h1
              have H' := second_two_edge_restrictions 9 b d (x::A) (y::B) (z::D) c k h0 h1
              have hd := H'.2 (Or.inl rfl)
              exact ⟨H.1,D,by rw [hd,H.2]⟩

/-- The absorbing second-nine class has no positive complete head-zero
cycle, at ANY width, without any coefficient-bound hypothesis. -/
theorem cycle_second_ne_nine (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : 2≤(Q 0).length)
    (hr : (Q 0).headD 0=0) : second (Q 0)≠9 := by
  intro hs
  have hn : Q 0≠[] := by intro he; simp [he] at hw
  have he := (cycle_even_head_constant m Q hm h hn).2
  have h1head := cycle_odd_head m Q h hn 0 (by omega)
  have h3head := cycle_odd_head m Q h hn 1 (by omega)
  change (Q 1).headD 0 = ((Q 0).headD 0+1)%10+9 at h1head
  rw [hr] at h1head
  change (Q 1).headD 0=10 at h1head
  have h2head : (Q 2).headD 0=0 := by simpa using (he 1 (by omega)).trans hr
  change (Q 3).headD 0 = ((Q 2).headD 0+1)%10+9 at h3head
  rw [h2head] at h3head
  have h3head' : (Q 3).headD 0=10 := h3head
  have h4head : (Q (4%(4*m))).headD 0=0 := by
    by_cases hh : 4<4*m
    · rw [Nat.mod_eq_of_lt hh]
      simpa using (he 2 (by omega)).trans hr
    · have eq : m=1 := by omega
      subst m
      exact hr
  have e0 := h 0 (by omega)
  have e1 := h 1 (by omega)
  have e2 := h 2 (by omega)
  have e3 := h 3 (by omega)
  rw [Nat.mod_eq_of_lt (by omega : 0+1<4*m)] at e0
  rw [Nat.mod_eq_of_lt (by omega : 1+1<4*m)] at e1
  rw [Nat.mod_eq_of_lt (by omega : 2+1<4*m)] at e2
  change TransparentStep 1 1 1 (Q 0) (Q 1) at e0
  change TransparentStep 0 0 0 (Q 1) (Q 2) at e1
  change TransparentStep 1 1 0 (Q 2) (Q 3) at e2
  change TransparentStep 0 0 1 (Q 3) (Q (4%(4*m))) at e3
  cases E : Q 0 with
  | nil => simp [E] at hw
  | cons a T =>
    cases T with
    | nil => simp [E] at hw
    | cons b T =>
      have ha : a=0 := by simpa [E] using hr
      have hb : b=9 := by simpa [second,E] using hs
      subst a; subst b
      cases T with
      | nil =>
        rw [E] at e0
        have hl := e0.2.2.1
        simp [norm] at hl
      | cons x A =>
        rw [E] at e0
        obtain ⟨_,D,hD⟩ := nine_pair x A (Q 1) (Q 2) 1 0 e0 e1 h1head h2head
        rw [hD] at e2
        have H := nine_pair 9 D (Q 3) (Q (4%(4*m))) 0 1 e2 e3 h3head' h4head
        exact (by decide : ¬ 9%10=0) H.1

#print axioms nine_pair
#print axioms cycle_second_ne_nine
end NeutralNineCap.TransparentSecondNineCycle
