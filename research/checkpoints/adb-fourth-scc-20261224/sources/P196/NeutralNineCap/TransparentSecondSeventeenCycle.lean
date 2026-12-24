import P196.NeutralNineCap.TransparentSecondSeventeen

namespace NeutralNineCap.TransparentSecondSeventeenCycle
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHeadCycle NeutralNineCap.TransparentStripCycle
open NeutralNineCap.TransparentSecondHead NeutralNineCap.TransparentSecondCycle
open NeutralNineCap.TransparentSecondNine NeutralNineCap.TransparentSecondNineCycle
open NeutralNineCap.TransparentSecondSeventeen
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem seventeen_pair (x : Nat) (A Y Z : List Nat) (c k : Nat)
    (h0 : TransparentStep 1 1 c (0::17::x::A) Y)
    (h1 : TransparentStep 0 0 k Y Z)
    (hY : Y.headD 0=10) (hZ : Z.headD 0=0) (hs : second Z=17) :
    (x+1)%10≤2 ∧ ∃ z D, Z=0::17::z::D ∧ 14≤z ∧ z≤18 := by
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
              simp [second] at hs
              subst a; subst q; subst d
              have H := third_of_second_seventeen x b y z A B D c k h0 h1
              exact ⟨H.1,z,D,rfl,H.2⟩

private theorem rank_four_iff (a : Nat) : secondRank a=4 ↔ a=17 := by
  unfold secondRank
  repeat' first | split | omega

/-- The singleton rank-four class cannot close: a pair exits with a
third coefficient in [14,18], but the following pair requires residue
(x+1) mod 10 at most2. Width two is excluded by the actual phase2 carry. -/
theorem cycle_second_ne_seventeen (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : 2≤(Q 0).length)
    (hr : (Q 0).headD 0=0)
    (hb : ∀ t, t<4*m → ∀ x∈Q t, x≤18) : second (Q 0)≠17 := by
  intro hs
  have H := cycle_second_rank m Q hm h hw hr hb
  have hsecond (i : Nat) (hi : i<2*m) : second (Q (2*i))=17 := by
    apply (rank_four_iff _).mp
    rw [H.2 i hi,hs]
    rfl
  have hs2 : second (Q 2)=17 := by simpa using hsecond 1 (by omega)
  have hs4 : second (Q (4%(4*m)))=17 := by
    by_cases hh : 4<4*m
    · rw [Nat.mod_eq_of_lt hh]
      simpa using hsecond 2 (by omega)
    · have eq : m=1 := by omega
      subst m
      exact hs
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
      have hbb : b=17 := by simpa [second,E] using hs
      subst a; subst b
      cases T with
      | nil =>
        have L := nineLengths m Q h 2 (by omega)
        rw [E] at L
        cases E2 : Q 2 with
        | nil => simp [E2] at L
        | cons a T =>
          cases T with
          | nil => simp [E2] at L
          | cons b T =>
            have ha : a=0 := by simpa [E2] using h2head
            have hbb : b=17 := by simpa [second,E2] using hs2
            subst a; subst b
            cases T with
            | nil =>
              rw [E2] at e2
              have hl := e2.2.2.1
              simp [norm] at hl
            | cons x A => simp [E2] at L
      | cons x A =>
        rw [E] at e0
        obtain ⟨_,z,D,hD,hlo,hhi⟩ := seventeen_pair x A (Q 1) (Q 2) 1 0 e0 e1 h1head h2head hs2
        rw [hD] at e2
        have H := seventeen_pair z D (Q 3) (Q (4%(4*m))) 0 1 e2 e3 h3head' h4head hs4
        omega

/-- Only the nonsingleton recurrent second-coordinate class survives. -/
theorem cycle_second_rank_two (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : 2≤(Q 0).length)
    (hr : (Q 0).headD 0=0)
    (hb : ∀ t, t<4*m → ∀ x∈Q t, x≤18)
    (i : Nat) (hi : i<2*m) : secondRank (second (Q (2*i)))=2 := by
  have H := cycle_second_rank m Q hm h hw hr hb
  have h9 := cycle_second_ne_nine m Q hm h hw hr
  have h17 := cycle_second_ne_seventeen m Q hm h hw hr hb
  rw [H.2 i hi]
  rcases H.1 with h2 | h4 | h6
  · exact h2
  · exact False.elim (h17 ((rank_four_iff _).mp h4))
  · unfold secondRank at h6
    repeat' first | split at h6 | omega

#print axioms seventeen_pair
#print axioms cycle_second_ne_seventeen
#print axioms cycle_second_rank_two
end NeutralNineCap.TransparentSecondSeventeenCycle
