import P196.W20ScalarT240.Terminal43B14Control

/-!
The saved ten-edge control has its first earlier actual-cap obstruction
at original42. The accepted source head4 and the clock-one stationary
coordinate equations imply that a target prefix11,12,10 has positive
fourth coefficient. The saved row43 has fourth0.

This does not exclude the whole B14/head9 branch or assert extension of
another local control. No constructor or prefix census is used.
Private projection/list/guard helpers are unchanged attributed copies
from Terminal48B14Head. Compilation, replay and axiom audit are pending.
-/
namespace W20ScalarT240.Terminal42B14Boundary
open ExceptionalPrefix PrefixWindow45 JointChargeSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t ≠ 1) (he : partialEdgeB t Q Z c = true) :
    partialRaw t Q c = Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem coordinates42 (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,z,x] dst c = true) :
    dst.getD 1 0 = a%10+(4+(a+(z+(x+c)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (z+a/10)%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 3 0 = (x+(z+a/10)/10)%10+(z+(x+c)/10)%10 := by
  have hout := stationary_output 42 [4,a,z,x] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

private theorem phase42_twelve_ten_fourth_positive (a z x c w : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a,z,x] [11,12,10,w] c = true) :
    1≤w := by
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+c)/10)/10)/10≤1 := by omega
  obtain ⟨e1,e2,e3⟩ := coordinates42 a z x c [11,12,10,w] he
  change 12=a%10+(4+(a+(z+(x+c)/10)/10)/10)%10 at e1
  change 10=(z+a/10)%10+(a+(z+(x+c)/10)/10)%10 at e2
  change w=(x+(z+a/10)/10)%10+(z+(x+c)/10)%10 at e3
  have h2nonnegative : 0≤(z+(x+c)/10)/10 := Nat.zero_le _
  have ha' : a=8 ∨ a=17 := by
    have bits : (a+(z+(x+c)/10)/10)/10=0 ∨
        (a+(z+(x+c)/10)/10)/10=1 := by omega
    rcases bits with bit | bit
    · rw [bit] at e1
      change 12=a%10+4 at e1
      have small : a<10 := by omega
      rw [Nat.mod_eq_of_lt small] at e1
      exact Or.inl (by omega)
    · rw [bit] at e1
      change 12=a%10+5 at e1
      by_cases small : a<10
      · rw [Nat.mod_eq_of_lt small] at e1
        omega
      · have large : 10≤a := by omega
        have quotient : a/10=1 := by omega
        have remainder : a%10=a-10 := by omega
        rw [remainder] at e1
        exact Or.inr (by omega)
  have hz' : z=2 ∨ z=11 := by
    have bits : (z+(x+c)/10)/10=0 ∨ (z+(x+c)/10)/10=1 := by omega
    rcases ha' with ha8 | ha17
    · rw [ha8] at e2
      change 10=z%10+(8+(z+(x+c)/10)/10)%10 at e2
      rcases bits with bit | bit <;> simp [bit] at e2 <;> omega
    · rw [ha17] at e2
      change 10=(z+1)%10+(17+(z+(x+c)/10)/10)%10 at e2
      rcases bits with bit | bit <;> simp [bit] at e2 <;> omega
  have hhi : 1≤(z+(x+c)/10)%10 := by
    rcases hz' with rfl | rfl <;> omega
  omega

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),take_succ_getD Q 2 (by omega),
    take_succ_getD Q 1 (by omega),take_succ_getD Q 0 (by omega)] <;> rfl

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

/-- The fixed ten-edge head9 control cannot occur in a full original cap:
its row43 has precisely the excluded four-prefix. Alternative B14 histories
are not identified with that literal row. -/
theorem caps_phase43_eleven_twelve_ten_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+43) []).take 4≠[11,12,10,0] := by
  intro hbad
  let Q := rows.getD (b+42) []
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+42) (by omega)).source_length
  have p42 := four_prefix Q (by omega)
  have hhead : Q.getD 0 0=4 := by
    have h := caps_head_bulk_except45 width rows hc (b+42) (by omega) (by omega)
    have hp : (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    simpa only [headDigit,Q,hp] using h
  have he := caps_window_partial_edge width rows hc b hb
    42 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 42 (Q.take 4) ((rows.getD (b+43) []).take 4)
    (highCarry (b+42) Q 4)=true at he
  rw [p42,hhead,hbad] at he
  have hg := partial_bounds 42 _ _ _ he
  have hpos := phase42_twelve_ten_fourth_positive
    (Q.getD 1 0) (Q.getD 2 0) (Q.getD 3 0) (highCarry (b+42) Q 4) 0
    (hg.1 _ (by simp)) (hg.1 _ (by simp)) (hg.1 _ (by simp)) hg.2 he
  omega

#print axioms caps_phase43_eleven_twelve_ten_zero_excluded
end W20ScalarT240.Terminal42B14Boundary
