import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

namespace W20ScalarT240.Terminal14SecondLowerBound
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem phase12_five_fourteen (p c : Nat)
    (hp : p≤18) (hc : c≤1)
    (hout : p%10+(3+(p+c)/10)%10=8) : p=5 ∨ p=14 := by
  have hbit : (p+c)/10≤1 := by omega
  have hmod : (3+(p+c)/10)%10=3+(p+c)/10 := by omega
  rw [hmod] at hout
  have bits : (p+c)/10=0 ∨ (p+c)/10=1 := by omega
  rcases bits with bit | bit
  · rw [bit] at hout
    exact Or.inl (by omega)
  · rw [bit] at hout
    exact Or.inr (by omega)

private theorem phase12_high_digit_lower (p k : Nat)
    (hp : p=5 ∨ p=14) (hk : k≤1) : 4≤(p+k)%10 := by
  rcases hp with rfl | rfl
  · have hmod : (5+k)%10=5+k := by omega
    rw [hmod]
    omega
  · have hmod : (14+k)%10=4+k := by omega
    rw [hmod]
    omega

private theorem phase13_eight_lower (p c z : Nat)
    (hp0 : 4≤p) (hp : p≤18) (hc : c≤1)
    (hhead : 9+(8+(p+c)/10)%10=17)
    (hsecond : p%10+(p+c)%10=z) : 8≤z := by
  have hbit : (p+c)/10≤1 := by omega
  have hzero : (p+c)/10=0 := by omega
  have hsmall : p+c<10 := by omega
  have hp_small : p<10 := by omega
  rw [Nat.mod_eq_of_lt hp_small,Nat.mod_eq_of_lt hsmall] at hsecond
  omega

/-- The original12 moving edge and original13 stationary edge force this
bound on the SAME actual14 second coefficient, with no extra history premise. -/
theorem caps_phase14_second_ge_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    8≤(rows.getD (b+14) []).getD 1 0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change 8≤a 14 1
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤14) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤14) (k : Nat) (hk : k<3) :
      (Q s).take (k+1)=(Q s).take k++[a s k] := by
    exact take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have bulk : (leftRow (b+12)).getD (cut (b+12)%20) 0=3 ∧
      (leftRow (b+13)).getD (cut (b+13)%20) 0=8 ∧
      (leftRow (b+14)).getD (cut (b+14)%20) 0=17 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head12 : a 12 0=3 :=
    (caps_head_bulk_except45 width rows hc (b+12) (by omega) (by omega)).trans bulk.1
  have head13 : a 13 0=8 :=
    (caps_head_bulk_except45 width rows hc (b+13) (by omega) (by omega)).trans bulk.2.1
  have head14 : a 14 0=17 :=
    (caps_head_bulk_except45 width rows hc (b+14) (by omega) (by omega)).trans bulk.2.2
  have p12 : (Q 12).take 3=[3,a 12 1,a 12 2] := by
    rw [append 12 (by decide) 2 (by decide),append 12 (by decide) 1 (by decide),
      append 12 (by decide) 0 (by decide)]
    change [a 12 0,a 12 1,a 12 2]=[3,a 12 1,a 12 2]
    rw [head12]
  have p13 : (Q 13).take 2=[8,a 13 1] := by
    rw [append 13 (by decide) 1 (by decide),append 13 (by decide) 0 (by decide)]
    change [a 13 0,a 13 1]=[8,a 13 1]
    rw [head13]
  have p14 : (Q 14).take 2=[17,a 14 1] := by
    rw [append 14 (by decide) 1 (by decide),append 14 (by decide) 0 (by decide)]
    change [a 14 0,a 14 1]=[17,a 14 1]
    rw [head14]
  have e12 := caps_window_partial_edge width rows hc b hb
    12 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 12 ((Q 12).take 3) ((Q 13).take 2) (c 12 3)=true at e12
  rw [p12,p13] at e12
  have g12 := partial_bounds _ _ _ _ e12
  have out12 := moving_output 12 _ _ _ (by decide) e12
  have first12 := congrArg (fun P : List Nat => P.getD 0 0) out12
  have second12 := congrArg (fun P : List Nat => P.getD 1 0) out12
  change (a 12 1)%10+(3+(a 12 1+(a 12 2+c 12 3)/10)/10)%10=8 at first12
  change (a 12 2+(a 12 1)/10)%10+(a 12 1+(a 12 2+c 12 3)/10)%10=a 13 1 at second12
  have bound12 : a 12 2≤18 := g12.1 _ (by simp)
  have boundc12 : c 12 3≤1 := g12.2
  have high12 : (a 12 2+c 12 3)/10≤1 := by omega
  have dom12 := phase12_five_fourteen _ _ (g12.1 _ (by simp)) high12 first12
  have high_digit_lower := phase12_high_digit_lower (a 12 1)
    ((a 12 2+c 12 3)/10) dom12 high12
  have lower13 : 4≤a 13 1 := by omega
  have e13 := caps_window_partial_edge width rows hc b hb
    13 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 13 ((Q 13).take 2) ((Q 14).take 2) (c 13 2)=true at e13
  rw [p13,p14] at e13
  have g13 := partial_bounds _ _ _ _ e13
  have out13 := stationary_output 13 _ _ _ (by decide) e13
  have first13 := congrArg (fun P : List Nat => P.getD 0 0) out13
  have second13 := congrArg (fun P : List Nat => P.getD 1 0) out13
  change 9+(8+(a 13 1+c 13 2)/10)%10=17 at first13
  change (a 13 1)%10+(a 13 1+c 13 2)%10=a 14 1 at second13
  exact phase13_eight_lower _ _ _ lower13 (g13.1 _ (by simp)) g13.2 first13 second13

#print axioms caps_phase14_second_ge_eight

end W20ScalarT240.Terminal14SecondLowerBound
