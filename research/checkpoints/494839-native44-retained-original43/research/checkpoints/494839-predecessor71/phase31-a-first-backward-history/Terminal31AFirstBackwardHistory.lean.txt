import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal20To22Profile
import P196.W20ScalarT240.Terminal21SeventeenElevenThirteenEarlier
import P196.W20ScalarT240.Terminal23EightTenNinePriorFive
import P196.W20ScalarT240.Terminal31TenNineThirteenAFirstUniqueHistory

/-!
Original A1 has three correlated earlier21/22 seven-prefix histories.
The third prior is excluded by the actual20 next-coordinate lower bound.
The first prior retains21six12/seven11; the second retains21six7
with seventh2 or6 and its actual high carry. All original rows and
independent offsets are preserved. No new public width or carry premise.
Ten complete existing helper declarations are copied with exact credit.
Source-only: compilation, canonical replay and endpoint audits are pending.
-/
namespace W20ScalarT240.Terminal31AFirstBackwardHistory
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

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

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j < Q.length) :
    Q.getD j 0 = Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    highCarry t Q j = (Q.getD j 0 + highCarry t Q (j + 1)) / 10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj, List.reverse_cons, norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem phase20_third_zero_profiles (p c Z : Nat)
    (hp : p≤18) (hc : c≤1) (hZ : Z=13 ∨ Z=17)
    (hq : (p+c)/10=0)
    (he : (p+1)%10+(9+(p+c)/10)%10=Z) :
    (Z=13 ∧ p=3) ∨ (Z=17 ∧ p=7) := by
  rw [hq] at he
  simp at he
  rcases hZ with thirteen | seventeen <;> omega

private theorem phase20_three_six_fifth (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (he : q%10+(3+(q+c)/10)%10=6) : q=3 ∨ q=12 := by
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem getD_from_take (Q P : List Nat) (n : Nat)
    (h : Q.take n=P) (j : Nat) (hj : j<n) :
    Q.getD j 0=P.getD j 0 := by
  have obs := congrArg (fun R : List Nat => R.getD j 0) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj] using obs

private theorem phase22_five_fourteen_to_ten (D F c : Nat)
    (hD : D=5 ∨ D=14) (hF : F≤18) (hc : c≤1)
    (he : (F+(D+1)/10)%10+(D+(F+c)/10)%10=10) :
    F=5 ∨ F=14 := by
  have bits : (F+c)/10=0 ∨ (F+c)/10=1 := by omega
  rcases hD with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase22_five_fourteen_to_nine (D F Z c : Nat)
    (hD : D=5 ∨ D=14) (hF : F=5 ∨ F=14)
    (hZ : Z≤18) (hc : c≤1)
    (he : (Z+(F+(D+1)/10)/10)%10+(F+(Z+c)/10)%10=9) :
    Z=4 ∨ Z=13 := by
  have bits : (Z+c)/10=0 ∨ (Z+c)/10=1 := by omega
  rcases hD with rfl | rfl <;> rcases hF with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase20_three_twelve_to_two (q r c : Nat)
    (hq : q=3 ∨ q=12) (hr : r≤18) (hc : c≤1)
    (he : (r+q/10)%10+(q+(r+c)/10)%10=2) :
    q=12 ∧ r=9 ∧ c=0 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_three_twelve_to_seven (q r c : Nat)
    (hq : q=3 ∨ q=12) (hr : r≤18) (hc : c≤1)
    (he : (r+q/10)%10+(q+(r+c)/10)%10=7) :
    r=4 ∨ r=13 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_four_thirteen_next_lower (r z c L U : Nat)
    (hr : r=4 ∨ r=13) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(r+(z+c)/10)%10=U) : 3≤U := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_nine_to_twelve_seventeen (z c U : Nat)
    (hz : z≤18) (hc : c≤1) (hU : U=12 ∨ U=17)
    (zero : (z+c)/10=0)
    (he : (z+1)%10+(9+(z+c)/10)%10=U) :
    (U=12 ∧ z=2) ∨ (U=17 ∧ z=7) := by
  simp [zero] at he
  rcases hU with twelve | seventeen <;> omega

private theorem phase20_two_next_upper (z c L U : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(2+(z+c)/10)%10=U) : U≤12 := by
  have low : (z+L)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase20_seven_next_lower (z c L U : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(7+(z+c)/10)%10=U) : 7≤U := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase20_eight_seventeen_next_lower (r z c L U : Nat)
    (hr : r=8 ∨ r=17) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(r+(z+c)/10)%10=U) : 7≤U := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase21_zero_low_high_five_fourteen (u c F : Nat)
    (hu : u≤18) (hc : c≤1) (hF : F=5 ∨ F=14)
    (one : (u+c)/10=1) (he : u%10+(u+c)%10=F) :
    (u=12 ∧ F=5 ∧ c=1) ∨ (u=17 ∧ F=14 ∧ c=0) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hF with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase21_zero_low_zero_five_fourteen (u c F : Nat)
    (hu : u≤18) (hc : c≤1) (hF : F=5 ∨ F=14)
    (zero : (u+c)/10=0) (he : u%10+(u+c)%10=F) :
    (u=2 ∧ F=5 ∧ c=1) ∨ (u=7 ∧ F=14 ∧ c=0) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hF with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase21_one_low_zero_five_fourteen (u c F : Nat)
    (hu : u≤18) (hc : c≤1) (hF : F=5 ∨ F=14)
    (zero : (u+c)/10=0) (he : (u+1)%10+(u+c)%10=F) :
    (u=2 ∧ F=5 ∧ c=0) ∨ (u=6 ∧ F=14 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hF with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase21_one_low_high_four_thirteen (u c Z : Nat)
    (hu : u≤18) (hc : c≤1) (hZ : Z=4 ∨ Z=13)
    (one : (u+c)/10=1) (he : (u+1)%10+(u+c)%10=Z) :
    (u=11 ∧ Z=4 ∧ c=1) ∨ (u=16 ∧ Z=13 ∧ c=0) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hZ with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase21_one_low_zero_four_thirteen (u c Z : Nat)
    (hu : u≤18) (hc : c≤1) (hZ : Z=4 ∨ Z=13)
    (zero : (u+c)/10=0) (he : (u+1)%10+(u+c)%10=Z) :
    (u=1 ∧ Z=4 ∧ c=1) ∨ (u=6 ∧ Z=13 ∧ c=0) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hZ with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase21_zero_low_zero_four_thirteen (u c Z : Nat)
    (hu : u≤18) (hc : c≤1) (hZ : Z=4 ∨ Z=13)
    (zero : (u+c)/10=0) (he : u%10+(u+c)%10=Z) :
    (u=2 ∧ Z=4 ∧ c=0) ∨ (u=6 ∧ Z=13 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hZ with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem caps_A1_low_prior_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw8 : 8≤width)
    (D V : Nat)
    (choice : (D=5 ∧ V=2 ∧ highCarry (b+21) (rows.getD (b+21) []) 5=1) ∨
      (D=14 ∧ V=7 ∧ highCarry (b+21) (rows.getD (b+21) []) 5=0))
    (h21 : (rows.getD (b+21) []).take 5=[9,5,13,6,V])
    (h22 : (rows.getD (b+22) []).take 5=[18,11,6,13,D])
    (h23 : (rows.getD (b+23) []).take 7=[16,11,8,10,9,10,9]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    ((Q 21).take 7=[9,5,13,6,2,12,11] ∧ c 21 5=1 ∧ c 21 6=1 ∧ c 21 7=1 ∧
      (Q 22).take 7=[18,11,6,13,5,5,4]) ∨
    ((Q 21).take 7=[9,5,13,6,7,7,2] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=0 ∧
      (Q 22).take 7=[18,11,6,13,14,14,4]) ∨
    ((Q 21).take 7=[9,5,13,6,7,7,6] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=1 ∧
      (Q 22).take 7=[18,11,6,13,14,14,13]) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (D=5 ∧ V=2 ∧ c 21 5=1) ∨ (D=14 ∧ V=7 ∧ c 21 5=0) at choice
  change (Q 21).take 5=[9,5,13,6,V] at h21
  change (Q 22).take 5=[18,11,6,13,D] at h22
  change (Q 23).take 7=[16,11,8,10,9,10,9] at h23
  change ((Q 21).take 7=[9,5,13,6,2,12,11] ∧ c 21 5=1 ∧ c 21 6=1 ∧ c 21 7=1 ∧
      (Q 22).take 7=[18,11,6,13,5,5,4]) ∨
    ((Q 21).take 7=[9,5,13,6,7,7,2] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=0 ∧
      (Q 22).take 7=[18,11,6,13,14,14,4]) ∨
    ((Q 21).take 7=[9,5,13,6,7,7,6] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=1 ∧
      (Q 22).take 7=[18,11,6,13,14,14,13])
  have hD : D=5 ∨ D=14 := by rcases choice with lo | hi <;> omega
  have lowV : V/10=0 := by rcases choice with lo | hi <;> omega
  have hlen (s : Nat) (hs : s≤23) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have original := Terminal20To22Profile.caps_phase20_to22_profile width rows hc b hb
  have second20 : a 20 1=15 := original.1
  have third20 : a 20 2=9 := original.2.1
  have high20three : c 20 3=0 := original.2.2.1
  have head := caps_head_bulk_except45 width rows hc (b+20) (by omega) (by omega)
  have headValue : (leftRow (b+20)).getD (cut (b+20)%20) 0=12 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head20 : a 20 0=12 := head.trans headValue
  have p20three : (Q 20).take 3=[12,15,9] := by
    have hh := three_prefix (Q 20) (by have := hlen 20 (by decide); omega)
    change (Q 20).take 3=[a 20 0,a 20 1,a 20 2] at hh
    simpa only [head20,second20,third20] using hh
  have p20four : (Q 20).take 4=[12,15,9,a 20 3] := by
    rw [take_succ_getD (Q 20) 3
      (by have := hlen 20 (by decide); omega),p20three] <;> rfl
  have p21three : (Q 21).take 3=[9,5,13] := by
    simpa only [List.take_take] using congrArg (List.take 3) h21
  have p21four : (Q 21).take 4=[9,5,13,6] := by
    simpa only [List.take_take] using congrArg (List.take 4) h21
  have p21six : (Q 21).take 6=[9,5,13,6,V,a 21 5] := by
    rw [take_succ_getD (Q 21) 5
      (by have := hlen 21 (by decide); omega),h21] <;> rfl
  have p22six : (Q 22).take 6=[18,11,6,13,D,a 22 5] := by
    rw [take_succ_getD (Q 22) 5
      (by have := hlen 22 (by decide); omega),h22] <;> rfl

  have e20four := caps_window_partial_edge width rows hc b hb
    20 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 4) ((Q 21).take 3) (c 20 4)=true at e20four
  rw [p20four,p21three] at e20four
  have g20four := partial_bounds _ _ _ _ e20four
  have out20four := moving_output 20 _ _ _ (by decide) e20four
  have eq20four := congrArg (fun P : List Nat => P.getD 2 0) out20four
  change (a 20 3+1)%10+(9+(a 20 3+c 20 4)/10)%10=13 at eq20four
  have step20three := high_carry_step (b+20) (Q 20) 3
    (by have := hlen 20 (by decide); omega)
  change c 20 3=(a 20 3+c 20 4)/10 at step20three
  have domain20four := phase20_third_zero_profiles (a 20 3) (c 20 4) 13
    (g20four.1 _ (by simp)) g20four.2 (Or.inl rfl)
    (step20three.symm.trans high20three) eq20four
  have fourth20 : a 20 3=3 := by rcases domain20four with lo | hi <;> omega
  rw [fourth20] at p20four
  have p20five : (Q 20).take 5=[12,15,9,3,a 20 4] := by
    rw [take_succ_getD (Q 20) 4
      (by have := hlen 20 (by decide); omega),p20four] <;> rfl
  have p20six : (Q 20).take 6=[12,15,9,3,a 20 4,a 20 5] := by
    rw [take_succ_getD (Q 20) 5
      (by have := hlen 20 (by decide); omega),p20five] <;> rfl
  have p20seven : (Q 20).take 7=[12,15,9,3,a 20 4,a 20 5,a 20 6] := by
    rw [take_succ_getD (Q 20) 6
      (by have := hlen 20 (by decide); omega),p20six] <;> rfl

  have e20five := caps_window_partial_edge width rows hc b hb
    20 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 5) ((Q 21).take 4) (c 20 5)=true at e20five
  rw [p20five,p21four] at e20five
  have g20five := partial_bounds _ _ _ _ e20five
  have out20five := moving_output 20 _ _ _ (by decide) e20five
  have eq20five := congrArg (fun P : List Nat => P.getD 3 0) out20five
  change (a 20 4)%10+(3+(a 20 4+c 20 5)/10)%10=6 at eq20five
  have fifth20 := phase20_three_six_fifth (a 20 4) (c 20 5)
    (g20five.1 _ (by simp)) g20five.2 eq20five

  have e20six := caps_window_partial_edge width rows hc b hb
    20 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 6) ((Q 21).take 5) (c 20 6)=true at e20six
  rw [p20six,h21] at e20six
  have g20six := partial_bounds _ _ _ _ e20six
  have out20six := moving_output 20 _ _ _ (by decide) e20six
  have eq20six := congrArg (fun P : List Nat => P.getD 4 0) out20six
  change (a 20 5+(a 20 4)/10)%10+
    (a 20 4+(a 20 5+c 20 6)/10)%10=V at eq20six

  have e20seven := caps_window_partial_edge width rows hc b hb
    20 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 7) ((Q 21).take 6) (c 20 7)=true at e20seven
  rw [p20seven,p21six] at e20seven
  have g20seven := partial_bounds _ _ _ _ e20seven
  have out20seven := moving_output 20 _ _ _ (by decide) e20seven
  have eq20seven := congrArg (fun P : List Nat => P.getD 5 0) out20seven
  change (a 20 6+(a 20 5+(a 20 4)/10)/10)%10+
    (a 20 5+(a 20 6+c 20 7)/10)%10=a 21 5 at eq20seven
  have step20six := high_carry_step (b+20) (Q 20) 6
    (by have := hlen 20 (by decide); omega)
  change c 20 6=(a 20 6+c 20 7)/10 at step20six

  have p20eight : (Q 20).take 8=[12,15,9,3,a 20 4,a 20 5,a 20 6,a 20 7] := by
    rw [take_succ_getD (Q 20) 7 (by have := hlen 20 (by decide); omega),p20seven] <;> rfl
  have p21seven : (Q 21).take 7=[9,5,13,6,V,a 21 5,a 21 6] := by
    rw [take_succ_getD (Q 21) 6 (by have := hlen 21 (by decide); omega),p21six] <;> rfl
  have p22seven : (Q 22).take 7=[18,11,6,13,D,a 22 5,a 22 6] := by
    rw [take_succ_getD (Q 22) 6 (by have := hlen 22 (by decide); omega),p22six] <;> rfl
  have p23six : (Q 23).take 6=[16,11,8,10,9,10] := by
    simpa only [List.take_take] using congrArg (List.take 6) h23

  have e20eight := caps_window_partial_edge width rows hc b hb
    20 (by decide) 8 (by decide) hw8
  change partialEdgeB 20 ((Q 20).take 8) ((Q 21).take 7) (c 20 8)=true at e20eight
  rw [p20eight,p21seven] at e20eight
  have g20eight := partial_bounds _ _ _ _ e20eight
  have out20eight := moving_output 20 _ _ _ (by decide) e20eight
  have eq20eight := congrArg (fun P : List Nat => P.getD 6 0) out20eight
  change (a 20 7+(a 20 6+(a 20 5+(a 20 4)/10)/10)/10)%10+
    (a 20 6+(a 20 7+c 20 8)/10)%10=a 21 6 at eq20eight

  have e22six := caps_window_partial_edge width rows hc b hb
    22 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 6) ((Q 23).take 6) (c 22 6)=true at e22six
  rw [p22six,p23six] at e22six
  have g22six := partial_bounds _ _ _ _ e22six
  have out22six := stationary_output 22 _ _ _ (by decide) e22six
  have eq22six := congrArg (fun P : List Nat => P.getD 5 0) out22six
  change (a 22 5+(D+1)/10)%10+(D+(a 22 5+c 22 6)/10)%10=10 at eq22six
  have sixth22 := phase22_five_fourteen_to_ten D (a 22 5) (c 22 6)
    hD (g22six.1 _ (by simp)) g22six.2 eq22six

  have e22seven := caps_window_partial_edge width rows hc b hb
    22 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 7) ((Q 23).take 7) (c 22 7)=true at e22seven
  rw [p22seven,h23] at e22seven
  have g22seven := partial_bounds _ _ _ _ e22seven
  have out22seven := stationary_output 22 _ _ _ (by decide) e22seven
  have eq22seven := congrArg (fun P : List Nat => P.getD 6 0) out22seven
  change (a 22 6+(a 22 5+(D+1)/10)/10)%10+
    (a 22 5+(a 22 6+c 22 7)/10)%10=9 at eq22seven
  have seventh22 := phase22_five_fourteen_to_nine D (a 22 5) (a 22 6) (c 22 7)
    hD sixth22 (g22seven.1 _ (by simp)) g22seven.2 eq22seven

  have e21six := caps_window_partial_edge width rows hc b hb
    21 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 21 ((Q 21).take 6) ((Q 22).take 6) (c 21 6)=true at e21six
  rw [p21six,p22six] at e21six
  have g21six := partial_bounds _ _ _ _ e21six
  have out21six := stationary_output 21 _ _ _ (by decide) e21six
  have eq21six := congrArg (fun P : List Nat => P.getD 5 0) out21six
  change (a 21 5+V/10)%10+(a 21 5+c 21 6)%10=a 22 5 at eq21six
  simp only [lowV,Nat.add_zero] at eq21six
  have step21five := high_carry_step (b+21) (Q 21) 5
    (by have := hlen 21 (by decide); omega)
  change c 21 5=(a 21 5+c 21 6)/10 at step21five

  have e21seven := caps_window_partial_edge width rows hc b hb
    21 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 21 ((Q 21).take 7) ((Q 22).take 7) (c 21 7)=true at e21seven
  rw [p21seven,p22seven] at e21seven
  have g21seven := partial_bounds _ _ _ _ e21seven
  have out21seven := stationary_output 21 _ _ _ (by decide) e21seven
  have eq21seven := congrArg (fun P : List Nat => P.getD 6 0) out21seven
  change (a 21 6+(a 21 5+V/10)/10)%10+
    (a 21 6+c 21 7)%10=a 22 6 at eq21seven
  have step21six := high_carry_step (b+21) (Q 21) 6
    (by have := hlen 21 (by decide); omega)
  change c 21 6=(a 21 6+c 21 7)/10 at step21six

  rcases choice with ⟨rfl,rfl,one⟩ | ⟨rfl,rfl,zero⟩
  · have rprofile := phase20_three_twelve_to_two (a 20 4) (a 20 5) (c 20 6)
      fifth20 (g20six.1 _ (by simp)) g20six.2 eq20six
    have source21 := phase21_zero_low_high_five_fourteen (a 21 5) (c 21 6) (a 22 5)
      (g21six.1 _ (by simp)) g21six.2 sixth22
      (step21five.symm.trans one) eq21six
    have sixth21 : a 21 5=12 ∨ a 21 5=17 := by
      rcases source21 with low | high <;> omega
    have zero206 : (a 20 6+c 20 7)/10=0 :=
      step20six.symm.trans rprofile.2.2
    have eq20nine : (a 20 6+1)%10+(9+(a 20 6+c 20 7)/10)%10=a 21 5 := by
      simpa only [rprofile.1,rprofile.2.1] using eq20seven
    have source20 := phase20_nine_to_twelve_seventeen (a 20 6) (c 20 7) (a 21 5)
      (g20seven.1 _ (by simp)) g20seven.2 sixth21 zero206 eq20nine
    rcases source21 with selected | selected
    · have seventh20 : a 20 6=2 := by
        rcases source20 with low | high <;> omega
      have e20 := eq20eight
      rw [seventh20] at e20
      have upper := phase20_two_next_upper (a 20 7) (c 20 8)
        ((2+(a 20 5+(a 20 4)/10)/10)/10) (a 21 6)
        (g20eight.1 _ (by simp)) g20eight.2 e20
      have e21 : (a 21 6+1)%10+(a 21 6+c 21 7)%10=a 22 6 := by
        simpa only [selected.1] using eq21seven
      have seventh21 := phase21_one_low_high_four_thirteen (a 21 6) (c 21 7) (a 22 6)
        (g21seven.1 _ (by simp)) g21seven.2 seventh22
        (step21six.symm.trans selected.2.2) e21
      rcases seventh21 with small | large
      · refine Or.inl ⟨?_,one,selected.2.2,small.2.2,?_⟩
        · simpa only [selected.1,small.1] using p21seven
        · simpa only [selected.2.1,small.2.1] using p22seven
      · omega
    · have seventh20 : a 20 6=7 := by
        rcases source20 with low | high <;> omega
      have e20 := eq20eight
      rw [seventh20] at e20
      have lower := phase20_seven_next_lower (a 20 7) (c 20 8)
        ((7+(a 20 5+(a 20 4)/10)/10)/10) (a 21 6)
        (g20eight.1 _ (by simp)) g20eight.2 e20
      have e21 : (a 21 6+1)%10+(a 21 6+c 21 7)%10=a 22 6 := by
        simpa only [selected.1] using eq21seven
      have seventh21 := phase21_one_low_zero_four_thirteen (a 21 6) (c 21 7) (a 22 6)
        (g21seven.1 _ (by simp)) g21seven.2 seventh22
        (step21six.symm.trans selected.2.2) e21
      rcases seventh21 with small | large <;> omega
  · have sixth20 := phase20_three_twelve_to_seven (a 20 4) (a 20 5) (c 20 6)
      fifth20 (g20six.1 _ (by simp)) g20six.2 eq20six
    have lower := phase20_four_thirteen_next_lower (a 20 5) (a 20 6) (c 20 7)
      ((a 20 5+(a 20 4)/10)/10) (a 21 5)
      sixth20 (g20seven.1 _ (by simp)) g20seven.2 eq20seven
    have source21 := phase21_zero_low_zero_five_fourteen (a 21 5) (c 21 6) (a 22 5)
      (g21six.1 _ (by simp)) g21six.2 sixth22
      (step21five.symm.trans zero) eq21six
    have selected : a 21 5=7 ∧ a 22 5=14 ∧ c 21 6=0 := by
      rcases source21 with small | large
      · omega
      · exact large
    have e21 : (a 21 6)%10+(a 21 6+c 21 7)%10=a 22 6 := by
      simpa only [selected.1] using eq21seven
    have seventh21 := phase21_zero_low_zero_four_thirteen (a 21 6) (c 21 7) (a 22 6)
      (g21seven.1 _ (by simp)) g21seven.2 seventh22
      (step21six.symm.trans selected.2.2) e21
    rcases seventh21 with small | large
    · refine Or.inr (Or.inl ⟨?_,zero,selected.2.2,small.2.2,?_⟩)
      · simpa only [selected.1,small.1] using p21seven
      · simpa only [selected.2.1,small.2.1] using p22seven
    · refine Or.inr (Or.inr ⟨?_,zero,selected.2.2,large.2.2,?_⟩)
      · simpa only [selected.1,large.1] using p21seven
      · simpa only [selected.2.1,large.2.1] using p22seven

private theorem caps_A1_third_prior_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw7 : 7≤width)
    (h21 : (rows.getD (b+21) []).take 5=[9,5,17,11,12])
    (high21 : highCarry (b+21) (rows.getD (b+21) []) 5=0)
    (h22 : (rows.getD (b+22) []).take 5=[18,11,15,4,5])
    (h23 : (rows.getD (b+23) []).take 6=[16,11,8,10,9,10]) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 21).take 5=[9,5,17,11,12] at h21
  change c 21 5=0 at high21
  change (Q 22).take 5=[18,11,15,4,5] at h22
  change (Q 23).take 6=[16,11,8,10,9,10] at h23
  have hlen (s : Nat) (hs : s≤23) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have earlier := Terminal21SeventeenElevenThirteenEarlier.caps_phase21_seventeen_eleven_earlier_six
    width rows hc b hb 12 (Or.inl rfl) h21
  have history20 : (Q 20).take 5=[12,15,9,7,13] ∧ (a 20 5=8 ∨ a 20 5=17) := by
    rcases earlier.2 with small | middle | large
    · refine ⟨?_,Or.inl ?_⟩
      · simpa only [List.take_take] using congrArg (List.take 5) small.2.1
      · exact getD_from_take (Q 20) _ 6 small.2.1 5 (by decide)
    · refine ⟨?_,Or.inr ?_⟩
      · simpa only [List.take_take] using congrArg (List.take 5) middle.2.1
      · exact getD_from_take (Q 20) _ 6 middle.2.1 5 (by decide)
    · have impossible : (12:Nat)=13 := large.1
      omega
  have p20six : (Q 20).take 6=[12,15,9,7,13,a 20 5] := by
    rw [take_succ_getD (Q 20) 5
      (by have := hlen 20 (by decide); omega),history20.1] <;> rfl
  have p20seven : (Q 20).take 7=[12,15,9,7,13,a 20 5,a 20 6] := by
    rw [take_succ_getD (Q 20) 6
      (by have := hlen 20 (by decide); omega),p20six] <;> rfl
  have p21six : (Q 21).take 6=[9,5,17,11,12,a 21 5] := by
    rw [take_succ_getD (Q 21) 5
      (by have := hlen 21 (by decide); omega),h21] <;> rfl
  have p22six : (Q 22).take 6=[18,11,15,4,5,a 22 5] := by
    rw [take_succ_getD (Q 22) 5
      (by have := hlen 22 (by decide); omega),h22] <;> rfl
  have e22six := caps_window_partial_edge width rows hc b hb
    22 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 6) ((Q 23).take 6) (c 22 6)=true at e22six
  rw [p22six,h23] at e22six
  have g22six := partial_bounds _ _ _ _ e22six
  have out22six := stationary_output 22 _ _ _ (by decide) e22six
  have eq22six := congrArg (fun P : List Nat => P.getD 5 0) out22six
  change (a 22 5)%10+(5+(a 22 5+c 22 6)/10)%10=10 at eq22six
  have sixth22 := phase22_five_fourteen_to_ten 5 (a 22 5) (c 22 6)
    (Or.inl rfl) (g22six.1 _ (by simp)) g22six.2 eq22six
  have e21six := caps_window_partial_edge width rows hc b hb
    21 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 21 ((Q 21).take 6) ((Q 22).take 6) (c 21 6)=true at e21six
  rw [p21six,p22six] at e21six
  have g21six := partial_bounds _ _ _ _ e21six
  have out21six := stationary_output 21 _ _ _ (by decide) e21six
  have eq21six := congrArg (fun P : List Nat => P.getD 5 0) out21six
  change (a 21 5+1)%10+(a 21 5+c 21 6)%10=a 22 5 at eq21six
  have step21five := high_carry_step (b+21) (Q 21) 5
    (by have := hlen 21 (by decide); omega)
  change c 21 5=(a 21 5+c 21 6)/10 at step21five
  have small := phase21_one_low_zero_five_fourteen (a 21 5) (c 21 6) (a 22 5)
    (g21six.1 _ (by simp)) g21six.2 sixth22
    (step21five.symm.trans high21) eq21six
  have e20seven := caps_window_partial_edge width rows hc b hb
    20 (by decide) 7 (by decide) hw7
  change partialEdgeB 20 ((Q 20).take 7) ((Q 21).take 6) (c 20 7)=true at e20seven
  rw [p20seven,p21six] at e20seven
  have g20seven := partial_bounds _ _ _ _ e20seven
  have out20seven := moving_output 20 _ _ _ (by decide) e20seven
  have eq20seven := congrArg (fun P : List Nat => P.getD 5 0) out20seven
  change (a 20 6+(a 20 5+1)/10)%10+
    (a 20 5+(a 20 6+c 20 7)/10)%10=a 21 5 at eq20seven
  have large := phase20_eight_seventeen_next_lower (a 20 5) (a 20 6) (c 20 7)
    ((a 20 5+1)/10) (a 21 5) history20.2
    (g20seven.1 _ (by simp)) g20seven.2 eq20seven
  rcases small with two | six <;> omega

theorem caps_phase31_ten_nine_thirteen_A_first_backward_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,1,1]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    8≤width ∧ (((Q 21).take 7=[9,5,13,6,2,12,11] ∧ c 21 5=1 ∧ c 21 6=1 ∧ c 21 7=1 ∧
      (Q 22).take 7=[18,11,6,13,5,5,4]) ∨
    ((Q 21).take 7=[9,5,13,6,7,7,2] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=0 ∧
      (Q 22).take 7=[18,11,6,13,14,14,4]) ∨
    ((Q 21).take 7=[9,5,13,6,7,7,6] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=1 ∧
      (Q 22).take 7=[18,11,6,13,14,14,13])) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change 8≤width ∧ (((Q 21).take 7=[9,5,13,6,2,12,11] ∧ c 21 5=1 ∧ c 21 6=1 ∧ c 21 7=1 ∧
      (Q 22).take 7=[18,11,6,13,5,5,4]) ∨
    ((Q 21).take 7=[9,5,13,6,7,7,2] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=0 ∧
      (Q 22).take 7=[18,11,6,13,14,14,4]) ∨
    ((Q 21).take 7=[9,5,13,6,7,7,6] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=1 ∧
      (Q 22).take 7=[18,11,6,13,14,14,13]))
  have unique :=
    Terminal31TenNineThirteenAFirstUniqueHistory.caps_phase31_ten_nine_thirteen_A_first_unique_history
      width rows hc b hb h31 h27 h25
  have hw8 : 8≤width := unique.1
  have h23seven : (Q 23).take 7=[16,11,8,10,9,10,9] := unique.2.2.1
  have h23five : (Q 23).take 5=[16,11,8,10,9] := by
    simpa only [List.take_take] using congrArg (List.take 5) h23seven
  have h23six : (Q 23).take 6=[16,11,8,10,9,10] := by
    simpa only [List.take_take] using congrArg (List.take 6) h23seven
  have prior := Terminal23EightTenNinePriorFive.caps_phase23_eight_ten_nine_prior_five
    width rows hc b hb h23five
  refine ⟨hw8,?_⟩
  rcases prior with ⟨p22,p21,high⟩ | ⟨p22,p21,high⟩ | ⟨p22,p21,high⟩
  · exact caps_A1_low_prior_seven width rows hc b hb hw8 5 2
      (Or.inl ⟨rfl,rfl,high⟩) p21 p22 h23seven
  · exact caps_A1_low_prior_seven width rows hc b hb hw8 14 7
      (Or.inr ⟨rfl,rfl,high⟩) p21 p22 h23seven
  · exact False.elim (caps_A1_third_prior_impossible width rows hc b hb
      (by omega) p21 high p22 h23six)

end W20ScalarT240.Terminal31AFirstBackwardHistory
