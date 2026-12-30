import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail
import P196.W20ScalarT240.Tail

/-!
The low original16--18 history fixes the three original18 tail coordinates
to12 and the corresponding original17 coordinates to6 with actual high
carries0. Each moving original16 edge is taken at its own actual depth.
All private declarations are exact copies from the reviewed original20
tail refinement. No additional scalar lemma or selected A1 premise is used.
Source only: elaboration, kernel replay and axiom audit remain pending.
-/
namespace W20ScalarT240.Terminal16LowTailRefinement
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

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem three_twelve_output_lower (s z c L U : Nat)
    (hs : s=3 ∨ s=12) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(s+(z+c)/10)%10=U) : 2≤U := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase18_three_twelve_to_six (s z c : Nat)
    (hs : s=3 ∨ s=12) (hz : z≤18) (hc : c≤1)
    (he : (z+s/10)%10+(s+(z+c)/10)%10=6) :
    z=3 ∨ z=12 := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase19_zero_three_twelve_lowzero (z c Y : Nat)
    (hz : z≤18) (hc : c≤1) (hY : Y=3 ∨ Y=12)
    (zero : (z+c)/10=0)
    (he : z%10+(z+c)%10=Y) :
    (z=1 ∧ c=1 ∧ Y=3) ∨ (z=6 ∧ c=0 ∧ Y=12) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hY with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem carry_stable_below_nine (d L : Nat)
    (hd : d%10≤8) (hL : L≤1) : (d+L)/10=d/10 := by
  omega

theorem caps_phase16_low_tail_refinement
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw8 : 8≤width)
    (p q r s A B C : Nat)
    (hp : p=2 ∨ p=11) (hq : q=5 ∨ q=14)
    (hr : r=1 ∨ r=10) (hs : s=3 ∨ s=12)
    (hA : A=3 ∨ A=12) (hB : B=3 ∨ B=12) (hC : C=3 ∨ C=12)
    (h16 : (rows.getD (b+16) []).take 5=[17,p,q,r,s])
    (h17 : (rows.getD (b+17) []).take 4=[10,7,6,4])
    (h174 : highCarry (b+17) (rows.getD (b+17) []) 4=0)
    (h18 : (rows.getD (b+18) []).take 7=[1,15,12,8,A,B,C]) :
    A=12 ∧ B=12 ∧ C=12 ∧
    (rows.getD (b+17) []).take 7=[10,7,6,4,6,6,6] ∧
    highCarry (b+17) (rows.getD (b+17) []) 5=0 ∧
    highCarry (b+17) (rows.getD (b+17) []) 6=0 ∧
    highCarry (b+17) (rows.getD (b+17) []) 7=0 ∧
    ((rows.getD (b+16) []).getD 5 0=3 ∨
      (rows.getD (b+16) []).getD 5 0=12) ∧
    ((rows.getD (b+16) []).getD 6 0=3 ∨
      (rows.getD (b+16) []).getD 6 0=12) := by
  let Q (t : Nat) := rows.getD (b+t) []
  let a (t i : Nat) := (Q t).getD i 0
  let c (t k : Nat) := highCarry (b+t) (Q t) k
  change (Q 16).take 5=[17,p,q,r,s] at h16
  change (Q 17).take 4=[10,7,6,4] at h17
  change c 17 4=0 at h174
  change (Q 18).take 7=[1,15,12,8,A,B,C] at h18
  change A=12 ∧ B=12 ∧ C=12 ∧
    (Q 17).take 7=[10,7,6,4,6,6,6] ∧
    c 17 5=0 ∧ c 17 6=0 ∧ c 17 7=0 ∧
    (a 16 5=3 ∨ a 16 5=12) ∧ (a 16 6=3 ∨ a 16 6=12)
  have hlen (t : Nat) (ht : t≤18) : (Q t).length=width :=
    (caps_head_data width rows hc (b+t) (by omega)).source_length
  have p16six : (Q 16).take 6=[17,p,q,r,s,a 16 5] := by
    rw [take_succ_getD (Q 16) 5
      (by have := hlen 16 (by decide); omega),h16] <;> rfl
  have p16seven : (Q 16).take 7=[17,p,q,r,s,a 16 5,a 16 6] := by
    rw [take_succ_getD (Q 16) 6
      (by have := hlen 16 (by decide); omega),p16six] <;> rfl
  have p16eight : (Q 16).take 8=[17,p,q,r,s,a 16 5,a 16 6,a 16 7] := by
    rw [take_succ_getD (Q 16) 7
      (by have := hlen 16 (by decide); omega),p16seven] <;> rfl
  have p17five : (Q 17).take 5=[10,7,6,4,a 17 4] := by
    rw [take_succ_getD (Q 17) 4
      (by have := hlen 17 (by decide); omega),h17] <;> rfl
  have p17six : (Q 17).take 6=[10,7,6,4,a 17 4,a 17 5] := by
    rw [take_succ_getD (Q 17) 5
      (by have := hlen 17 (by decide); omega),p17five] <;> rfl
  have p17seven : (Q 17).take 7=[10,7,6,4,a 17 4,a 17 5,a 17 6] := by
    rw [take_succ_getD (Q 17) 6
      (by have := hlen 17 (by decide); omega),p17six] <;> rfl
  have p18five : (Q 18).take 5=[1,15,12,8,A] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 5) h18
  have p18six : (Q 18).take 6=[1,15,12,8,A,B] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 6) h18
  have e17five := caps_window_partial_edge width rows hc b hb
    17 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 17 ((Q 17).take 5) ((Q 18).take 5) (c 17 5)=true at e17five
  rw [p17five,p18five] at e17five
  have g17five := partial_bounds _ _ _ _ e17five
  have out17five := stationary_output 17 _ _ _ (by decide) e17five
  have eq17five := congrArg (fun P : List Nat => P.getD 4 0) out17five
  change (a 17 4)%10+(a 17 4+c 17 5)%10=A at eq17five
  have step17four := high_carry_step (b+17) (Q 17) 4
    (by have := hlen 17 (by decide); omega)
  change c 17 4=(a 17 4+c 17 5)/10 at step17four
  have e17six := caps_window_partial_edge width rows hc b hb
    17 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 17 ((Q 17).take 6) ((Q 18).take 6) (c 17 6)=true at e17six
  rw [p17six,p18six] at e17six
  have g17six := partial_bounds _ _ _ _ e17six
  have out17six := stationary_output 17 _ _ _ (by decide) e17six
  have eq17six := congrArg (fun P : List Nat => P.getD 5 0) out17six
  change (a 17 5+(a 17 4)/10)%10+(a 17 5+c 17 6)%10=B at eq17six
  have step17five := high_carry_step (b+17) (Q 17) 5
    (by have := hlen 17 (by decide); omega)
  change c 17 5=(a 17 5+c 17 6)/10 at step17five
  have e17seven := caps_window_partial_edge width rows hc b hb
    17 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 17 ((Q 17).take 7) ((Q 18).take 7) (c 17 7)=true at e17seven
  rw [p17seven,h18] at e17seven
  have g17seven := partial_bounds _ _ _ _ e17seven
  have out17seven := stationary_output 17 _ _ _ (by decide) e17seven
  have eq17seven := congrArg (fun P : List Nat => P.getD 6 0) out17seven
  change (a 17 6+(a 17 5+(a 17 4)/10)/10)%10+
    (a 17 6+c 17 7)%10=C at eq17seven
  have step17six := high_carry_step (b+17) (Q 17) 6
    (by have := hlen 17 (by decide); omega)
  change c 17 6=(a 17 6+c 17 7)/10 at step17six
  have e16six := caps_window_partial_edge width rows hc b hb
    16 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 16 ((Q 16).take 6) ((Q 17).take 5) (c 16 6)=true at e16six
  rw [p16six,p17five] at e16six
  have g16six := partial_bounds _ _ _ _ e16six
  have out16six := moving_output 16 _ _ _ (by decide) e16six
  have eq16six := congrArg (fun P : List Nat => P.getD 4 0) out16six
  change (a 16 5+(s+(r+(q+(p+1)/10)/10)/10)/10)%10+
    (s+(a 16 5+c 16 6)/10)%10=a 17 4 at eq16six
  have e16seven := caps_window_partial_edge width rows hc b hb
    16 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 16 ((Q 16).take 7) ((Q 17).take 6) (c 16 7)=true at e16seven
  rw [p16seven,p17six] at e16seven
  have g16seven := partial_bounds _ _ _ _ e16seven
  have out16seven := moving_output 16 _ _ _ (by decide) e16seven
  have eq16seven := congrArg (fun P : List Nat => P.getD 5 0) out16seven
  change (a 16 6+(a 16 5+(s+(r+(q+(p+1)/10)/10)/10)/10)/10)%10+
    (a 16 5+(a 16 6+c 16 7)/10)%10=a 17 5 at eq16seven
  have e16eight := caps_window_partial_edge width rows hc b hb
    16 (by decide) 8 (by decide) (by omega)
  change partialEdgeB 16 ((Q 16).take 8) ((Q 17).take 7) (c 16 8)=true at e16eight
  rw [p16eight,p17seven] at e16eight
  have g16eight := partial_bounds _ _ _ _ e16eight
  have out16eight := moving_output 16 _ _ _ (by decide) e16eight
  have eq16eight := congrArg (fun P : List Nat => P.getD 6 0) out16eight
  change (a 16 7+(a 16 6+(a 16 5+(s+(r+(q+(p+1)/10)/10)/10)/10)/10)/10)%10+
    (a 16 6+(a 16 7+c 16 8)/10)%10=a 17 6 at eq16eight
  have carryfour : (r+(q+(p+1)/10)/10)/10≤1 := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      rcases hr with rfl | rfl <;> omega
  have stablefive := carry_stable_below_nine s ((r+(q+(p+1)/10)/10)/10)
    (by rcases hs with h | h <;> omega) carryfour
  rw [stablefive] at eq16six
  have fifth17lower := three_twelve_output_lower
    s (a 16 5) (c 16 6) (s/10) (a 17 4)
    hs (g16six.1 _ (by simp)) g16six.2 eq16six
  have fifth17domain := phase19_zero_three_twelve_lowzero
    (a 17 4) (c 17 5) A (g17five.1 _ (by simp)) g17five.2 hA
    (step17four.symm.trans h174) eq17five
  have fifth17fixed : a 17 4=6 ∧ c 17 5=0 ∧ A=12 := by
    rcases fifth17domain with one | six
    · omega
    · exact six
  have sixth16 := phase18_three_twelve_to_six
    s (a 16 5) (c 16 6) hs (g16six.1 _ (by simp)) g16six.2
    (by simpa only [fifth17fixed.1] using eq16six)
  have sixth17lower := three_twelve_output_lower
    (a 16 5) (a 16 6) (c 16 7)
    ((a 16 5+(s+(r+(q+(p+1)/10)/10)/10)/10)/10) (a 17 5)
    sixth16 (g16seven.1 _ (by simp)) g16seven.2 eq16seven
  have sixth17domain := phase19_zero_three_twelve_lowzero
    (a 17 5) (c 17 6) B (g17six.1 _ (by simp)) g17six.2 hB
    (step17five.symm.trans fifth17fixed.2.1)
    (by simpa only [fifth17fixed.1] using eq17six)
  have sixth17fixed : a 17 5=6 ∧ c 17 6=0 ∧ B=12 := by
    rcases sixth17domain with one | six
    · omega
    · exact six
  have carryfive : s/10≤1 := by rcases hs with h | h <;> omega
  have stablesix := carry_stable_below_nine (a 16 5) (s/10)
    (by rcases sixth16 with h | h <;> omega) carryfive
  have eq16sevenfixed := eq16seven
  rw [stablefive,stablesix,sixth17fixed.1] at eq16sevenfixed
  have seventh16 := phase18_three_twelve_to_six
    (a 16 5) (a 16 6) (c 16 7)
    sixth16 (g16seven.1 _ (by simp)) g16seven.2 eq16sevenfixed
  have seventh17lower := three_twelve_output_lower
    (a 16 6) (a 16 7) (c 16 8)
    ((a 16 6+(a 16 5+(s+(r+(q+(p+1)/10)/10)/10)/10)/10)/10) (a 17 6)
    seventh16 (g16eight.1 _ (by simp)) g16eight.2 eq16eight
  have seventh17domain := phase19_zero_three_twelve_lowzero
    (a 17 6) (c 17 7) C (g17seven.1 _ (by simp)) g17seven.2 hC
    (step17six.symm.trans sixth17fixed.2.1)
    (by simpa only [fifth17fixed.1,sixth17fixed.1] using eq17seven)
  have seventh17fixed : a 17 6=6 ∧ c 17 7=0 ∧ C=12 := by
    rcases seventh17domain with one | six
    · omega
    · exact six
  exact ⟨fifth17fixed.2.2,sixth17fixed.2.2,seventh17fixed.2.2,
    by simpa only [fifth17fixed.1,sixth17fixed.1,seventh17fixed.1] using p17seven,
    fifth17fixed.2.1,sixth17fixed.2.1,seventh17fixed.2.1,sixth16,seventh16⟩

end W20ScalarT240.Terminal16LowTailRefinement
