import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31EightTenTwelveHistory
import P196.W20ScalarT240.Terminal31ThirdTwelveEarlyFourthHistory
import P196.W20ScalarT240.Terminal25SecondTwelve

/-!
Original31[8,10,12,12] fixes SAME30 fourth13, SAME29 fourth16/H4=0,
SAME28 fifth16/H4=1, and SAME27 fifth8/H5=0. No H31(4) or fifth
coefficient premise is needed. The reviewed upstream third12 profile
supplies SAME26 fourth8/17, so its actual next output27 fifth is at least7.
This lower bound selects the unique compatible SAME27..30 history.

Seven declarations are exact copies from b73971bf, including its existing
phase30 fourth inverse; three_prefix and four_prefix are copied from bad7e5e3.
Four new scalar lemmas retain the actual bounded inlets and the9 wraps.
All three research imports remain pending native verification.
SOURCE ONLY: independent review, compilation, official replay and audit pending.
-/
namespace W20ScalarT240.Terminal31TwelveTwelveEarlyFifthHistory
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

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

private theorem phase30_eight_to_twelve (r k : Nat)
    (hr : r≤18) (hk : k≤1)
    (he : r%10+(8+(r+k)/10)%10=12) :
    r=4 ∨ r=13 := by
  have bits : (r+k)/10=0 ∨ (r+k)/10=1 := by omega
  rcases bits with bit | bit
  · simp [bit] at he
    exact Or.inl (by omega)
  · simp [bit] at he
    exact Or.inr (by omega)

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem phase29_thirteen_fourth_cases (J c R : Nat)
    (hJ : J≤18) (hc : c≤1) (hone : (J+c)/10=1)
    (hR : R=4 ∨ R=13)
    (he : (J+1)%10+(J+c)%10=R) :
    (J=11 ∧ c=1 ∧ R=4) ∨ (J=16 ∧ c=0 ∧ R=13) := by
  have notnine : J≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hR with h4 | h13 <;> omega
  have large : 10≤J := by omega
  have low : (J+1)%10=J-9 := by omega
  have high : (J+c)%10=J+c-10 := by omega
  rw [low,high] at he
  rcases hR with h4 | h13
  · exact Or.inl ⟨by omega,by omega,h4⟩
  · exact Or.inr ⟨by omega,by omega,h13⟩

private theorem phase26_eight_seventeen_next_lower (v w k U : Nat)
    (hw : w=8 ∨ w=17) (hk : k≤1)
    (he : v%10+(w+k)%10=U) :
    7≤U := by
  have bits : k=0 ∨ k=1 := by omega
  rcases hw with h8 | h17
  · rcases bits with bit | bit <;> simp [h8,bit] at he <;> omega
  · rcases bits with bit | bit <;> simp [h17,bit] at he <;> omega

private theorem phase27_nine_fifth_sum (U c V : Nat)
    (hc : c≤1) (hzero : (U+c)/10=0)
    (he : U%10+(U+c)%10=V) :
    V=2*U+c := by
  have small : U<10 := by omega
  have smallsum : U+c<10 := by omega
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt smallsum] at he
  omega

private theorem phase28_large_fifth_same (V c J : Nat)
    (hVlow : 14≤V) (hVhigh : V≤18) (hc : c≤1)
    (he : (V+1)%10+(18+(V+c)/10)%10=J) :
    J=V ∧ (V+c)/10=1 := by
  have bit : (V+c)/10=1 := by omega
  rw [bit] at he
  change (V+1)%10+9=J at he
  have rem : (V+1)%10=V-9 := by omega
  rw [rem] at he
  exact ⟨by omega,bit⟩

/-- The actual31 third12/fourth12 prefix selects a single correlated
original27..30 suffix history, without a premise on actualH31(4). -/
theorem caps_phase31_twelve_twelve_early_fifth_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 4=[8,10,12,12]) :
    (rows.getD (b+30) []).take 4=[15,4,8,13] ∧
    (rows.getD (b+29) []).take 4=[17,11,13,16] ∧
    highCarry (b+29) (rows.getD (b+29) []) 4=0 ∧
    (rows.getD (b+28) []).take 5=[9,7,13,18,16] ∧
    highCarry (b+28) (rows.getD (b+28) []) 4=1 ∧
    (rows.getD (b+27) []).take 5=[14,13,6,9,8] ∧
    highCarry (b+27) (rows.getD (b+27) []) 5=0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 4=[8,10,12,12] at h31
  change (Q 30).take 4=[15,4,8,13] ∧
    (Q 29).take 4=[17,11,13,16] ∧ c 29 4=0 ∧
    (Q 28).take 5=[9,7,13,18,16] ∧ c 28 4=1 ∧
    (Q 27).take 5=[14,13,6,9,8] ∧ c 27 5=0
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have appendFifth (s : Nat) (hs : s≤31) :
      (Q s).take 5=(Q s).take 4++[a s 4] := by
    exact take_succ_getD (Q s) 4 (by have := hlen s hs; omega)
  have p31three : (Q 31).take 3=[8,10,12] := by
    simpa only [List.take_take] using congrArg (List.take 3) h31
  have third31 : (rows.getD (b+31) []).getD 2 0=12 := by
    have hh := p31three
    rw [three_prefix (Q 31) (by have := hlen 31 (by decide); omega)] at hh
    have hv := congrArg (fun P : List Nat => P.getD 2 0) hh
    exact hv
  have history31 := Terminal31EightTenTwelveHistory.caps_phase31_eight_ten_twelve_history
    width rows hc b hb p31three
  have p30three : (Q 30).take 3=[15,4,8] := history31.1
  have p29three : (Q 29).take 3=[17,11,13] := history31.2.1
  have actual293 : c 29 3=1 := history31.2.2
  have early := Terminal31ThirdTwelveEarlyFourthHistory.caps_phase31_third_twelve_early_fourth_history
    width rows hc b hb third31
  have p28four : (Q 28).take 4=[9,7,13,18] := early.1
  have p27four : (Q 27).take 4=[14,13,6,9] := early.2.1
  have actual274 : c 27 4=0 := early.2.2.2.1
  have w26domain : a 26 3=8 ∨ a 26 3=17 := by
    rcases early.2.2.2.2.2 with first | second | third
    · have hh := first.2.2.2.1
      change (Q 26).take 4=[17,5,1,8] at hh
      rw [four_prefix (Q 26) (by have := hlen 26 (by decide); omega)] at hh
      have hv := congrArg (fun P : List Nat => P.getD 3 0) hh
      exact Or.inl hv
    · have hh := second.2.2.2.1
      change (Q 26).take 4=[17,5,1,17] at hh
      rw [four_prefix (Q 26) (by have := hlen 26 (by decide); omega)] at hh
      have hv := congrArg (fun P : List Nat => P.getD 3 0) hh
      exact Or.inr hv
    · have hh := third.2.2.2.1
      change (Q 26).take 4=[17,5,10,8] at hh
      rw [four_prefix (Q 26) (by have := hlen 26 (by decide); omega)] at hh
      have hv := congrArg (fun P : List Nat => P.getD 3 0) hh
      exact Or.inl hv
  have p30four : (Q 30).take 4=[15,4,8,a 30 3] := by
    rw [take_succ_getD (Q 30) 3 (by have := hlen 30 (by decide); omega),
      p30three] <;> rfl
  have p29four : (Q 29).take 4=[17,11,13,a 29 3] := by
    rw [take_succ_getD (Q 29) 3 (by have := hlen 29 (by decide); omega),
      p29three] <;> rfl
  have e30 := caps_window_partial_edge width rows hc b hb
    30 (by decide) 4 (by decide) hw4
  change partialEdgeB 30 ((Q 30).take 4) ((Q 31).take 4) (c 30 4)=true at e30
  rw [p30four,h31] at e30
  have g30 := partial_bounds _ _ _ _ e30
  have out30 := stationary_output 30 _ _ _ (by decide) e30
  have fourth30 := congrArg (fun P : List Nat => P.getD 3 0) out30
  change (a 30 3)%10+(8+(a 30 3+c 30 4)/10)%10=12 at fourth30
  have r30domain := phase30_eight_to_twelve _ _
    (g30.1 _ (by simp)) g30.2 fourth30
  have e29 := caps_window_partial_edge width rows hc b hb
    29 (by decide) 4 (by decide) hw4
  change partialEdgeB 29 ((Q 29).take 4) ((Q 30).take 4) (c 29 4)=true at e29
  rw [p29four,p30four] at e29
  have g29 := partial_bounds _ _ _ _ e29
  have out29 := stationary_output 29 _ _ _ (by decide) e29
  have fourth29 := congrArg (fun P : List Nat => P.getD 3 0) out29
  change (a 29 3+1)%10+(a 29 3+c 29 4)%10=a 30 3 at fourth29
  have carry293 := high_carry_step (b+29) (Q 29) 3
    (by have := hlen 29 (by decide); omega)
  change c 29 3=(a 29 3+c 29 4)/10 at carry293
  have one29 : (a 29 3+c 29 4)/10=1 := by omega
  have cases29 := phase29_thirteen_fourth_cases _ _ _
    (g29.1 _ (by simp)) g29.2 one29 r30domain fourth29
  have p28five : (Q 28).take 5=[9,7,13,18,a 28 4] := by
    rw [appendFifth 28 (by decide),p28four] <;> rfl
  have p27five : (Q 27).take 5=[14,13,6,9,a 27 4] := by
    rw [appendFifth 27 (by decide),p27four] <;> rfl
  have head26 : a 26 0=17 :=
    (caps_phase26_heads width rows hc (b+26) (by omega) (by omega)).1
  have second26 : a 26 1=5 :=
    (Terminal25SecondTwelve.caps_phase25_to28_seconds width rows hc b hb).2.2.1
  have p26four : (Q 26).take 4=[17,5,a 26 2,a 26 3] := by
    rw [four_prefix (Q 26) (by have := hlen 26 (by decide); omega)]
    change [a 26 0,a 26 1,a 26 2,a 26 3]=[17,5,a 26 2,a 26 3]
    rw [head26,second26]
  have p26five : (Q 26).take 5=[17,5,a 26 2,a 26 3,a 26 4] := by
    rw [appendFifth 26 (by decide),p26four] <;> rfl
  have e26 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 5 (by decide) hw5
  change partialEdgeB 26 ((Q 26).take 5) ((Q 27).take 5) (c 26 5)=true at e26
  rw [p26five,p27five] at e26
  have g26 := partial_bounds _ _ _ _ e26
  have out26 := stationary_output 26 _ _ _ (by decide) e26
  have fifth26 := congrArg (fun P : List Nat => P.getD 4 0) out26
  change (a 26 4+(a 26 3+(a 26 2)/10)/10)%10+
    (a 26 3+(a 26 4+c 26 5)/10)%10=a 27 4 at fifth26
  have inner26 : (a 26 4+c 26 5)/10≤1 := by
    have hv : a 26 4≤18 := g26.1 _ (by simp)
    have hi := g26.2
    omega
  have lower27 : 7≤a 27 4 :=
    phase26_eight_seventeen_next_lower _ _ _ _ w26domain inner26 fifth26
  have e27 := caps_window_partial_edge width rows hc b hb
    27 (by decide) 5 (by decide) hw5
  change partialEdgeB 27 ((Q 27).take 5) ((Q 28).take 5) (c 27 5)=true at e27
  rw [p27five,p28five] at e27
  have g27 := partial_bounds _ _ _ _ e27
  have out27 := stationary_output 27 _ _ _ (by decide) e27
  have fifth27 := congrArg (fun P : List Nat => P.getD 4 0) out27
  change (a 27 4)%10+(a 27 4+c 27 5)%10=a 28 4 at fifth27
  have carry274 := high_carry_step (b+27) (Q 27) 4
    (by have := hlen 27 (by decide); omega)
  change c 27 4=(a 27 4+c 27 5)/10 at carry274
  have zero27 : (a 27 4+c 27 5)/10=0 := by omega
  have sum27 := phase27_nine_fifth_sum _ _ _ g27.2 zero27 fifth27
  have lower28 : 14≤a 28 4 := by omega
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 5 (by decide) hw5
  change partialEdgeB 28 ((Q 28).take 5) ((Q 29).take 4) (c 28 5)=true at e28
  rw [p28five,p29four] at e28
  have g28 := partial_bounds _ _ _ _ e28
  have out28 := moving_output 28 _ _ _ (by decide) e28
  have fourth28 := congrArg (fun P : List Nat => P.getD 3 0) out28
  change (a 28 4+1)%10+(18+(a 28 4+c 28 5)/10)%10=a 29 3 at fourth28
  have same28 := phase28_large_fifth_same _ _ _
    lower28 (g28.1 _ (by simp)) g28.2 fourth28
  have final29 : a 29 3=16 ∧ c 29 4=0 ∧ a 30 3=13 := by
    rcases cases29 with small | large
    · omega
    · exact large
  have fifth28value : a 28 4=16 := by omega
  have fifth27value : a 27 4=8 := by
    have hc27 := g27.2
    omega
  have actual275 : c 27 5=0 := by omega
  have carry284 := high_carry_step (b+28) (Q 28) 4
    (by have := hlen 28 (by decide); omega)
  change c 28 4=(a 28 4+c 28 5)/10 at carry284
  have actual284 : c 28 4=1 := carry284.trans same28.2
  refine ⟨?_,?_,final29.2.1,?_,actual284,?_,actual275⟩
  · rw [p30four,final29.2.2]
  · rw [p29four,final29.1]
  · rw [p28five,fifth28value]
  · rw [p27five,fifth27value]

#print axioms caps_phase31_twelve_twelve_early_fifth_history
end W20ScalarT240.Terminal31TwelveTwelveEarlyFifthHistory
