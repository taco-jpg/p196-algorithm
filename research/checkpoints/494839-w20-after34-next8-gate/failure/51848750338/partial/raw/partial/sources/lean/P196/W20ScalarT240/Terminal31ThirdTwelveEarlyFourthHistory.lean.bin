import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31TenThirdBounds
import P196.W20ScalarT240.Terminal29ElevenThirteenEarlier
import P196.W20ScalarT240.Terminal25To28ThirdProfile
import P196.W20ScalarT240.Terminal25SecondTwelve
import P196.W20ScalarT240.Terminal25LargeThirdFourthGate

/-!
Original31 third12 fixes three correlated SAME25/26 four-cell histories.
The completed bad7 adapter supplies SAME28[9,7,13,18] and
SAME27[14,13,6,9] with actualH27(4)=0. It is reused without a new inverse.
The unconditional25..28 profile restricts actual25 third/carry and26 third.
Two new actual stationary depth4 projections then determine the fourth
coefficients and adjacent actual carries. The generalized25 gate removes
only the actual25 third14/fourth18 alternative.

Both possible actualH26(4) bits remain admitted. No H26(4) value is selected,
no phase27 clock1 argument is used, and no full third12 exclusion is claimed.
Five structural helpers are exact copies from bad7e5e3; getD_at and
high_carry_step are exact copies from b73971bf (ultimately accepted436c).
The four physical imports are accepted. All five direct research imports
remain source-reviewed and pending native verification.
SOURCE ONLY: independent review, compilation, official replay and audit pending.
-/
namespace W20ScalarT240.Terminal31ThirdTwelveEarlyFourthHistory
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

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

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

private theorem phase26_one_or_ten_to_nine (x w c : Nat)
    (hx : x=1 ∨ x=10) (hw : w≤18) (hc : c≤1)
    (he : (w+x/10)%10+(x+(w+c)/10)%10=9) :
    (w=8 ∧ (w+c)/10=0) ∨ (w=17 ∧ (w+c)/10=1) := by
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  rcases hx with rfl | rfl
  · change w%10+(1+(w+c)/10)%10=9 at he
    rcases bits with bit | bit
    · simp [bit] at he
      exact Or.inl ⟨by omega,bit⟩
    · simp [bit] at he
      exact Or.inr ⟨by omega,bit⟩
  · change (w+1)%10+(10+(w+c)/10)%10=9 at he
    rcases bits with bit | bit
    · simp [bit] at he
      exact Or.inl ⟨by omega,bit⟩
    · simp [bit] at he
      exact Or.inr ⟨by omega,bit⟩

private theorem phase25_zero_fourth_cases (T c V : Nat)
    (hT : T≤18) (hc : c≤1) (hzero : (T+c)/10=0)
    (hV : V=8 ∨ V=17)
    (he : (T+1)%10+(T+c)%10=V) :
    (T=3 ∧ c=1 ∧ V=8) ∨ (T=8 ∧ c=0 ∧ V=17) := by
  by_cases h9 : T=9
  · have hc0 : c=0 := by omega
    simp [h9,hc0] at he
    rcases hV with h8 | h17 <;> omega
  · have small : T≤8 := by omega
    have low : (T+1)%10=T+1 := Nat.mod_eq_of_lt (by omega)
    have high : (T+c)%10=T+c := Nat.mod_eq_of_lt (by omega)
    rw [low,high] at he
    rcases hV with h8 | h17
    · exact Or.inl ⟨by omega,by omega,h8⟩
    · exact Or.inr ⟨by omega,by omega,h17⟩

private theorem phase25_one_fourth_case (T c V : Nat)
    (hT : T≤15) (hc : c≤1) (hone : (T+c)/10=1)
    (hV : V=8 ∨ V=17)
    (he : (T+1)%10+(T+c)%10=V) :
    T=13 ∧ c=1 ∧ V=8 := by
  have notnine : T≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hV with h8 | h17 <;> omega
  have large : 10≤T := by omega
  have low : (T+1)%10=T-9 := by omega
  have high : (T+c)%10=T+c-10 := by omega
  rw [low,high] at he
  rcases hV with h8 | h17
  · exact ⟨by omega,by omega,h8⟩
  · omega

/-- Actual31 third12 retains exactly three correlated original25/26
four-cell histories, with both actual26 depth4 inlet bits still admitted. -/
theorem caps_phase31_third_twelve_early_fourth_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hthird12 : (rows.getD (b+31) []).getD 2 0=12) :
    (rows.getD (b+28) []).take 4=[9,7,13,18] ∧
    (rows.getD (b+27) []).take 4=[14,13,6,9] ∧
    highCarry (b+27) (rows.getD (b+27) []) 3=0 ∧
    highCarry (b+27) (rows.getD (b+27) []) 4=0 ∧
    (highCarry (b+26) (rows.getD (b+26) []) 4=0 ∨
      highCarry (b+26) (rows.getD (b+26) []) 4=1) ∧
    (((rows.getD (b+25) []).take 4=[8,12,10,3] ∧
      highCarry (b+25) (rows.getD (b+25) []) 3=0 ∧
      highCarry (b+25) (rows.getD (b+25) []) 4=1 ∧
      (rows.getD (b+26) []).take 4=[17,5,1,8] ∧
      highCarry (b+26) (rows.getD (b+26) []) 3=0) ∨
     ((rows.getD (b+25) []).take 4=[8,12,10,8] ∧
      highCarry (b+25) (rows.getD (b+25) []) 3=0 ∧
      highCarry (b+25) (rows.getD (b+25) []) 4=0 ∧
      (rows.getD (b+26) []).take 4=[17,5,1,17] ∧
      highCarry (b+26) (rows.getD (b+26) []) 3=1) ∨
     ((rows.getD (b+25) []).take 4=[8,12,14,13] ∧
      highCarry (b+25) (rows.getD (b+25) []) 3=1 ∧
      highCarry (b+25) (rows.getD (b+25) []) 4=1 ∧
      (rows.getD (b+26) []).take 4=[17,5,10,8] ∧
      highCarry (b+26) (rows.getD (b+26) []) 3=0)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 31 2=12 at hthird12
  change (Q 28).take 4=[9,7,13,18] ∧
    (Q 27).take 4=[14,13,6,9] ∧ c 27 3=0 ∧ c 27 4=0 ∧
    (c 26 4=0 ∨ c 26 4=1) ∧
    (((Q 25).take 4=[8,12,10,3] ∧ c 25 3=0 ∧ c 25 4=1 ∧
      (Q 26).take 4=[17,5,1,8] ∧ c 26 3=0) ∨
     ((Q 25).take 4=[8,12,10,8] ∧ c 25 3=0 ∧ c 25 4=0 ∧
      (Q 26).take 4=[17,5,1,17] ∧ c 26 3=1) ∨
     ((Q 25).take 4=[8,12,14,13] ∧ c 25 3=1 ∧ c 25 4=1 ∧
      (Q 26).take 4=[17,5,10,8] ∧ c 26 3=0))
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 25≤s) (hs1 : s≤31) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have heads :
      (leftRow (b+25)).getD (cut (b+25)%20) 0=8 ∧
      (leftRow (b+26)).getD (cut (b+26)%20) 0=17 ∧
      (leftRow (b+31)).getD (cut (b+31)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head25 := (hhead 25 (by decide) (by decide)).trans heads.1
  have head26 := (hhead 26 (by decide) (by decide)).trans heads.2.1
  have head31 := (hhead 31 (by decide) (by decide)).trans heads.2.2
  have second31 := (Terminal31TenThirdBounds.caps_phase31_second_ten_third_bounds
    width rows hc b hb).1
  change a 31 1=10 at second31
  have p31three : (Q 31).take 3=[8,10,12] := by
    rw [three_prefix (Q 31) (by have := hlen 31 (by decide); omega)]
    change [a 31 0,a 31 1,a 31 2]=[8,10,12]
    rw [head31,second31,hthird12]
  obtain ⟨p28four,p27four,actual274⟩ :=
    Terminal29ElevenThirteenEarlier.caps_phase31_eight_ten_twelve_earlier_history
      width rows hc b hb p31three
  change (Q 28).take 4=[9,7,13,18] at p28four
  change (Q 27).take 4=[14,13,6,9] at p27four
  change c 27 4=0 at actual274
  have third28 : a 28 2=13 := by
    have hh := p28four
    rw [four_prefix (Q 28) (by have := hlen 28 (by decide); omega)] at hh
    have hv := congrArg (fun P : List Nat => P.getD 2 0) hh
    exact hv
  have thirds := Terminal25To28ThirdProfile.caps_phase25_to28_third_profile
    width rows hc b hb
  change (a 28 2=13 ∧ a 27 2=6 ∧ c 27 3=0 ∧
      ((a 25 2=10 ∧ c 25 3=0 ∧ a 26 2=1) ∨
       (a 25 2=14 ∧ c 25 3=1 ∧ a 26 2=10))) ∨
    (a 28 2=18 ∧ a 27 2=8 ∧ c 27 3=1 ∧
      ((a 25 2=11 ∧ c 25 3=0 ∧ a 26 2=3) ∨
       (a 25 2=15 ∧ c 25 3=1 ∧ a 26 2=12))) at thirds
  have earlier : a 27 2=6 ∧ c 27 3=0 ∧
      ((a 25 2=10 ∧ c 25 3=0 ∧ a 26 2=1) ∨
       (a 25 2=14 ∧ c 25 3=1 ∧ a 26 2=10)) := by
    rcases thirds with good | bad
    · exact good.2
    · omega
  have seconds := Terminal25SecondTwelve.caps_phase25_to28_seconds
    width rows hc b hb
  have second25 : a 25 1=12 := seconds.1
  have second26 : a 26 1=5 := seconds.2.2.1
  have p25four : (Q 25).take 4=[8,12,a 25 2,a 25 3] := by
    rw [four_prefix (Q 25) (by have := hlen 25 (by decide); omega)]
    change [a 25 0,a 25 1,a 25 2,a 25 3]=[8,12,a 25 2,a 25 3]
    rw [head25,second25]
  have p26four : (Q 26).take 4=[17,5,a 26 2,a 26 3] := by
    rw [four_prefix (Q 26) (by have := hlen 26 (by decide); omega)]
    change [a 26 0,a 26 1,a 26 2,a 26 3]=[17,5,a 26 2,a 26 3]
    rw [head26,second26]
  have e26 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 4 (by decide) hw4
  change partialEdgeB 26 ((Q 26).take 4) ((Q 27).take 4) (c 26 4)=true at e26
  rw [p26four,p27four] at e26
  have g26 := partial_bounds _ _ _ _ e26
  have out26 := stationary_output 26 _ _ _ (by decide) e26
  have fourth26 := congrArg (fun P : List Nat => P.getD 3 0) out26
  change (a 26 3+(a 26 2)/10)%10+
    (a 26 2+(a 26 3+c 26 4)/10)%10=9 at fourth26
  have xdomain : a 26 2=1 ∨ a 26 2=10 := by
    rcases earlier.2.2 with ten | fourteen
    · exact Or.inl ten.2.2
    · exact Or.inr fourteen.2.2
  have wcases := phase26_one_or_ten_to_nine _ _ _
    xdomain (g26.1 _ (by simp)) g26.2 fourth26
  have wdomain : a 26 3=8 ∨ a 26 3=17 := by
    rcases wcases with eight | seventeen
    · exact Or.inl eight.1
    · exact Or.inr seventeen.1
  have actual263 := high_carry_step (b+26) (Q 26) 3
    (by have := hlen 26 (by decide); omega)
  change c 26 3=(a 26 3+c 26 4)/10 at actual263
  have actual264bits : c 26 4=0 ∨ c 26 4=1 := by have := g26.2; omega
  have e25 := caps_window_partial_edge width rows hc b hb
    25 (by decide) 4 (by decide) hw4
  change partialEdgeB 25 ((Q 25).take 4) ((Q 26).take 4) (c 25 4)=true at e25
  rw [p25four,p26four] at e25
  have g25 := partial_bounds _ _ _ _ e25
  have out25 := stationary_output 25 _ _ _ (by decide) e25
  have fourth25 := congrArg (fun P : List Nat => P.getD 3 0) out25
  change (a 25 3+(a 25 2+1)/10)%10+
    (a 25 3+c 25 4)%10=a 26 3 at fourth25
  have near25 : (a 25 2+1)/10=1 := by
    rcases earlier.2.2 with ten | fourteen
    · rw [ten.1]
    · rw [fourteen.1]
  rw [near25] at fourth25
  have actual253 := high_carry_step (b+25) (Q 25) 3
    (by have := hlen 25 (by decide); omega)
  change c 25 3=(a 25 3+c 25 4)/10 at actual253
  refine ⟨p28four,p27four,earlier.2.1,actual274,actual264bits,?_⟩
  rcases earlier.2.2 with ten | fourteen
  · have zero : (a 25 3+c 25 4)/10=0 := by omega
    have fourthCases := phase25_zero_fourth_cases _ _ _
      (g25.1 _ (by simp)) g25.2 zero wdomain fourth25
    rcases fourthCases with first | second
    · have exact25 : (Q 25).take 4=[8,12,10,3] := by
        rw [p25four,ten.1,first.1]
      have exact26 : (Q 26).take 4=[17,5,1,8] := by
        rw [p26four,ten.2.2,first.2.2]
      have c263 : c 26 3=0 := by
        rcases wcases with eight | seventeen <;> omega
      exact Or.inl ⟨exact25,ten.2.1,first.2.1,exact26,c263⟩
    · have exact25 : (Q 25).take 4=[8,12,10,8] := by
        rw [p25four,ten.1,second.1]
      have exact26 : (Q 26).take 4=[17,5,1,17] := by
        rw [p26four,ten.2.2,second.2.2]
      have c263 : c 26 3=1 := by
        rcases wcases with eight | seventeen <;> omega
      exact Or.inr (Or.inl ⟨exact25,ten.2.1,second.2.1,exact26,c263⟩)
  · have lower : 10≤(rows.getD (b+25) []).getD 2 0 := by
      change 10≤a 25 2
      omega
    have upper : (rows.getD (b+25) []).getD 2 0≤17 := by
      change a 25 2≤17
      omega
    have gate := Terminal25LargeThirdFourthGate.caps_phase25_large_third_fourth_gate
      width rows hc b hb lower upper
    have limit : a 25 3≤15 := by
      have hh := gate.1
      change a 25 3≤a 25 2+1 at hh
      omega
    have one : (a 25 3+c 25 4)/10=1 := by omega
    have last := phase25_one_fourth_case _ _ _ limit g25.2 one wdomain fourth25
    have exact25 : (Q 25).take 4=[8,12,14,13] := by
      rw [p25four,fourteen.1,last.1]
    have exact26 : (Q 26).take 4=[17,5,10,8] := by
      rw [p26four,fourteen.2.2,last.2.2]
    have c263 : c 26 3=0 := by
      rcases wcases with eight | seventeen <;> omega
    exact Or.inr (Or.inr ⟨exact25,fourteen.2.1,last.2.1,exact26,c263⟩)

#print axioms caps_phase31_third_twelve_early_fourth_history
end W20ScalarT240.Terminal31ThirdTwelveEarlyFourthHistory
