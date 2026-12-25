import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31ThirdTenEarlier
import P196.W20ScalarT240.Terminal31TenNineFifthHistory
import P196.W20ScalarT240.Terminal31TwelveSeventeenFourthCut
import P196.W20ScalarT240.Terminal36SeventeenThreeOneFifteenEarlier

/-! Exclude the residual33 fourth3 arm by two bounds on the SAME31 sixth.
The full originalcaps and actual carries remain. Source review/native pending. -/
namespace W20ScalarT240.Terminal36ResidualThirtyThreeThreeCut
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

private theorem phase30_six_to_nine (r k : Nat)
    (hr : r≤18) (hk : k≤1)
    (he : r%10+(6+(r+k)/10)%10=9) :
    r=3 ∨ r=12 := by
  have bits : (r+k)/10=0 ∨ (r+k)/10=1 := by omega
  rcases bits with bit | bit
  · simp [bit] at he
    exact Or.inl (by omega)
  · simp [bit] at he
    exact Or.inr (by omega)

private theorem phase33_fifth_ten (y c : Nat)
    (hy : y≤18) (hc : c≤1) (hz : (y+c)/10=0)
    (he : y%10+(y+c)%10=10) : y=5 ∧ c=0 := by
  have small : y+c<10 := by omega
  have ysmall : y<10 := by omega
  rw [Nat.mod_eq_of_lt ysmall,Nat.mod_eq_of_lt small] at he
  exact ⟨by omega,by omega⟩

private theorem phase32_three_next_domain (v c : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : v%10+(3+(v+c)/10)%10=5) : v=2 ∨ v=11 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases bits with bit | bit
  · simp [bit] at he
    exact Or.inl (by omega)
  · simp [bit] at he
    exact Or.inr (by omega)

private theorem phase31_eleven_sixth_cases (y c T : Nat)
    (hy : y≤18) (hc : c≤1) (hz : (y+c)/10=0)
    (hT : T=2 ∨ T=11) (he : (y+1)%10+(y+c)%10=T) :
    (y=0 ∧ c=1) ∨ (y=5 ∧ c=0) := by
  have small : y+c<10 := by omega
  have notnine : y≠9 := by
    intro h9
    have hc0 : c=0 := by omega
    simp [h9,hc0] at he
    rcases hT with h2 | h11 <;> omega
  have plus : y+1<10 := by omega
  rw [Nat.mod_eq_of_lt plus,Nat.mod_eq_of_lt small] at he
  rcases hT with h2 | h11
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

private theorem phase30_eleven_fifth_domain (r v c : Nat)
    (hr : r=3 ∨ r=12) (hv : v≤18) (hc : c≤1)
    (he : (v+r/10)%10+(r+(v+c)/10)%10=11) :
    v=8 ∨ v=17 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hr with rfl | rfl
  · change v%10+(3+(v+c)/10)%10=11 at he
    rcases bits with bit | bit
    · simp [bit] at he
      exact Or.inl (by omega)
    · simp [bit] at he
      exact Or.inr (by omega)
  · change (v+1)%10+(12+(v+c)/10)%10=11 at he
    rcases bits with bit | bit
    · simp [bit] at he
      exact Or.inl (by omega)
    · simp [bit] at he
      exact Or.inr (by omega)

private theorem phase30_sixth_lower (x z c L Y : Nat)
    (hx : x=8 ∨ x=17) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(x+(z+c)/10)%10=Y) :
    7≤Y := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hx with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

/-- The actual31 fifth11 and actual33 fourth3 cannot coexist with
the actual33 inward carry0 and the original34 fifth10. -/
theorem caps_phase31_eleven_thirty_three_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,11])
    (hc31 : highCarry (b+31) (rows.getD (b+31) []) 5=0)
    (h33 : (rows.getD (b+33) []).take 4=[10,3,2,3])
    (hc33 : highCarry (b+33) (rows.getD (b+33) []) 4=0)
    (h34 : (rows.getD (b+34) []).getD 4 0=10) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 5=[8,10,10,9,11] at h31
  change c 31 5=0 at hc31
  change (Q 33).take 4=[10,3,2,3] at h33
  change c 33 4=0 at hc33
  change a 34 4=10 at h34
  have hw6 := caps_width_six width rows hc
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤34) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤34) (k : Nat) (hk : k<6) :
      (Q s).take (k+1)=(Q s).take k++[a s k] := by
    exact take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have p31five : (Q 31).take 5=[8,10,10,9,11] := h31
  have e31five := caps_window_partial_edge width rows hc b hb
    31 (by decide) 5 (by decide) hw5
  change partialEdgeB 31 ((Q 31).take 5) ((Q 32).take 5) (c 31 5)=true at e31five
  rw [p31five,hc31] at e31five
  have out31five := stationary_output 31 _ _ _ (by decide) e31five
  change [18,1,2,0,3]=(Q 32).take 5 at out31five
  have p32five : (Q 32).take 5=[18,1,2,0,3] := out31five.symm
  have p31six : (Q 31).take 6=[8,10,10,9,11,a 31 5] := by
    rw [append 31 (by decide) 5 (by decide),p31five] <;> rfl
  have p32six : (Q 32).take 6=[18,1,2,0,3,a 32 5] := by
    rw [append 32 (by decide) 5 (by decide),p32five] <;> rfl
  have p33five : (Q 33).take 5=[10,3,2,3,a 33 4] := by
    rw [append 33 (by decide) 4 (by decide),h33] <;> rfl
  have e32 := caps_window_partial_edge width rows hc b hb
    32 (by decide) 6 (by decide) hw6
  change partialEdgeB 32 ((Q 32).take 6) ((Q 33).take 5) (c 32 6)=true at e32
  rw [p32six,p33five] at e32
  have g32 := partial_bounds _ _ _ _ e32
  have out32 := moving_output 32 _ _ _ (by decide) e32
  have last32 := congrArg (fun P : List Nat => P.getD 4 0) out32
  change (a 32 5)%10+(3+(a 32 5+c 32 6)/10)%10=a 33 4 at last32
  have e33 := caps_window_partial_edge width rows hc b hb
    33 (by decide) 5 (by decide) hw5
  change partialEdgeB 33 ((Q 33).take 5) ((Q 34).take 5) (c 33 5)=true at e33
  rw [p33five] at e33
  have g33 := partial_bounds _ _ _ _ e33
  have out33 := stationary_output 33 _ _ _ (by decide) e33
  have last33 := congrArg (fun P : List Nat => P.getD 4 0) out33
  have get34 : ((Q 34).take 5).getD 4 0=a 34 4 := by
    change ((Q 34).take 5).getD 4 0=(Q 34).getD 4 0
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 4<5)]
  change (a 33 4)%10+(a 33 4+c 33 5)%10=
    ((Q 34).take 5).getD 4 0 at last33
  rw [get34] at last33
  change (a 33 4)%10+(a 33 4+c 33 5)%10=a 34 4 at last33
  have step33 := high_carry_step (b+33) (Q 33) 4
    (by have := hlen 33 (by decide); omega)
  change c 33 4=(a 33 4+c 33 5)/10 at step33
  have zero33 : (a 33 4+c 33 5)/10=0 := by omega
  rw [h34] at last33
  have actual33 := phase33_fifth_ten _ _
    (g33.1 _ (by simp)) g33.2 zero33 last33
  rw [actual33.1] at last32
  have domain32 := phase32_three_next_domain _ _
    (g32.1 _ (by simp)) g32.2 last32
  have e31 := caps_window_partial_edge width rows hc b hb
    31 (by decide) 6 (by decide) hw6
  change partialEdgeB 31 ((Q 31).take 6) ((Q 32).take 6) (c 31 6)=true at e31
  rw [p31six,p32six] at e31
  have g31 := partial_bounds _ _ _ _ e31
  have out31 := stationary_output 31 _ _ _ (by decide) e31
  have last31 := congrArg (fun P : List Nat => P.getD 5 0) out31
  change (a 31 5+1)%10+(a 31 5+c 31 6)%10=a 32 5 at last31
  have step31 := high_carry_step (b+31) (Q 31) 5
    (by have := hlen 31 (by decide); omega)
  change c 31 5=(a 31 5+c 31 6)/10 at step31
  have zero31 : (a 31 5+c 31 6)/10=0 := by
    have hzero := hc31
    omega
  have cases31 := phase31_eleven_sixth_cases _ _ _
    (g31.1 _ (by simp)) g31.2 zero31 domain32 last31
  have third31 : a 31 2=10 := by
    have hh := congrArg (fun P : List Nat => P.getD 2 0) h31
    change ((Q 31).take 5).getD 2 0=10 at hh
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2<5)] using hh
  have history := Terminal31ThirdTenEarlier.caps_phase31_third_ten_earlier_history
    width rows hc b hb third31
  have p30three : (Q 30).take 3=[15,4,6] := history.1
  have p30four : (Q 30).take 4=[15,4,6,a 30 3] := by
    rw [append 30 (by decide) 3 (by decide),p30three] <;> rfl
  have p30five : (Q 30).take 5=[15,4,6,a 30 3,a 30 4] := by
    rw [append 30 (by decide) 4 (by decide),p30four] <;> rfl
  have p30six : (Q 30).take 6=[15,4,6,a 30 3,a 30 4,a 30 5] := by
    rw [append 30 (by decide) 5 (by decide),p30five] <;> rfl
  have e30 := caps_window_partial_edge width rows hc b hb
    30 (by decide) 6 (by decide) hw6
  change partialEdgeB 30 ((Q 30).take 6) ((Q 31).take 6) (c 30 6)=true at e30
  rw [p30six,p31six] at e30
  have g30 := partial_bounds _ _ _ _ e30
  have out30 := stationary_output 30 _ _ _ (by decide) e30
  have fourth30 := congrArg (fun P : List Nat => P.getD 3 0) out30
  have fifth30 := congrArg (fun P : List Nat => P.getD 4 0) out30
  have sixth30 := congrArg (fun P : List Nat => P.getD 5 0) out30
  change (a 30 3)%10+
    (6+(a 30 3+(a 30 4+(a 30 5+c 30 6)/10)/10)/10)%10=9 at fourth30
  change (a 30 4+(a 30 3)/10)%10+
    (a 30 3+(a 30 4+(a 30 5+c 30 6)/10)/10)%10=11 at fifth30
  change (a 30 5+(a 30 4+(a 30 3)/10)/10)%10+
    (a 30 4+(a 30 5+c 30 6)/10)%10=a 31 5 at sixth30
  have bound30f : a 30 4≤18 := g30.1 _ (by simp)
  have bound30s : a 30 5≤18 := g30.1 _ (by simp)
  have bound30c : c 30 6≤1 := g30.2
  have inner_bound : (a 30 5+c 30 6)/10≤1 := by omega
  have next_bound : (a 30 4+(a 30 5+c 30 6)/10)/10≤1 := by omega
  have fourth_domain := phase30_six_to_nine _ _
    (g30.1 _ (by simp)) next_bound fourth30
  have fifth_domain := phase30_eleven_fifth_domain _ _ _
    fourth_domain bound30f inner_bound fifth30
  have lower31 := phase30_sixth_lower _ _ _ _ _
    fifth_domain bound30s bound30c sixth30
  rcases cases31 with bad | good <;> omega

#print axioms caps_phase31_eleven_thirty_three_three_excluded

/-- The residual36 history cannot have the actual33 fourth3 prefix.
This wrapper supplies the exact actual-row premises of the generic cut.
The other residual33 histories are not excluded here. -/
theorem caps_phase36_residual_thirty_three_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h36 : (rows.getD (b+36) []).take 5=[13,17,3,1,15])
    (h33 : (rows.getD (b+33) []).take 4=[10,3,2,3]) :
    False := by
  have refined :=
    Terminal31TwelveSeventeenFourthCut.caps_phase36_seventeen_three_one_fifteen_fourth_refined
      width rows hc b hb h36
  have actual :
      (rows.getD (b+31) []).take 4=[8,10,10,9] ∧
      highCarry (b+31) (rows.getD (b+31) []) 4=1 ∧
      highCarry (b+33) (rows.getD (b+33) []) 4=0 := by
    rcases refined with hNine | hTwelve
    · refine ⟨hNine.1,hNine.2.1,?_⟩
      rcases hNine.2.2.2 with hThree | hSeven
      · exact hThree.2
      · have different := hSeven.1.symm.trans h33
        have impossible := congrArg (fun P : List Nat => P.getD 3 0) different
        change (7 : Nat)=3 at impossible
        omega
    · have different := hTwelve.2.2.2.1.symm.trans h33
      have impossible := congrArg (fun P : List Nat => P.getD 1 0) different
      change (7 : Nat)=3 at impossible
      omega
  have hw4 : 4≤width := by
    have hw6 := caps_width_six width rows hc
    omega
  have edge33 := caps_window_partial_edge width rows hc b hb
    33 (by decide) 4 (by decide) hw4
  change partialEdgeB 33
    ((rows.getD (b+33) []).take 4) ((rows.getD (b+34) []).take 4)
    (highCarry (b+33) (rows.getD (b+33) []) 4)=true at edge33
  rw [h33,actual.2.2] at edge33
  have stationary33 : advance 33≠1 := by decide
  simp only [partialEdgeB,if_neg stationary33,Bool.and_eq_true,decide_eq_true_eq] at edge33
  have out33 := edge33.2
  change [1,7,4,6]=(rows.getD (b+34) []).take 4 at out33
  have p34four : (rows.getD (b+34) []).take 4=[1,7,4,6] := out33.symm
  have earlier :=
    Terminal36SeventeenThreeOneFifteenEarlier.caps_phase36_seventeen_three_one_fifteen_earlier_history
      width rows hc b hb h36
  have fifth34 : (rows.getD (b+34) []).getD 4 0=10 := by
    rcases earlier.2.2 with hA | hB | hC | hD | hE
    · have value := congrArg (fun P : List Nat => P.getD 4 0) hA
      change ((rows.getD (b+34) []).take 5).getD 4 0=10 at value
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by decide : 4<5)] using value
    · have prefixFour : (rows.getD (b+34) []).take 4=[1,7,4,15] := by
        simpa only [List.take_take] using congrArg (List.take 4) hB
      have impossible := congrArg (fun P : List Nat => P.getD 3 0)
        (p34four.symm.trans prefixFour)
      change (6 : Nat)=15 at impossible
      omega
    · have value := congrArg (fun P : List Nat => P.getD 4 0) hC
      change ((rows.getD (b+34) []).take 5).getD 4 0=10 at value
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by decide : 4<5)] using value
    · have prefixFour : (rows.getD (b+34) []).take 4=[1,16,4,15] := by
        simpa only [List.take_take] using congrArg (List.take 4) hD
      have impossible := congrArg (fun P : List Nat => P.getD 3 0)
        (p34four.symm.trans prefixFour)
      change (6 : Nat)=15 at impossible
      omega
    · have value := congrArg (fun P : List Nat => P.getD 4 0) hE
      change ((rows.getD (b+34) []).take 5).getD 4 0=10 at value
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by decide : 4<5)] using value
  have fifthProfile :=
    Terminal31TenNineFifthHistory.caps_phase31_ten_nine_fifth_profile
      width rows hc b hb 3 (Or.inl rfl) actual.1 actual.2.1 h33
  rcases fifthProfile with hThree | hSeven
  · exact caps_phase31_eleven_thirty_three_three_excluded
      width rows hc b hb hThree.2.1 hThree.2.2.1 h33 actual.2.2 fifth34
  · have impossible : (3 : Nat)=7 := hSeven.1
    omega

#print axioms caps_phase36_residual_thirty_three_three_excluded
end W20ScalarT240.Terminal36ResidualThirtyThreeThreeCut
