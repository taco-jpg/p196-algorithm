import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal25SecondTwelve
import P196.W20ScalarT240.Terminal25ThirdProfile
import P196.W20ScalarT240.Terminal25ThirdFourteenFourthGate
import P196.W20ScalarT240.Terminal25AFifthBounds
import P196.W20ScalarT240.Terminal31TenNineThirteenEarlyFifthHistory

/-!
Original A history under31[8,10,10,9,13] and27[14,13,6,4,6].
Four necessary actual25/26 fifth histories remain paired
with the actual carries. Source only; native verification pending.
-/
namespace W20ScalarT240.Terminal31TenNineThirteenAEarlier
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

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem phase26_fourth_four_domain (z w c : Nat)
    (hz : z=1 ∨ z=10) (hw : w≤18) (hc : c≤1)
    (he : (w+z/10)%10+(z+(w+c)/10)%10=4) :
    w=3 ∨ w=12 := by
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  rcases hz with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase25_A_fourth_low (w c U : Nat)
    (hw : w≤18) (hc : c≤1) (hzero : (w+c)/10=0)
    (hU : U=3 ∨ U=12)
    (he : (w+1)%10+(w+c)%10=U) :
    (U=3 ∧ w=1 ∧ c=0) ∨ (U=12 ∧ w=5 ∧ c=1) := by
  have total : w+c<10 := by omega
  by_cases h9 : w=9
  · have hc0 : c=0 := by omega
    simp [h9,hc0] at he
    rcases hU with h3 | h12 <;> omega
  · have small : w+1<10 := by omega
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
    rcases hU with h3 | h12
    · exact Or.inl ⟨h3,by omega,by omega⟩
    · exact Or.inr ⟨h12,by omega,by omega⟩

private theorem phase25_A_fourth_high (w c U : Nat)
    (hw : w≤18) (hc : c≤1) (hone : (w+c)/10=1)
    (hU : U=3 ∨ U=12)
    (he : (w+1)%10+(w+c)%10=U) :
    (U=3 ∧ w=11 ∧ c=0) ∨ (U=12 ∧ w=15 ∧ c=1) := by
  by_cases h9 : w=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hU with h3 | h12 <;> omega
  · have large : 10≤w := by omega
    have r0 : (w+1)%10+10=w+1 := by omega
    have r1 : (w+c)%10+10=w+c := by omega
    rcases hU with h3 | h12
    · exact Or.inl ⟨h3,by omega,by omega⟩
    · exact Or.inr ⟨h12,by omega,by omega⟩

private theorem phase26_A_fifth_domain (z u v c : Nat)
    (hz : z=1 ∨ z=10) (hu : u=3 ∨ u=12)
    (hv : v≤18) (hc : c≤1)
    (he : (v+(u+z/10)/10)%10+(u+(v+c)/10)%10=6) :
    v=3 ∨ v=12 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hz with rfl | rfl <;> rcases hu with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase25_A_fifth_low (y c V : Nat)
    (hy : y≤18) (hc : c≤1) (hzero : (y+c)/10=0)
    (hV : V=3 ∨ V=12)
    (he : y%10+(y+c)%10=V) :
    (V=3 ∧ y=1 ∧ c=1) ∨ (V=12 ∧ y=6 ∧ c=0) := by
  have total : y+c<10 := by omega
  have small : y<10 := by omega
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
  rcases hV with h3 | h12
  · exact Or.inl ⟨h3,by omega,by omega⟩
  · exact Or.inr ⟨h12,by omega,by omega⟩

private theorem phase25_A_fifth_high (y c V : Nat)
    (hy : y≤18) (hc : c≤1) (hone : (y+c)/10=1)
    (hV : V=3 ∨ V=12)
    (he : y%10+(y+c)%10=V) :
    (V=3 ∧ y=11 ∧ c=1) ∨ (V=12 ∧ y=16 ∧ c=0) := by
  by_cases h9 : y=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hV with h3 | h12 <;> omega
  · have large : 10≤y := by omega
    have r0 : y%10+10=y := by omega
    have r1 : (y+c)%10+10=y+c := by omega
    rcases hV with h3 | h12
    · exact Or.inl ⟨h3,by omega,by omega⟩
    · exact Or.inr ⟨h12,by omega,by omega⟩

/-- Four correlated actual25/26 five-prefixes remain in original A.
The tuple records prefix25,H25(3),H25(4),H25(5),prefix26,H26(3),H26(4). -/
theorem caps_phase31_ten_nine_thirteen_A_earlier_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6]) :
    ((rows.getD (b+25) []).take 5,
      highCarry (b+25) (rows.getD (b+25) []) 3,
      highCarry (b+25) (rows.getD (b+25) []) 4,
      highCarry (b+25) (rows.getD (b+25) []) 5,
      (rows.getD (b+26) []).take 5,
      highCarry (b+26) (rows.getD (b+26) []) 3,
      highCarry (b+26) (rows.getD (b+26) []) 4) ∈
    [
      ([8,12,10,1,1],0,0,1,[17,5,1,3,3],0,0),
      ([8,12,10,1,6],0,0,0,[17,5,1,3,12],0,1),
      ([8,12,10,5,11],0,1,1,[17,5,1,12,3],1,0),
      ([8,12,14,11,5],1,0,1,[17,5,10,3,12],0,1)] := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 5=[8,10,10,9,13] at h31
  change (Q 27).take 5=[14,13,6,4,6] at h27
  change ((Q 25).take 5,c 25 3,c 25 4,c 25 5,
    (Q 26).take 5,c 26 3,c 26 4) ∈ [
      ([8,12,10,1,1],0,0,1,[17,5,1,3,3],0,0),
      ([8,12,10,1,6],0,0,0,[17,5,1,3,12],0,1),
      ([8,12,10,5,11],0,1,1,[17,5,1,12,3],1,0),
      ([8,12,14,11,5],1,0,1,[17,5,10,3,12],0,1)]
  have early := Terminal31TenNineThirteenEarlyFifthHistory.caps_phase31_ten_nine_thirteen_early_fifth_history
    width rows hc b hb h31
  have p28 : (Q 28).take 5=[9,7,13,8,12] := by
    rcases early with first | second | third
    · exact first.1
    · have bad : [14,13,6,8,11]=[14,13,6,4,6] :=
        second.2.2.1.symm.trans h27
      simp at bad
    · have bad : [14,13,6,8,16]=[14,13,6,4,6] :=
        third.2.2.1.symm.trans h27
      simp at bad
  have third28 : a 28 2=13 := by
    have obs := congrArg (fun P : List Nat => P.getD 2 0) p28
    change ((Q 28).take 5).getD 2 0=13 at obs
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2<5)] using obs
  have profile := Terminal25ThirdProfile.caps_phase25_third_refined_profile
    width rows hc b hb (Or.inl third28)
  change
    (a 28 2=13 ∧ a 27 2=6 ∧ c 27 3=0 ∧
      ((a 25 2=10 ∧ c 25 3=0 ∧ a 26 2=1) ∨
       (a 25 2=14 ∧ c 25 3=1 ∧ a 26 2=10))) ∨
    (a 28 2=18 ∧ a 27 2=8 ∧ c 27 3=1 ∧
      ((a 25 2=11 ∧ c 25 3=0 ∧ a 26 2=3) ∨
       (a 25 2=15 ∧ c 25 3=1 ∧ a 26 2=12))) at profile
  have thirds : (a 25 2=10 ∧ c 25 3=0 ∧ a 26 2=1) ∨
      (a 25 2=14 ∧ c 25 3=1 ∧ a 26 2=10) := by
    rcases profile with good | bad
    · exact good.2.2.2
    · have impossible := bad.1
      omega
  have domain26third : a 26 2=1 ∨ a 26 2=10 := by
    rcases thirds with low | high
    · exact Or.inl low.2.2
    · exact Or.inr high.2.2
  have one25third : (a 25 2+1)/10=1 := by
    rcases thirds with low | high
    · have v := low.1
      omega
    · have v := high.1
      omega

  have seconds := Terminal25SecondTwelve.caps_phase25_to28_seconds width rows hc b hb
  have second25 : a 25 1=12 := seconds.1
  have second26 : a 26 1=5 := seconds.2.2.1
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤28) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤28) (k : Nat) (hk : k<5) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have heads : a 25 0=8 ∧ a 26 0=17 := by
    have h25 := caps_head_bulk_except45 width rows hc (b+25) (by omega) (by omega)
    have h26 := caps_head_bulk_except45 width rows hc (b+26) (by omega) (by omega)
    have ports :
        (leftRow (b+25)).getD (cut (b+25)%20) 0=8 ∧
        (leftRow (b+26)).getD (cut (b+26)%20) 0=17 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact ⟨h25.trans ports.1,h26.trans ports.2⟩
  have p25three : (Q 25).take 3=[8,12,a 25 2] := by
    have hh := three_prefix (Q 25) (by have := hlen 25 (by decide); omega)
    change (Q 25).take 3=[a 25 0,a 25 1,a 25 2] at hh
    simpa only [heads.1,second25] using hh
  have p26three : (Q 26).take 3=[17,5,a 26 2] := by
    have hh := three_prefix (Q 26) (by have := hlen 26 (by decide); omega)
    change (Q 26).take 3=[a 26 0,a 26 1,a 26 2] at hh
    simpa only [heads.2,second26] using hh
  have p25four : (Q 25).take 4=[8,12,a 25 2,a 25 3] := by
    rw [append 25 (by decide) 3 (by decide),p25three] <;> rfl
  have p25five : (Q 25).take 5=[8,12,a 25 2,a 25 3,a 25 4] := by
    rw [append 25 (by decide) 4 (by decide),p25four] <;> rfl
  have p26four : (Q 26).take 4=[17,5,a 26 2,a 26 3] := by
    rw [append 26 (by decide) 3 (by decide),p26three] <;> rfl
  have p26five : (Q 26).take 5=[17,5,a 26 2,a 26 3,a 26 4] := by
    rw [append 26 (by decide) 4 (by decide),p26four] <;> rfl
  have p27four : (Q 27).take 4=[14,13,6,4] := by
    simpa only [List.take_take] using congrArg (List.take 4) h27
  have e25four := caps_window_partial_edge width rows hc b hb
    25 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 4) ((Q 26).take 4) (c 25 4)=true at e25four
  rw [p25four,p26four] at e25four
  have g25four := partial_bounds _ _ _ _ e25four
  have o25four := stationary_output 25 _ _ _ (by decide) e25four
  have last25four := congrArg (fun P : List Nat => P.getD 3 0) o25four
  change (a 25 3+(a 25 2+1)/10)%10+(a 25 3+c 25 4)%10=a 26 3 at last25four
  rw [one25third] at last25four
  have e26four := caps_window_partial_edge width rows hc b hb
    26 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 4) ((Q 27).take 4) (c 26 4)=true at e26four
  rw [p26four,p27four] at e26four
  have g26four := partial_bounds _ _ _ _ e26four
  have o26four := stationary_output 26 _ _ _ (by decide) e26four
  have last26four := congrArg (fun P : List Nat => P.getD 3 0) o26four
  change (a 26 3+a 26 2/10)%10+
    (a 26 2+(a 26 3+c 26 4)/10)%10=4 at last26four
  have domain26four := phase26_fourth_four_domain _ _ _ domain26third
    (g26four.1 _ (by simp)) g26four.2 last26four
  have e25five := caps_window_partial_edge width rows hc b hb
    25 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 5) ((Q 26).take 5) (c 25 5)=true at e25five
  rw [p25five,p26five] at e25five
  have g25five := partial_bounds _ _ _ _ e25five
  have o25five := stationary_output 25 _ _ _ (by decide) e25five
  have last25five := congrArg (fun P : List Nat => P.getD 4 0) o25five
  change (a 25 4+(a 25 3+(a 25 2+1)/10)/10)%10+
    (a 25 4+c 25 5)%10=a 26 4 at last25five
  rw [one25third] at last25five
  have e26five := caps_window_partial_edge width rows hc b hb
    26 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 5) ((Q 27).take 5) (c 26 5)=true at e26five
  rw [p26five,h27] at e26five
  have g26five := partial_bounds _ _ _ _ e26five
  have o26five := stationary_output 26 _ _ _ (by decide) e26five
  have last26five := congrArg (fun P : List Nat => P.getD 4 0) o26five
  change (a 26 4+(a 26 3+a 26 2/10)/10)%10+
    (a 26 3+(a 26 4+c 26 5)/10)%10=6 at last26five
  have domain26five := phase26_A_fifth_domain _ _ _ _
    domain26third domain26four (g26five.1 _ (by simp)) g26five.2 last26five

  have step253 := high_carry_step (b+25) (Q 25) 3
    (by have := hlen 25 (by decide); omega)
  change c 25 3=(a 25 3+c 25 4)/10 at step253
  have step254 := high_carry_step (b+25) (Q 25) 4
    (by have := hlen 25 (by decide); omega)
  change c 25 4=(a 25 4+c 25 5)/10 at step254
  have step263 := high_carry_step (b+26) (Q 26) 3
    (by have := hlen 26 (by decide); omega)
  change c 26 3=(a 26 3+c 26 4)/10 at step263
  have step264 := high_carry_step (b+26) (Q 26) 4
    (by have := hlen 26 (by decide); omega)
  change c 26 4=(a 26 4+c 26 5)/10 at step264
  have third26zero (h3 : a 26 3=3) : c 26 3=0 := by
    have cb : c 26 4≤1 := g26four.2
    rw [h3] at step263
    omega
  have third26one (h12 : a 26 3=12) : c 26 3=1 := by
    have cb : c 26 4≤1 := g26four.2
    rw [h12] at step263
    omega
  have fourth26zero (h3 : a 26 4=3) : c 26 4=0 := by
    have cb : c 26 5≤1 := g26five.2
    rw [h3] at step264
    omega
  have fourth26one (h12 : a 26 4=12) : c 26 4=1 := by
    have cb : c 26 5≤1 := g26five.2
    rw [h12] at step264
    omega
  rcases thirds with low | high
  · have zero4 : (a 25 3+c 25 4)/10=0 := step253.symm.trans low.2.1
    have fourth25 := phase25_A_fourth_low _ _ _
      (g25four.1 _ (by simp)) g25four.2 zero4 domain26four last25four
    rcases fourth25 with first | second
    · have zero5 : (a 25 4+c 25 5)/10=0 := step254.symm.trans first.2.2
      have fifth25 := phase25_A_fifth_low _ _ _
        (g25five.1 _ (by simp)) g25five.2 zero5 domain26five
        (by simpa only [first.2.1,Nat.add_zero] using last25five)
      have c263 : c 26 3=0 := third26zero first.1
      rcases fifth25 with small | large
      · have row25 : (Q 25).take 5=[8,12,10,1,1] := by
          simpa only [low.1,first.2.1,small.2.1] using p25five
        have row26 : (Q 26).take 5=[17,5,1,3,3] := by
          simpa only [low.2.2,first.1,small.1] using p26five
        have c264 : c 26 4=0 := fourth26zero small.1
        simp [row25,row26,low.2.1,first.2.2,small.2.2,c263,c264]
      · have row25 : (Q 25).take 5=[8,12,10,1,6] := by
          simpa only [low.1,first.2.1,large.2.1] using p25five
        have row26 : (Q 26).take 5=[17,5,1,3,12] := by
          simpa only [low.2.2,first.1,large.1] using p26five
        have c264 : c 26 4=1 := fourth26one large.1
        simp [row25,row26,low.2.1,first.2.2,large.2.2,c263,c264]
    · have one5 : (a 25 4+c 25 5)/10=1 := step254.symm.trans second.2.2
      have fifth25 := phase25_A_fifth_high _ _ _
        (g25five.1 _ (by simp)) g25five.2 one5 domain26five
        (by simpa only [second.2.1,Nat.add_zero] using last25five)
      rcases fifth25 with small | impossible
      · have row25 : (Q 25).take 5=[8,12,10,5,11] := by
          simpa only [low.1,second.2.1,small.2.1] using p25five
        have row26 : (Q 26).take 5=[17,5,1,12,3] := by
          simpa only [low.2.2,second.1,small.1] using p26five
        have c263 : c 26 3=1 := third26one second.1
        have c264 : c 26 4=0 := fourth26zero small.1
        simp [row25,row26,low.2.1,second.2.2,small.2.2,c263,c264]
      · have row25four : (Q 25).take 4=[8,12,10,5] := by
          simpa only [low.1,second.2.1] using p25four
        have bound := Terminal25AFifthBounds.caps_phase25_ten_five_fifth_le_fourteen
          width rows hc b hb row25four
        change a 25 4≤14 at bound
        have bad : a 25 4=16 := impossible.2.1
        exact False.elim (by omega)

  · have one4 : (a 25 3+c 25 4)/10=1 := step253.symm.trans high.2.1
    have fourth25 := phase25_A_fourth_high _ _ _
      (g25four.1 _ (by simp)) g25four.2 one4 domain26four last25four
    rcases fourth25 with first | impossible
    · have zero5 : (a 25 4+c 25 5)/10=0 := step254.symm.trans first.2.2
      have fifth25 := phase25_A_fourth_low _ _ _
        (g25five.1 _ (by simp)) g25five.2 zero5 domain26five
        (by simpa only [first.2.1] using last25five)
      rcases fifth25 with impossible | good
      · have row25four : (Q 25).take 4=[8,12,14,11] := by
          simpa only [high.1,first.2.1] using p25four
        have bound := Terminal25AFifthBounds.caps_phase25_fourteen_eleven_fifth_ge_five
          width rows hc b hb row25four
        change 5≤a 25 4 at bound
        have bad : a 25 4=1 := impossible.2.1
        exact False.elim (by omega)
      · have row25 : (Q 25).take 5=[8,12,14,11,5] := by
          simpa only [high.1,first.2.1,good.2.1] using p25five
        have row26 : (Q 26).take 5=[17,5,10,3,12] := by
          simpa only [high.2.2,first.1,good.1] using p26five
        have c263 : c 26 3=0 := third26zero first.1
        have c264 : c 26 4=1 := fourth26one good.1
        simp [row25,row26,high.2.1,first.2.2,good.2.2,c263,c264]
    · have gate := Terminal25ThirdFourteenFourthGate.caps_phase25_third_fourteen_fourth_gate
        width rows hc b hb high.1
      have targetzero : c 25 4=0 := gate.2 impossible.2.1
      have targetone : c 25 4=1 := impossible.2.2
      exact False.elim (by omega)

#print axioms caps_phase31_ten_nine_thirteen_A_earlier_five
end W20ScalarT240.Terminal31TenNineThirteenAEarlier
