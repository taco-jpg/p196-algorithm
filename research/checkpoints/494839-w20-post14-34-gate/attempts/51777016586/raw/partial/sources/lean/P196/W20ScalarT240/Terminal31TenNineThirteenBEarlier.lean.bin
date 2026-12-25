import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal25SecondTwelve
import P196.W20ScalarT240.Terminal31ThirteenMiddleHistoryTen
import P196.W20ScalarT240.Terminal25TenSevenFifthGate

/-!
Three paired actual25/26 fifth histories in history B of original31.
The fourth candidate, actual25[8,12,10,7,16] with H25(5)=1,
contradicts the same-row phase24-to25 equality-carry gate.
No extra width, future33, or independent inlet premise is added.
Complete source only; compilation and canonical replay pending.
-/
namespace W20ScalarT240.Terminal31TenNineThirteenBEarlier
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

private theorem phase26_C_fourth_domain (x u c : Nat)
    (hx : x=1 ∨ x=10) (hu : u≤18) (hc : c≤1)
    (he : (u+x/10)%10+(x+(u+c)/10)%10=8) :
    u=7 ∨ u=16 := by
  have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  rcases hx with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase25_ten_C_fourth_profile (w c U : Nat)
    (hw : w≤18) (hc : c≤1) (hzero : (w+c)/10=0)
    (hU : U=7 ∨ U=16)
    (he : (w+1)%10+(w+c)%10=U) :
    (U=7 ∧ w=3 ∧ c=0) ∨ (U=16 ∧ w=7 ∧ c=1) := by
  have total : w+c<10 := by omega
  by_cases h9 : w=9
  · have hc0 : c=0 := by omega
    simp [h9,hc0] at he
    rcases hU with h7 | h16 <;> omega
  · have small : w+1<10 := by omega
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
    rcases hU with h7 | h16
    · exact Or.inl ⟨h7,by omega,by omega⟩
    · exact Or.inr ⟨h16,by omega,by omega⟩

private theorem phase26_B_fifth_domain (u v c : Nat)
    (hu : u=7 ∨ u=16) (hv : v≤18) (hc : c≤1)
    (he : (v+u/10)%10+(u+(v+c)/10)%10=11) :
    v=4 ∨ v=13 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hu with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase25_B_low_fifth_profile (y c V : Nat)
    (hy : y≤18) (hc : c≤1) (hzero : (y+c)/10=0)
    (hV : V=4 ∨ V=13)
    (he : y%10+(y+c)%10=V) :
    (V=4 ∧ y=2 ∧ c=0) ∨ (V=13 ∧ y=6 ∧ c=1) := by
  have total : y+c<10 := by omega
  have small : y<10 := by omega
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
  rcases hV with h4 | h13
  · exact Or.inl ⟨h4,by omega,by omega⟩
  · exact Or.inr ⟨h13,by omega,by omega⟩

private theorem phase25_B_high_fifth_profile (y c V : Nat)
    (hy : y≤18) (hc : c≤1) (hone : (y+c)/10=1)
    (hV : V=4 ∨ V=13)
    (he : y%10+(y+c)%10=V) :
    (V=4 ∧ y=12 ∧ c=0) ∨ (V=13 ∧ y=16 ∧ c=1) := by
  by_cases h9 : y=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hV with h4 | h13 <;> omega
  · have large : 10≤y := by omega
    have ry : y%10=y-10 := by omega
    have rc : (y+c)%10=y+c-10 := by omega
    rw [ry,rc] at he
    rcases hV with h4 | h13
    · exact Or.inl ⟨h4,by omega,by omega⟩
    · exact Or.inr ⟨h13,by omega,by omega⟩

/-- History B of original31 has only these three correlated
actual25/26 five-prefixes. Its discarded fourth candidate has an
incompatible SAME-row target high carry. -/
theorem caps_phase31_ten_nine_thirteen_B_earlier_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,8,11]) :
    highCarry (b+25) (rows.getD (b+25) []) 3=0 ∧
    (((rows.getD (b+25) []).take 5=[8,12,10,3,2] ∧
       highCarry (b+25) (rows.getD (b+25) []) 4=0 ∧
       highCarry (b+25) (rows.getD (b+25) []) 5=0 ∧
       (rows.getD (b+26) []).take 5=[17,5,1,7,4] ∧
       highCarry (b+26) (rows.getD (b+26) []) 3=0 ∧
       highCarry (b+26) (rows.getD (b+26) []) 4=0) ∨
     ((rows.getD (b+25) []).take 5=[8,12,10,3,6] ∧
       highCarry (b+25) (rows.getD (b+25) []) 4=0 ∧
       highCarry (b+25) (rows.getD (b+25) []) 5=1 ∧
       (rows.getD (b+26) []).take 5=[17,5,1,7,13] ∧
       highCarry (b+26) (rows.getD (b+26) []) 3=0 ∧
       highCarry (b+26) (rows.getD (b+26) []) 4=1) ∨
     ((rows.getD (b+25) []).take 5=[8,12,10,7,12] ∧
       highCarry (b+25) (rows.getD (b+25) []) 4=1 ∧
       highCarry (b+25) (rows.getD (b+25) []) 5=0 ∧
       (rows.getD (b+26) []).take 5=[17,5,1,16,4] ∧
       highCarry (b+26) (rows.getD (b+26) []) 3=1 ∧
       highCarry (b+26) (rows.getD (b+26) []) 4=0)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 5=[8,10,10,9,13] at h31
  change (Q 27).take 5=[14,13,6,8,11] at h27
  change c 25 3=0 ∧
    (((Q 25).take 5=[8,12,10,3,2] ∧ c 25 4=0 ∧ c 25 5=0 ∧
       (Q 26).take 5=[17,5,1,7,4] ∧ c 26 3=0 ∧ c 26 4=0) ∨
     ((Q 25).take 5=[8,12,10,3,6] ∧ c 25 4=0 ∧ c 25 5=1 ∧
       (Q 26).take 5=[17,5,1,7,13] ∧ c 26 3=0 ∧ c 26 4=1) ∨
     ((Q 25).take 5=[8,12,10,7,12] ∧ c 25 4=1 ∧ c 25 5=0 ∧
       (Q 26).take 5=[17,5,1,16,4] ∧ c 26 3=1 ∧ c 26 4=0))
  have fifth27 : a 27 4=11 := by
    have hh := congrArg (fun P : List Nat => P.getD 4 0) h27
    change ((Q 27).take 5).getD 4 0=11 at hh
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 4<5)] using hh
  have ten := Terminal31ThirteenMiddleHistoryTen.caps_phase31_thirteen_middle_history_ten
    width rows hc b hb h31 fifth27
  change a 25 2=10 ∧ c 25 3=0 ∧ a 26 2=1 at ten
  have seconds := Terminal25SecondTwelve.caps_phase25_to28_seconds width rows hc b hb
  have second25 : a 25 1=12 := seconds.1
  have second26 : a 26 1=5 := seconds.2.2.1
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤31) (k : Nat) (hk : k<5) :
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
  have p25three : (Q 25).take 3=[8,12,10] := by
    have hh := three_prefix (Q 25) (by have := hlen 25 (by decide); omega)
    change (Q 25).take 3=[a 25 0,a 25 1,a 25 2] at hh
    simpa only [heads.1,second25,ten.1] using hh
  have p26three : (Q 26).take 3=[17,5,1] := by
    have hh := three_prefix (Q 26) (by have := hlen 26 (by decide); omega)
    change (Q 26).take 3=[a 26 0,a 26 1,a 26 2] at hh
    simpa only [heads.2,second26,ten.2.2] using hh
  have p25four : (Q 25).take 4=[8,12,10,a 25 3] := by
    rw [append 25 (by decide) 3 (by decide),p25three] <;> rfl
  have p25five : (Q 25).take 5=[8,12,10,a 25 3,a 25 4] := by
    rw [append 25 (by decide) 4 (by decide),p25four] <;> rfl
  have p26four : (Q 26).take 4=[17,5,1,a 26 3] := by
    rw [append 26 (by decide) 3 (by decide),p26three] <;> rfl
  have p26five : (Q 26).take 5=[17,5,1,a 26 3,a 26 4] := by
    rw [append 26 (by decide) 4 (by decide),p26four] <;> rfl
  have p27four : (Q 27).take 4=[14,13,6,8] := by
    simpa only [List.take_take] using congrArg (List.take 4) h27
  have e26four := caps_window_partial_edge width rows hc b hb
    26 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 4) ((Q 27).take 4) (c 26 4)=true at e26four
  rw [p26four,p27four] at e26four
  have g26four := partial_bounds _ _ _ _ e26four
  have o26four := stationary_output 26 _ _ _ (by decide) e26four
  have last26four := congrArg (fun P : List Nat => P.getD 3 0) o26four
  change (a 26 3)%10+(1+(a 26 3+c 26 4)/10)%10=8 at last26four
  have ud := phase26_C_fourth_domain 1 (a 26 3) (c 26 4) (Or.inl rfl)
    (g26four.1 _ (by simp)) g26four.2 (by simpa only [Nat.add_zero] using last26four)
  have e26five := caps_window_partial_edge width rows hc b hb
    26 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 5) ((Q 27).take 5) (c 26 5)=true at e26five
  rw [p26five,h27] at e26five
  have g26five := partial_bounds _ _ _ _ e26five
  have o26five := stationary_output 26 _ _ _ (by decide) e26five
  have last26five := congrArg (fun P : List Nat => P.getD 4 0) o26five
  change (a 26 4+(a 26 3)/10)%10+
    (a 26 3+(a 26 4+c 26 5)/10)%10=11 at last26five
  have vd := phase26_B_fifth_domain _ _ _ ud
    (g26five.1 _ (by simp)) g26five.2 last26five
  have step263 := high_carry_step (b+26) (Q 26) 3
    (by have := hlen 26 (by decide); omega)
  change c 26 3=(a 26 3+c 26 4)/10 at step263
  have step264 := high_carry_step (b+26) (Q 26) 4
    (by have := hlen 26 (by decide); omega)
  change c 26 4=(a 26 4+c 26 5)/10 at step264
  have third26zero (h7 : a 26 3=7) : c 26 3=0 := by
    have cb : c 26 4≤1 := g26four.2
    rw [h7] at step263
    omega
  have third26one (h16 : a 26 3=16) : c 26 3=1 := by
    have cb : c 26 4≤1 := g26four.2
    rw [h16] at step263
    omega
  have fourth26zero (h4 : a 26 4=4) : c 26 4=0 := by
    have cb : c 26 5≤1 := g26five.2
    rw [h4] at step264
    omega
  have fourth26one (h13 : a 26 4=13) : c 26 4=1 := by
    have cb : c 26 5≤1 := g26five.2
    rw [h13] at step264
    omega
  have e25four := caps_window_partial_edge width rows hc b hb
    25 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 4) ((Q 26).take 4) (c 25 4)=true at e25four
  rw [p25four,p26four] at e25four
  have g25four := partial_bounds _ _ _ _ e25four
  have o25four := stationary_output 25 _ _ _ (by decide) e25four
  have last25four := congrArg (fun P : List Nat => P.getD 3 0) o25four
  change (a 25 3+1)%10+(a 25 3+c 25 4)%10=a 26 3 at last25four
  have step253 := high_carry_step (b+25) (Q 25) 3
    (by have := hlen 25 (by decide); omega)
  change c 25 3=(a 25 3+c 25 4)/10 at step253
  have zero4 : (a 25 3+c 25 4)/10=0 := step253.symm.trans ten.2.1
  have fourth25 := phase25_ten_C_fourth_profile _ _ _
    (g25four.1 _ (by simp)) g25four.2 zero4 ud last25four
  have e25five := caps_window_partial_edge width rows hc b hb
    25 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 5) ((Q 26).take 5) (c 25 5)=true at e25five
  rw [p25five,p26five] at e25five
  have g25five := partial_bounds _ _ _ _ e25five
  have o25five := stationary_output 25 _ _ _ (by decide) e25five
  have last25five := congrArg (fun P : List Nat => P.getD 4 0) o25five
  change (a 25 4+(a 25 3+1)/10)%10+(a 25 4+c 25 5)%10=a 26 4 at last25five
  have step254 := high_carry_step (b+25) (Q 25) 4
    (by have := hlen 25 (by decide); omega)
  change c 25 4=(a 25 4+c 25 5)/10 at step254
  refine ⟨ten.2.1,?_⟩
  rcases fourth25 with low | high
  · have zero5 : (a 25 4+c 25 5)/10=0 := step254.symm.trans low.2.2
    have fifth25 := phase25_B_low_fifth_profile _ _ _
      (g25five.1 _ (by simp)) g25five.2 zero5 vd
      (by simpa only [low.2.1,Nat.add_zero] using last25five)
    have c263 : c 26 3=0 := third26zero low.1
    rcases fifth25 with small | large
    · refine Or.inl ⟨?_,low.2.2,small.2.2,?_,c263,fourth26zero small.1⟩
      · simpa only [low.2.1,small.2.1] using p25five
      · simpa only [low.1,small.1] using p26five
    · refine Or.inr (Or.inl ⟨?_,low.2.2,large.2.2,?_,c263,fourth26one large.1⟩)
      · simpa only [low.2.1,large.2.1] using p25five
      · simpa only [low.1,large.1] using p26five
  · have one5 : (a 25 4+c 25 5)/10=1 := step254.symm.trans high.2.2
    have fifth25 := phase25_B_high_fifth_profile _ _ _
      (g25five.1 _ (by simp)) g25five.2 one5 vd
      (by simpa only [high.2.1,Nat.add_zero] using last25five)
    rcases fifth25 with small | impossible
    · refine Or.inr (Or.inr ⟨?_,high.2.2,small.2.2,?_,
        third26one high.1,fourth26zero small.1⟩)
      · simpa only [high.2.1,small.2.1] using p25five
      · simpa only [high.1,small.1] using p26five
    · have exact25four : (Q 25).take 4=[8,12,10,7] := by
        simpa only [high.2.1] using p25four
      have gate := Terminal25TenSevenFifthGate.caps_phase25_ten_seven_fifth_gate
        width rows hc b hb exact25four
      have targetzero : c 25 5=0 := gate.2 impossible.2.1
      have targetone : c 25 5=1 := impossible.2.2
      exact False.elim (by omega)

#print axioms caps_phase31_ten_nine_thirteen_B_earlier_five
end W20ScalarT240.Terminal31TenNineThirteenBEarlier
