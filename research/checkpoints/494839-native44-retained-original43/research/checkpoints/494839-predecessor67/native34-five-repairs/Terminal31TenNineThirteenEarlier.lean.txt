import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail
import P196.W20ScalarT240.Terminal31ThirdTenEarlier

/-! Earlier actual30/29 consequences of original31[8,10,10,9,13].
The9 wrap is retained in the actual29 fifth alternative.
Source only: independent review, compilation and official replay pending. -/
namespace W20ScalarT240.Terminal31TenNineThirteenEarlier
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

-- Exact complete private projection copied from accepted PrefixWindowCaps4e9b.
private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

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

private theorem phase30_nine_thirteen_inverse (r v c : Nat)
    (hr : r≤18) (hv : v≤18) (hc : c≤1)
    (hfour : r%10+(6+(r+(v+c)/10)/10)%10=9)
    (hfive : (v+r/10)%10+(r+(v+c)/10)%10=13) :
    r=3 ∧ v=9 ∧ c=1 := by
  have bound : (v+c)/10≤1 := by omega
  have domain := phase30_six_to_nine r ((v+c)/10) hr bound hfour
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases domain with rfl | rfl
  · change v%10+(3+(v+c)/10)%10=13 at hfive
    rcases bits with bit | bit
    · have rem : v%10<10 := Nat.mod_lt _ (by decide)
      simp [bit] at hfive
      omega
    · simp [bit] at hfive
      have small : v<10 := by omega
      rw [Nat.mod_eq_of_lt small] at hfive
      exact ⟨rfl,by omega,by omega⟩
  · change (v+1)%10+(12+(v+c)/10)%10=13 at hfive
    have rem : (v+1)%10<10 := Nat.mod_lt _ (by decide)
    rcases bits with bit | bit <;> simp [bit] at hfive <;> omega

private theorem phase29_fourth_three (r c : Nat)
    (hr : r≤18) (hc : c≤1) (hone : (r+c)/10=1)
    (he : (r+1)%10+(r+c)%10=3) : r=11 ∧ c=0 := by
  have notnine : r≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at he
  have large : 10≤r := by omega
  have low : (r+1)%10=r-9 := by omega
  have high : (r+c)%10=r+c-10 := by omega
  rw [low,high] at he
  exact ⟨by omega,by omega⟩

private theorem phase29_fifth_nine (v c : Nat)
    (hv : v≤18) (hc : c≤1) (hzero : (v+c)/10=0)
    (he : (v+1)%10+(v+c)%10=9) :
    (v=4 ∨ v=9) ∧ c=0 := by
  have small : v+c<10 := by omega
  by_cases h9 : v=9
  · exact ⟨Or.inr h9,by omega⟩
  · have low : v+1<10 := by omega
    rw [Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt small] at he
    exact ⟨Or.inl (by omega),by omega⟩

/-- Original31 fifth13 fixes the SAME30 prefix and two SAME29 fifth
alternatives, without any added high-carry hypothesis. -/
theorem caps_phase31_ten_nine_thirteen_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13]) :
    (rows.getD (b+30) []).take 5=[15,4,6,3,9] ∧
      highCarry (b+30) (rows.getD (b+30) []) 5=1 ∧
      (((rows.getD (b+29) []).take 5=[17,11,12,11,4]) ∨
       ((rows.getD (b+29) []).take 5=[17,11,12,11,9])) ∧
      highCarry (b+29) (rows.getD (b+29) []) 4=0 ∧
      highCarry (b+29) (rows.getD (b+29) []) 5=0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 5=[8,10,10,9,13] at h31
  change (Q 30).take 5=[15,4,6,3,9] ∧ c 30 5=1 ∧
    (((Q 29).take 5=[17,11,12,11,4]) ∨
     ((Q 29).take 5=[17,11,12,11,9])) ∧ c 29 4=0 ∧ c 29 5=0
  have third31 : a 31 2=10 := by
    have hh := congrArg (fun P : List Nat => P.getD 2 0) h31
    change ((Q 31).take 5).getD 2 0=10 at hh
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2<5)] using hh
  have history := Terminal31ThirdTenEarlier.caps_phase31_third_ten_earlier_history
    width rows hc b hb third31
  have p30three : (Q 30).take 3=[15,4,6] := history.1
  have p29three : (Q 29).take 3=[17,11,12] := history.2.1
  have hc29three : c 29 3=1 := history.2.2.1
  have hw6 := caps_width_six width rows hc
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤31) (k : Nat) (hk : k<5) :
      (Q s).take (k+1)=(Q s).take k++[a s k] := by
    exact take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have p30four : (Q 30).take 4=[15,4,6,a 30 3] := by
    rw [append 30 (by decide) 3 (by decide),p30three] <;> rfl
  have p30five : (Q 30).take 5=[15,4,6,a 30 3,a 30 4] := by
    rw [append 30 (by decide) 4 (by decide),p30four] <;> rfl
  have e30 := caps_window_partial_edge width rows hc b hb
    30 (by decide) 5 (by decide) hw5
  change partialEdgeB 30 ((Q 30).take 5) ((Q 31).take 5) (c 30 5)=true at e30
  rw [p30five,h31] at e30
  have g30 := partial_bounds _ _ _ _ e30
  have out30 := stationary_output 30 _ _ _ (by decide) e30
  have fourth30 := congrArg (fun P : List Nat => P.getD 3 0) out30
  have fifth30 := congrArg (fun P : List Nat => P.getD 4 0) out30
  change (a 30 3)%10+(6+(a 30 3+(a 30 4+c 30 5)/10)/10)%10=9
    at fourth30
  change (a 30 4+(a 30 3)/10)%10+(a 30 3+(a 30 4+c 30 5)/10)%10=13
    at fifth30
  have pair30 := phase30_nine_thirteen_inverse _ _ _
    (g30.1 _ (by simp)) (g30.1 _ (by simp)) g30.2 fourth30 fifth30
  have exact30 : (Q 30).take 5=[15,4,6,3,9] := by
    rw [p30five,pair30.1,pair30.2.1] <;> rfl
  have p29four : (Q 29).take 4=[17,11,12,a 29 3] := by
    rw [append 29 (by decide) 3 (by decide),p29three] <;> rfl
  have p29five : (Q 29).take 5=[17,11,12,a 29 3,a 29 4] := by
    rw [append 29 (by decide) 4 (by decide),p29four] <;> rfl
  have e29 := caps_window_partial_edge width rows hc b hb
    29 (by decide) 5 (by decide) hw5
  change partialEdgeB 29 ((Q 29).take 5) ((Q 30).take 5) (c 29 5)=true at e29
  rw [p29five,exact30] at e29
  have g29 := partial_bounds _ _ _ _ e29
  have out29 := stationary_output 29 _ _ _ (by decide) e29
  have fourth29 := congrArg (fun P : List Nat => P.getD 3 0) out29
  have fifth29 := congrArg (fun P : List Nat => P.getD 4 0) out29
  change (a 29 3+1)%10+(a 29 3+(a 29 4+c 29 5)/10)%10=3 at fourth29
  change (a 29 4+(a 29 3+1)/10)%10+(a 29 4+c 29 5)%10=9 at fifth29
  have step29three := high_carry_step (b+29) (Q 29) 3
    (by have := hlen 29 (by decide); omega)
  have step29four := high_carry_step (b+29) (Q 29) 4
    (by have := hlen 29 (by decide); omega)
  change c 29 3=(a 29 3+c 29 4)/10 at step29three
  change c 29 4=(a 29 4+c 29 5)/10 at step29four
  have carry29four : c 29 4≤1 := by
    have bound := g29.1 (a 29 4) (by simp)
    have bit := g29.2
    omega
  have one29 : (a 29 3+c 29 4)/10=1 := by omega
  rw [←step29four] at fourth29
  have pair29 := phase29_fourth_three _ _
    (g29.1 _ (by simp)) carry29four one29 fourth29
  rw [pair29.1] at fifth29
  change (a 29 4+1)%10+(a 29 4+c 29 5)%10=9 at fifth29
  have zero29 : (a 29 4+c 29 5)/10=0 := by omega
  have fifth := phase29_fifth_nine _ _
    (g29.1 _ (by simp)) g29.2 zero29 fifth29
  refine ⟨exact30,pair30.2.2,?_,pair29.2,fifth.2⟩
  rcases fifth.1 with h4 | h9
  · left
    rw [p29five,pair29.1,h4] <;> rfl
  · right
    rw [p29five,pair29.1,h9] <;> rfl

#print axioms caps_phase31_ten_nine_thirteen_earlier_history

/-- The physical30 complementary-nine tail forces the target31 inward
carry to zero, without assuming a future33 prefix. -/
theorem caps_phase31_ten_nine_thirteen_carry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13]) :
    highCarry (b+31) (rows.getD (b+31) []) 5=0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  have earlier := caps_phase31_ten_nine_thirteen_earlier_history
    width rows hc b hb h31
  have p30five : (Q 30).take 5=[15,4,6,3,9] := earlier.1
  have source_high : highCarry (b+30) (Q 30) 5=1 := earlier.2.1
  have hw6 := caps_width_six width rows hc
  have hw5 : 5≤width := by omega
  have edge31 := caps_window_partial_edge width rows hc b hb
    31 (by decide) 5 (by decide) hw5
  have bit := (partial_bounds _ _ _ _ edge31).2
  change highCarry (b+31) (Q 31) 5≤1 at bit
  have bits : highCarry (b+31) (Q 31) 5=0 ∨
      highCarry (b+31) (Q 31) 5=1 := by omega
  rcases bits with good | bad
  · exact good
  · have actual30 : edgeB width (b+30) (Q 30) (Q 31)=true := by
      have he := caps_edge width rows hc (b+30) (by omega)
      have next : (b+30+1)%240=b+31 := by omega
      rw [next] at he
      exact he
    have ports : leftLow (b+30) (cut (b+30))=1 ∧
        clock (b+30)=1 ∧ advance (b+30)=0 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    have source_nine : (Q 30).getD 4 0=9 := by
      have value := congrArg (fun P : List Nat => P.getD 4 0) p30five
      change ((Q 30).take 5).getD 4 0=9 at value
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by decide : 4<5)] using value
    have source_low : lowCarry (b+30) (Q 30) 5=0 := by
      unfold lowCarry
      rw [p30five,ports.1] <;> rfl
    exact False.elim (StationaryNineTail.stationary_nine_tail_dual_impossible
      width (b+30) (b+31) (Q 30) (Q 31) 5 actual30
      ports.2.1 ports.2.2 (by decide) hw5
      source_nine source_low source_high bad)

#print axioms caps_phase31_ten_nine_thirteen_carry

end W20ScalarT240.Terminal31TenNineThirteenEarlier
