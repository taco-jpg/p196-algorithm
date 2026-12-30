import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail
import P196.W20ScalarT240.Terminal31EightTenTwelveHistory

/-! The surviving actual31 fourth12 arm has fifth10 and inward carry0.
Forward32/33 permits fifth10 or14; equality14 in the SAME30 predecessor
creates the accepted stationary complementary-nine obstruction.
All original full edges, physical carries and independent lap offsets remain.
SOURCE ONLY: independent review, Lean compilation and official replay pending. -/
namespace W20ScalarT240.Terminal31TwelveTwelveFifth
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

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem phase32_six_next_domain (v c : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : v%10+(6+(v+c)/10)%10=7) :
    v=1 ∨ v=10 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases bits with bit | bit
  · simp [bit] at he
    exact Or.inl (by omega)
  · simp [bit] at he
    exact Or.inr (by omega)

private theorem phase31_twelve_fifth_cases (y c V : Nat)
    (hy : y≤18) (hc : c≤1)
    (hone : (y+c)/10=1) (hV : V=1 ∨ V=10)
    (he : (y+1)%10+(y+c)%10=V) :
    (y=10 ∧ c=0) ∨ (y=14 ∧ c=1) := by
  have notnine : y≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hV with h1 | h10 <;> omega
  have large : 10≤y := by omega
  have low : (y+1)%10=y-9 := by omega
  have high : (y+c)%10=y+c-10 := by omega
  rw [low,high] at he
  rcases hV with h1 | h10
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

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

private theorem phase30_fourteen_equality (r v c : Nat)
    (hr : r=4 ∨ r=13) (hv : v≤18) (hc : c≤1)
    (he : (v+r/10)%10+(r+(v+c)/10)%10=14) :
    r=4 ∧ v=9 ∧ c=1 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hr with rfl | rfl
  · change v%10+(4+(v+c)/10)%10=14 at he
    rcases bits with bit | bit
    · simp [bit] at he
      omega
    · simp [bit] at he
      exact ⟨rfl,by omega,by omega⟩
  · change (v+1)%10+(13+(v+c)/10)%10=14 at he
    have digit : (v+1)%10<10 := Nat.mod_lt _ (by decide)
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

/-- Under the actual fourth12/H4=1 arm and SAME33 prefix, the fifth
coefficient is ten with actual inward carry zero. -/
theorem caps_phase31_twelve_twelve_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 4=[8,10,12,12])
    (hc31 : highCarry (b+31) (rows.getD (b+31) []) 4=1)
    (h33 : (rows.getD (b+33) []).take 4=[10,7,12,7]) :
    (rows.getD (b+31) []).getD 4 0=10 ∧
      highCarry (b+31) (rows.getD (b+31) []) 5=0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 4=[8,10,12,12] at h31
  change c 31 4=1 at hc31
  change (Q 33).take 4=[10,7,12,7] at h33
  change a 31 4=10 ∧ c 31 5=0
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤32) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have appendFifth (s : Nat) (hs : s≤32) :
      (Q s).take 5=(Q s).take 4++[a s 4] := by
    exact take_succ_getD (Q s) 4 (by have := hlen s hs; omega)
  have p31three : (Q 31).take 3=[8,10,12] := by
    simpa [List.take_take] using congrArg (List.take 3) h31
  have history :=
    Terminal31EightTenTwelveHistory.caps_phase31_eight_ten_twelve_history
      width rows hc b hb p31three
  have p30three : (Q 30).take 3=[15,4,8] := history.1
  have e31four := caps_window_partial_edge width rows hc b hb
    31 (by decide) 4 (by decide) hw4
  change partialEdgeB 31 ((Q 31).take 4) ((Q 32).take 4) (c 31 4)=true at e31four
  rw [h31,hc31] at e31four
  have out31four := stationary_output 31 _ _ _ (by decide) e31four
  change [18,1,6,6]=(Q 32).take 4 at out31four
  have p32four : (Q 32).take 4=[18,1,6,6] := out31four.symm
  have p31five : (Q 31).take 5=[8,10,12,12,a 31 4] := by
    rw [appendFifth 31 (by decide),h31] <;> rfl
  have p32five : (Q 32).take 5=[18,1,6,6,a 32 4] := by
    rw [appendFifth 32 (by decide),p32four] <;> rfl
  have e32 := caps_window_partial_edge width rows hc b hb
    32 (by decide) 5 (by decide) hw5
  change partialEdgeB 32 ((Q 32).take 5) ((Q 33).take 4) (c 32 5)=true at e32
  rw [p32five,h33] at e32
  have g32 := partial_bounds _ _ _ _ e32
  have out32 := moving_output 32 _ _ _ (by decide) e32
  have last32 := congrArg (fun P : List Nat => P.getD 3 0) out32
  change (a 32 4)%10+(6+(a 32 4+c 32 5)/10)%10=7 at last32
  have vdomain : a 32 4=1 ∨ a 32 4=10 :=
    phase32_six_next_domain _ _ (g32.1 _ (by simp)) g32.2 last32
  have e31 := caps_window_partial_edge width rows hc b hb
    31 (by decide) 5 (by decide) hw5
  change partialEdgeB 31 ((Q 31).take 5) ((Q 32).take 5) (c 31 5)=true at e31
  rw [p31five,p32five] at e31
  have g31 := partial_bounds _ _ _ _ e31
  have out31 := stationary_output 31 _ _ _ (by decide) e31
  have last31 := congrArg (fun P : List Nat => P.getD 4 0) out31
  change (a 31 4+1)%10+(a 31 4+c 31 5)%10=a 32 4 at last31
  have carry31 := high_carry_step (b+31) (Q 31) 4
    (by have := hlen 31 (by decide); omega)
  change c 31 4=(a 31 4+c 31 5)/10 at carry31
  have one31 : (a 31 4+c 31 5)/10=1 := by omega
  have cases31 := phase31_twelve_fifth_cases _ _ _
    (g31.1 _ (by simp)) g31.2 one31 vdomain last31
  rcases cases31 with good | bad
  · exact good
  · have p30four : (Q 30).take 4=[15,4,8,a 30 3] := by
      rw [take_succ_getD (Q 30) 3 (by have := hlen 30 (by decide); omega),
        p30three] <;> rfl
    have p30five : (Q 30).take 5=[15,4,8,a 30 3,a 30 4] := by
      rw [appendFifth 30 (by decide),p30four] <;> rfl
    have e30 := caps_window_partial_edge width rows hc b hb
      30 (by decide) 5 (by decide) hw5
    change partialEdgeB 30 ((Q 30).take 5) ((Q 31).take 5) (c 30 5)=true at e30
    rw [p30five,p31five] at e30
    have g30 := partial_bounds _ _ _ _ e30
    have out30 := stationary_output 30 _ _ _ (by decide) e30
    have fourth30 := congrArg (fun P : List Nat => P.getD 3 0) out30
    have fifth30 := congrArg (fun P : List Nat => P.getD 4 0) out30
    change (a 30 3)%10+
      (8+(a 30 3+(a 30 4+c 30 5)/10)/10)%10=12 at fourth30
    change (a 30 4+(a 30 3)/10)%10+
      (a 30 3+(a 30 4+c 30 5)/10)%10=a 31 4 at fifth30
    have actual_k_bound : (a 30 4+c 30 5)/10≤1 := by
      have hy : a 30 4≤18 := g30.1 _ (by simp)
      have hi : c 30 5≤1 := g30.2
      omega
    have rdomain := phase30_eight_to_twelve _ _
      (g30.1 _ (by simp)) actual_k_bound fourth30
    rw [bad.1] at fifth30
    have equality := phase30_fourteen_equality _ _ _
      rdomain (g30.1 _ (by simp)) g30.2 fifth30
    have actual30 : edgeB width (b+30) (Q 30) (Q 31)=true := by
      have he := caps_edge width rows hc (b+30) (by omega)
      have next : (b+30+1)%240=b+31 := by omega
      rw [next] at he
      exact he
    have ports : leftLow (b+30) (cut (b+30))=1 ∧
        clock (b+30)=1 ∧ advance (b+30)=0 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    have source_nine : (Q 30).getD 4 0=9 := equality.2.1
    have source_high : highCarry (b+30) (Q 30) 5=1 := equality.2.2
    have source_low : lowCarry (b+30) (Q 30) 5=0 := by
      unfold lowCarry
      rw [p30five,equality.1,equality.2.1,ports.1] <;> rfl
    exact False.elim (StationaryNineTail.stationary_nine_tail_dual_impossible
      width (b+30) (b+31) (Q 30) (Q 31) 5 actual30
      ports.2.1 ports.2.2 (by decide) hw5
      source_nine source_low source_high bad.2)

#print axioms caps_phase31_twelve_twelve_fifth
end W20ScalarT240.Terminal31TwelveTwelveFifth
