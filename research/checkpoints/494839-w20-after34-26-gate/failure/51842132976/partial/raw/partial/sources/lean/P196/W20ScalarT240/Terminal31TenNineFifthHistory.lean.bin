import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31ThirdTenEarlier

/-! Refine the original31 third10/fourth9 arm using its SAME30 predecessor.
The actual30 first three [15,4,6] bound the SAME31 fifth above by13.
The paired actual33 fourth3/7 histories then retain exactly31 fifth11/13,
both with actualH31(5)=0. ActualH32(4) remains unspecified.
Six complete structural declarations are credited copies from c8c1bc77,
retaining their original410dbb8c/436c24b7 origins.
SOURCE ONLY: independent review, compilation and official replay pending. -/
namespace W20ScalarT240.Terminal31TenNineFifthHistory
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

private theorem phase30_nine_next_upper (r v k Y : Nat)
    (hk : k≤1) (hr : r=3 ∨ r=12)
    (he : (v+r/10)%10+(r+k)%10=Y) :
    Y≤13 := by
  have digitbound : (v+r/10)%10<10 := Nat.mod_lt _ (by decide)
  have bits : k=0 ∨ k=1 := by omega
  rcases hr with hr3 | hr12
  · rcases bits with bit | bit <;>
      simp [hr3,bit] at he digitbound <;> omega
  · rcases bits with bit | bit <;>
      simp [hr12,bit] at he digitbound <;> omega

private theorem phase32_zero_next_domains (v c W : Nat)
    (hv : v≤18) (hc : c≤1) (hW : W=3 ∨ W=7)
    (he : v%10+((v+c)/10)%10=W) :
    (W=3 ∧ (v=3 ∨ v=12)) ∨ (W=7 ∧ (v=7 ∨ v=16)) := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases bits with bit | bit
  · simp [bit] at he
    rcases hW with h3 | h7
    · exact Or.inl ⟨h3,Or.inl (by omega)⟩
    · exact Or.inr ⟨h7,Or.inl (by omega)⟩
  · simp [bit] at he
    rcases hW with h3 | h7
    · exact Or.inl ⟨h3,Or.inr (by omega)⟩
    · exact Or.inr ⟨h7,Or.inr (by omega)⟩

private theorem phase31_nine_fifth_pairs (y c W V : Nat)
    (hy : y≤13) (hc : c≤1) (hone : (y+c)/10=1)
    (hWV : (W=3 ∧ (V=3 ∨ V=12)) ∨ (W=7 ∧ (V=7 ∨ V=16)))
    (he : (y+1)%10+(y+c)%10=V) :
    (W=3 ∧ y=11 ∧ c=0 ∧ V=3) ∨
    (W=7 ∧ y=13 ∧ c=0 ∧ V=7) := by
  by_cases hy9 : y=9
  · have hc1 : c=1 := by omega
    simp [hy9,hc1] at he
    rcases hWV with ⟨hW,hV⟩ | ⟨hW,hV⟩ <;>
      rcases hV with hV | hV <;> omega
  · have ylarge : 10≤y := by omega
    have lowrem : (y+1)%10=y-9 := by omega
    have highrem : (y+c)%10=y+c-10 := by omega
    rw [lowrem,highrem] at he
    rcases hWV with ⟨hW,hV⟩ | ⟨hW,hV⟩
    · rcases hV with h3 | h12
      · exact Or.inl ⟨hW,by omega,by omega,h3⟩
      · omega
    · rcases hV with h7 | h16
      · exact Or.inr ⟨hW,by omega,by omega,h7⟩
      · omega

/-- The SAME30 predecessor bounds the actual31 fifth by13 whenever
the actual31 first four are [8,10,10,9]. -/
theorem caps_phase31_ten_nine_fifth_le_thirteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 4=[8,10,10,9]) :
    (rows.getD (b+31) []).getD 4 0≤13 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 4=[8,10,10,9] at h31
  change a 31 4≤13
  have third31 : a 31 2=10 := by
    have hh := congrArg (fun P : List Nat => P.getD 2 0) h31
    change ((Q 31).take 4).getD 2 0=10 at hh
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2<4)] using hh
  have history := Terminal31ThirdTenEarlier.caps_phase31_third_ten_earlier_history
    width rows hc b hb third31
  have p30three : (Q 30).take 3=[15,4,6] := history.1
  have hw6 := caps_width_six width rows hc
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have appendFifth (s : Nat) (hs : s≤31) :
      (Q s).take 5=(Q s).take 4++[a s 4] := by
    exact take_succ_getD (Q s) 4 (by have := hlen s hs; omega)
  have p30four : (Q 30).take 4=[15,4,6,a 30 3] := by
    rw [take_succ_getD (Q 30) 3 (by have := hlen 30 (by decide); omega),
      p30three] <;> rfl
  have p30five : (Q 30).take 5=[15,4,6,a 30 3,a 30 4] := by
    rw [appendFifth 30 (by decide),p30four] <;> rfl
  have p31five : (Q 31).take 5=[8,10,10,9,a 31 4] := by
    rw [appendFifth 31 (by decide),h31] <;> rfl
  have e30 := caps_window_partial_edge width rows hc b hb
    30 (by decide) 5 (by decide) hw5
  change partialEdgeB 30 ((Q 30).take 5) ((Q 31).take 5) (c 30 5)=true at e30
  rw [p30five,p31five] at e30
  have g30 := partial_bounds _ _ _ _ e30
  have out30 := stationary_output 30 _ _ _ (by decide) e30
  have fourth30 := congrArg (fun P : List Nat => P.getD 3 0) out30
  have fifth30 := congrArg (fun P : List Nat => P.getD 4 0) out30
  change (a 30 3)%10+
    (6+(a 30 3+(a 30 4+c 30 5)/10)/10)%10=9 at fourth30
  change (a 30 4+(a 30 3)/10)%10+
    (a 30 3+(a 30 4+c 30 5)/10)%10=a 31 4 at fifth30
  have actual_k_bound : (a 30 4+c 30 5)/10≤1 := by
    have hy : a 30 4≤18 := g30.1 _ (by simp)
    have hi : c 30 5≤1 := g30.2
    omega
  have rdomain := phase30_six_to_nine _ _
    (g30.1 _ (by simp)) actual_k_bound fourth30
  exact phase30_nine_next_upper _ _ _ _ actual_k_bound rdomain fifth30

/-- The paired actual33 fourth3/7 histories retain exactly the SAME31
fifth11/13 cases, both with actualH31(5)=0. -/
theorem caps_phase31_ten_nine_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (W : Nat) (hW : W=3 ∨ W=7)
    (h31 : (rows.getD (b+31) []).take 4=[8,10,10,9])
    (hc31 : highCarry (b+31) (rows.getD (b+31) []) 4=1)
    (h33 : (rows.getD (b+33) []).take 4=[10,3,2,W]) :
    (W=3 ∧
      (rows.getD (b+31) []).take 5=[8,10,10,9,11] ∧
      highCarry (b+31) (rows.getD (b+31) []) 5=0 ∧
      (rows.getD (b+32) []).take 5=[18,1,2,0,3]) ∨
    (W=7 ∧
      (rows.getD (b+31) []).take 5=[8,10,10,9,13] ∧
      highCarry (b+31) (rows.getD (b+31) []) 5=0 ∧
      (rows.getD (b+32) []).take 5=[18,1,2,0,7]) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 4=[8,10,10,9] at h31
  change c 31 4=1 at hc31
  change (Q 33).take 4=[10,3,2,W] at h33
  change (W=3 ∧ (Q 31).take 5=[8,10,10,9,11] ∧
      c 31 5=0 ∧ (Q 32).take 5=[18,1,2,0,3]) ∨
    (W=7 ∧ (Q 31).take 5=[8,10,10,9,13] ∧
      c 31 5=0 ∧ (Q 32).take 5=[18,1,2,0,7])
  have upper31 := caps_phase31_ten_nine_fifth_le_thirteen
    width rows hc b hb h31
  change a 31 4≤13 at upper31
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤32) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have appendFifth (s : Nat) (hs : s≤32) :
      (Q s).take 5=(Q s).take 4++[a s 4] := by
    exact take_succ_getD (Q s) 4 (by have := hlen s hs; omega)
  have e31four := caps_window_partial_edge width rows hc b hb
    31 (by decide) 4 (by decide) hw4
  change partialEdgeB 31 ((Q 31).take 4) ((Q 32).take 4) (c 31 4)=true at e31four
  rw [h31,hc31] at e31four
  have out31four := stationary_output 31 _ _ _ (by decide) e31four
  change [18,1,2,0]=(Q 32).take 4 at out31four
  have p32four : (Q 32).take 4=[18,1,2,0] := out31four.symm
  have p31five : (Q 31).take 5=[8,10,10,9,a 31 4] := by
    rw [appendFifth 31 (by decide),h31] <;> rfl
  have p32five : (Q 32).take 5=[18,1,2,0,a 32 4] := by
    rw [appendFifth 32 (by decide),p32four] <;> rfl
  have e32 := caps_window_partial_edge width rows hc b hb
    32 (by decide) 5 (by decide) hw5
  change partialEdgeB 32 ((Q 32).take 5) ((Q 33).take 4) (c 32 5)=true at e32
  rw [p32five,h33] at e32
  have g32 := partial_bounds _ _ _ _ e32
  have out32 := moving_output 32 _ _ _ (by decide) e32
  have last32 := congrArg (fun P : List Nat => P.getD 3 0) out32
  change (a 32 4)%10+(0+(a 32 4+c 32 5)/10)%10=W at last32
  simp only [Nat.zero_add] at last32
  have vdomain := phase32_zero_next_domains _ _ _
    (g32.1 _ (by simp)) g32.2 hW last32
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
  have pairs := phase31_nine_fifth_pairs _ _ _ _
    upper31 g31.2 one31 vdomain last31
  rcases pairs with h3 | h7
  · refine Or.inl ⟨h3.1,?_,h3.2.2.1,?_⟩
    · simpa only [h3.2.1] using p31five
    · simpa only [h3.2.2.2] using p32five
  · refine Or.inr ⟨h7.1,?_,h7.2.2.1,?_⟩
    · simpa only [h7.2.1] using p31five
    · simpa only [h7.2.2.2] using p32five

#print axioms caps_phase31_ten_nine_fifth_le_thirteen
#print axioms caps_phase31_ten_nine_fifth_profile
end W20ScalarT240.Terminal31TenNineFifthHistory
