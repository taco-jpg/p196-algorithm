import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31TwelveTwelveFifth

/-! A sixth-coordinate necessity for the surviving actual31 fourth12 arm.
The actual33 depth4 carry and actual34 fifth domain are explicit premises.
No deeper carry is selected independently of the supplied original rows.
SOURCE ONLY: independent review, compilation and replay pending. -/
namespace W20ScalarT240.Terminal31TwelveTwelveSixth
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

private theorem phase33_fifth_inverse (y c T : Nat)
    (hy : y≤18) (hc : c≤1) (hz : (y+c)/10=0)
    (hT : T=1 ∨ T=10) (he : y%10+(y+c)%10=T) :
    (y=0 ∧ c=1) ∨ (y=5 ∧ c=0) := by
  have small : y+c<10 := by omega
  have ysmall : y<10 := by omega
  rw [Nat.mod_eq_of_lt ysmall,Nat.mod_eq_of_lt small] at he
  rcases hT with h1 | h10
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

private theorem phase32_one_next_data (v c Y : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : v%10+(1+(v+c)/10)%10=Y) :
    1≤Y ∧ (Y=5 → v=4 ∨ v=13) := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  constructor
  · rcases bits with bit | bit <;> simp [bit] at he <;> omega
  · intro h5
    rcases bits with bit | bit
    · simp [bit] at he
      exact Or.inl (by omega)
    · simp [bit] at he
      exact Or.inr (by omega)

private theorem phase31_ten_sixth_cases (y c T : Nat)
    (hy : y≤18) (hc : c≤1) (hz : (y+c)/10=0)
    (hT : T=4 ∨ T=13) (he : (y+1)%10+(y+c)%10=T) :
    (y=1 ∧ c=1) ∨ (y=6 ∧ c=0) := by
  have small : y+c<10 := by omega
  have notnine : y≠9 := by
    intro h9
    have hc0 : c=0 := by omega
    simp [h9,hc0] at he
    rcases hT with h4 | h13 <;> omega
  have plus : y+1<10 := by omega
  rw [Nat.mod_eq_of_lt plus,Nat.mod_eq_of_lt small] at he
  rcases hT with h4 | h13
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

private theorem phase30_ten_fifth_domain (r v c : Nat)
    (hr : r=4 ∨ r=13) (hv : v≤18) (hc : c≤1)
    (he : (v+r/10)%10+(r+(v+c)/10)%10=10) :
    v=6 ∨ v=15 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hr with rfl | rfl
  · change v%10+(4+(v+c)/10)%10=10 at he
    rcases bits with bit | bit
    · simp [bit] at he
      exact Or.inl (by omega)
    · simp [bit] at he
      exact Or.inr (by omega)
  · change (v+1)%10+(13+(v+c)/10)%10=10 at he
    rcases bits with bit | bit
    · simp [bit] at he
      exact Or.inl (by omega)
    · simp [bit] at he
      exact Or.inr (by omega)

private theorem phase30_sixth_lower (x z c L Y : Nat)
    (hx : x=6 ∨ x=15) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(x+(z+c)/10)%10=Y) :
    5≤Y := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hx with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

/-- The fourth12 branch with the explicit actual33 carry and original34
fifth domain has actual31 sixth6 with inward carry0. -/
theorem caps_phase31_twelve_twelve_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 4=[8,10,12,12])
    (hc31 : highCarry (b+31) (rows.getD (b+31) []) 4=1)
    (h33 : (rows.getD (b+33) []).take 4=[10,7,12,7])
    (hc33 : highCarry (b+33) (rows.getD (b+33) []) 4=0)
    (h34 : (rows.getD (b+34) []).getD 4 0=1 ∨
      (rows.getD (b+34) []).getD 4 0=10) :
    (rows.getD (b+31) []).getD 5 0=6 ∧
      highCarry (b+31) (rows.getD (b+31) []) 6=0 ∧
      (rows.getD (b+33) []).getD 4 0=5 ∧
      highCarry (b+33) (rows.getD (b+33) []) 5=0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 4=[8,10,12,12] at h31
  change c 31 4=1 at hc31
  change (Q 33).take 4=[10,7,12,7] at h33
  change c 33 4=0 at hc33
  change a 34 4=1 ∨ a 34 4=10 at h34
  change a 31 5=6 ∧ c 31 6=0 ∧ a 33 4=5 ∧ c 33 5=0
  have fifth := Terminal31TwelveTwelveFifth.caps_phase31_twelve_twelve_fifth
    width rows hc b hb h31 hc31 h33
  change a 31 4=10 ∧ c 31 5=0 at fifth
  have hw6 := caps_width_six width rows hc
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤34) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤34) (k : Nat) (hk : k<6) :
      (Q s).take (k+1)=(Q s).take k++[a s k] := by
    exact take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have p31five : (Q 31).take 5=[8,10,12,12,10] := by
    rw [append 31 (by decide) 4 (by decide),h31,fifth.1] <;> rfl
  have e31five := caps_window_partial_edge width rows hc b hb
    31 (by decide) 5 (by decide) hw5
  change partialEdgeB 31 ((Q 31).take 5) ((Q 32).take 5) (c 31 5)=true at e31five
  rw [p31five,fifth.2] at e31five
  have out31five := stationary_output 31 _ _ _ (by decide) e31five
  change [18,1,6,6,1]=(Q 32).take 5 at out31five
  have p32five : (Q 32).take 5=[18,1,6,6,1] := out31five.symm
  have p31six : (Q 31).take 6=[8,10,12,12,10,a 31 5] := by
    rw [append 31 (by decide) 5 (by decide),p31five] <;> rfl
  have p32six : (Q 32).take 6=[18,1,6,6,1,a 32 5] := by
    rw [append 32 (by decide) 5 (by decide),p32five] <;> rfl
  have p33five : (Q 33).take 5=[10,7,12,7,a 33 4] := by
    rw [append 33 (by decide) 4 (by decide),h33] <;> rfl
  have e32 := caps_window_partial_edge width rows hc b hb
    32 (by decide) 6 (by decide) hw6
  change partialEdgeB 32 ((Q 32).take 6) ((Q 33).take 5) (c 32 6)=true at e32
  rw [p32six,p33five] at e32
  have g32 := partial_bounds _ _ _ _ e32
  have out32 := moving_output 32 _ _ _ (by decide) e32
  have last32 := congrArg (fun P : List Nat => P.getD 4 0) out32
  change (a 32 5)%10+(1+(a 32 5+c 32 6)/10)%10=a 33 4 at last32
  have data32 := phase32_one_next_data _ _ _
    (g32.1 _ (by simp)) g32.2 last32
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
  change (partialRaw 33 [10,7,12,7,a 33 4] (c 33 5)).getD 4 0=
    ((Q 34).take 5).getD 4 0 at last33
  rw [get34] at last33
  change (a 33 4)%10+(a 33 4+c 33 5)%10=a 34 4 at last33
  have step33 := high_carry_step (b+33) (Q 33) 4
    (by have := hlen 33 (by decide); omega)
  change c 33 4=(a 33 4+c 33 5)/10 at step33
  have zero33 : (a 33 4+c 33 5)/10=0 := by omega
  have cases33 := phase33_fifth_inverse _ _ _
    (g33.1 _ (by simp)) g33.2 zero33 h34 last33
  have actual33 : a 33 4=5 ∧ c 33 5=0 := by
    rcases cases33 with bad | good
    · have hp := data32.1
      omega
    · exact good
  have domain32 : a 32 5=4 ∨ a 32 5=13 := data32.2 actual33.1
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
    have hzero := fifth.2
    omega
  have cases31 := phase31_ten_sixth_cases _ _ _
    (g31.1 _ (by simp)) g31.2 zero31 domain32 last31
  have p31three : (Q 31).take 3=[8,10,12] := by
    simpa [List.take_take] using congrArg (List.take 3) h31
  have p30three : (Q 30).take 3=[15,4,8] :=
    (Terminal31EightTenTwelveHistory.caps_phase31_eight_ten_twelve_history
      width rows hc b hb p31three).1
  have p30four : (Q 30).take 4=[15,4,8,a 30 3] := by
    rw [append 30 (by decide) 3 (by decide),p30three] <;> rfl
  have p30five : (Q 30).take 5=[15,4,8,a 30 3,a 30 4] := by
    rw [append 30 (by decide) 4 (by decide),p30four] <;> rfl
  have p30six : (Q 30).take 6=[15,4,8,a 30 3,a 30 4,a 30 5] := by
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
    (8+(a 30 3+(a 30 4+(a 30 5+c 30 6)/10)/10)/10)%10=12 at fourth30
  change (a 30 4+(a 30 3)/10)%10+
    (a 30 3+(a 30 4+(a 30 5+c 30 6)/10)/10)%10=10 at fifth30
  change (a 30 5+(a 30 4+(a 30 3)/10)/10)%10+
    (a 30 4+(a 30 5+c 30 6)/10)%10=a 31 5 at sixth30
  have bound30f : a 30 4≤18 := g30.1 _ (by simp)
  have bound30s : a 30 5≤18 := g30.1 _ (by simp)
  have bound30c : c 30 6≤1 := g30.2
  have inner_bound : (a 30 5+c 30 6)/10≤1 := by omega
  have next_bound : (a 30 4+(a 30 5+c 30 6)/10)/10≤1 := by omega
  have fourth_domain := phase30_eight_to_twelve _ _
    (g30.1 _ (by simp)) next_bound fourth30
  have fifth_domain := phase30_ten_fifth_domain _ _ _
    fourth_domain bound30f inner_bound fifth30
  have lower31 := phase30_sixth_lower _ _ _ _ _
    fifth_domain bound30s bound30c sixth30
  rcases cases31 with bad | good
  · omega
  · exact ⟨good.1,good.2,actual33.1,actual33.2⟩

#print axioms caps_phase31_twelve_twelve_sixth
end W20ScalarT240.Terminal31TwelveTwelveSixth
