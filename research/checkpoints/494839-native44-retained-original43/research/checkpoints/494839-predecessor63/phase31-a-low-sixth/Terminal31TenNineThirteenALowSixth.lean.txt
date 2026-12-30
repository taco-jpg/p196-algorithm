import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal25TenOneEarlier
import P196.W20ScalarT240.Terminal31TenNineThirteenAEarlier
import P196.W20ScalarT240.Terminal31TenNineThirteenAForwardSixth

/-! Necessary sixth histories for the first two original A branches.
The SAME24 moving edge bounds actual25 sixth before the forward equations.
Original physical rows/carries and independent offsets are retained.
Complete source only; compilation and canonical replay remain pending. -/
namespace W20ScalarT240.Terminal31TenNineThirteenALowSixth
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem phase24_A_first_sixth_upper (S y d x : Nat)
    (hS : S=1 ∨ S=10) (hy : y≤18) (hd : d≤1)
    (he : (y+S/10)%10+(S+(y+d)/10)%10=x) :
    x≤11 := by
  have bits : (y+d)/10=0 ∨ (y+d)/10=1 := by omega
  rcases hS with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase24_A_second_sixth_lower (S y d x : Nat)
    (hS : S=6 ∨ S=15) (hy : y≤18) (hd : d≤1)
    (he : (y+S/10)%10+(S+(y+d)/10)%10=x) :
    5≤x := by
  have bits : (y+d)/10=0 ∨ (y+d)/10=1 := by omega
  rcases hS with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase25_A_first_sixth_profile (x c r : Nat)
    (hx : x≤11) (hc : c≤1)
    (hone : (x+c)/10=1)
    (hr : r=0 ∨ r=2 ∨ r=11 ∨ r=4 ∨ r=13)
    (he : x%10+(x+c)%10=r) :
    c=0 ∧ ((x=10 ∧ r=0) ∨ (x=11 ∧ r=2)) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;>
    rcases hr with h | h | h | h | h <;> omega

private theorem phase25_A_second_sixth_profile (x c r : Nat)
    (hx : 5≤x) (hc : c≤1)
    (hzero : (x+c)/10=0)
    (hr : r=0 ∨ r=9 ∨ r=2 ∨ r=11 ∨ r=4 ∨ r=13)
    (he : x%10+(x+c)%10=r) :
    c=1 ∧ ((x=5 ∧ r=11) ∨ (x=6 ∧ r=13)) := by
  have small : x+c<10 := by omega
  have xsmall : x<10 := by omega
  rw [Nat.mod_eq_of_lt xsmall,Nat.mod_eq_of_lt small] at he
  rcases hr with h | h | h | h | h | h <;> omega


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

private theorem getD_from_take_five (Q P : List Nat)
    (h : Q.take 5=P) (j : Nat) (hj : j<5) :
    Q.getD j 0=P.getD j 0 := by
  have obs := congrArg (fun R : List Nat => R.getD j 0) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj] using obs

private theorem phase24_A_low_seventh_carry (U V S : Nat)
    (hU : U=1 ∨ U=10) (hV : V=0 ∨ V=9)
    (hS : S=1 ∨ S=10 ∨ S=6 ∨ S=15) :
    (S+(V+(U+1)/10)/10)/10=S/10 := by
  have small : (V+(U+1)/10)/10≤1 := by
    rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;> decide
  rcases hS with rfl | rfl | rfl | rfl <;> omega

private theorem caps_phase24_A_low_next_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 7≤width)
    (U V S F : Nat) (hU : U=1 ∨ U=10) (hV : V=0 ∨ V=9)
    (h24 : (rows.getD (b+24) []).take 6=[14,3,18,U,V,S])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,1,F])
    (hSF : (F=1 ∧ (S=1 ∨ S=10)) ∨ (F=6 ∧ (S=6 ∨ S=15))) :
    (F=1 ∧ (rows.getD (b+25) []).getD 5 0≤11) ∨
    (F=6 ∧ 5≤(rows.getD (b+25) []).getD 5 0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 24).take 6=[14,3,18,U,V,S] at h24
  change (Q 25).take 5=[8,12,10,1,F] at h25
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p24seven : (Q 24).take 7=[14,3,18,U,V,S,a 24 6] := by
    rw [take_succ_getD (Q 24) 6 (by have := hlen 24 (by decide); omega),h24] <;> rfl
  have p25six : (Q 25).take 6=[8,12,10,1,F,a 25 5] := by
    rw [take_succ_getD (Q 25) 5 (by have := hlen 25 (by decide); omega),h25] <;> rfl
  have edge := caps_window_partial_edge width rows hc b hb
    24 (by decide) 7 (by decide) hw
  change partialEdgeB 24 ((Q 24).take 7) ((Q 25).take 6) (c 24 7)=true at edge
  rw [p24seven,p25six] at edge
  have bounds := partial_bounds _ _ _ _ edge
  have out := moving_output 24 _ _ _ (by decide) edge
  have last := congrArg (fun P : List Nat => P.getD 5 0) out
  change (a 24 6+(S+(V+(U+1)/10)/10)/10)%10+
    (S+(a 24 6+c 24 7)/10)%10=a 25 5 at last
  have domainS : S=1 ∨ S=10 ∨ S=6 ∨ S=15 := by
    rcases hSF with low | high
    · rcases low.2 with one | ten
      · exact Or.inl one
      · exact Or.inr (Or.inl ten)
    · rcases high.2 with six | fifteen
      · exact Or.inr (Or.inr (Or.inl six))
      · exact Or.inr (Or.inr (Or.inr fifteen))
  rw [phase24_A_low_seventh_carry U V S hU hV domainS] at last
  rcases hSF with low | high
  · exact Or.inl ⟨low.1,phase24_A_first_sixth_upper S (a 24 6) (c 24 7)
      (a 25 5) low.2 (bounds.1 _ (by simp)) bounds.2 last⟩
  · exact Or.inr ⟨high.1,phase24_A_second_sixth_lower S (a 24 6) (c 24 7)
      (a 25 5) high.2 (bounds.1 _ (by simp)) bounds.2 last⟩

private theorem caps_A_low_sixth_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 7≤width)
    (h25 : (rows.getD (b+25) []).take 4=[8,12,10,1])
    (hf : (rows.getD (b+25) []).getD 4 0=1 ∨
      (rows.getD (b+25) []).getD 4 0=6) :
    ((rows.getD (b+25) []).getD 4 0=1 ∧
      (rows.getD (b+25) []).getD 5 0≤11) ∨
    ((rows.getD (b+25) []).getD 4 0=6 ∧
      5≤(rows.getD (b+25) []).getD 5 0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  have earlier := Terminal25TenOneEarlier.caps_phase25_ten_one_earlier_sixth_profiles
    width rows hc b hb h25 hf
  change (Q 25).take 4=[8,12,10,1] at h25
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p24six : (Q 24).take 6=(Q 24).take 5++[a 24 5] :=
    take_succ_getD (Q 24) 5 (by have := hlen 24 (by decide); omega)
  have p25five : (Q 25).take 5=[8,12,10,1,a 25 4] := by
    rw [take_succ_getD (Q 25) 4 (by have := hlen 25 (by decide); omega),h25] <;> rfl
  rcases earlier with low | high
  · have p24 : (Q 24).take 6=[14,3,18,1,0,a 24 5] := by
      rw [p24six,low.1] <;> rfl
    exact caps_phase24_A_low_next_bound width rows hc b hb hw
      1 0 (a 24 5) (a 25 4) (Or.inl rfl) (Or.inl rfl)
      p24 p25five low.2.2.2
  · have p24 : (Q 24).take 6=[14,3,18,10,9,a 24 5] := by
      rw [p24six,high.1] <;> rfl
    have selection : (a 25 4=1 ∧ (a 24 5=1 ∨ a 24 5=10)) ∨
        (a 25 4=6 ∧ (a 24 5=6 ∨ a 24 5=15)) := by
      rcases high.2.2.2.2 with one | six
      · exact Or.inl ⟨one.1,Or.inr one.2⟩
      · exact Or.inr ⟨six.1,Or.inr six.2⟩
    exact caps_phase24_A_low_next_bound width rows hc b hb hw
      10 9 (a 24 5) (a 25 4) (Or.inr rfl) (Or.inr rfl)
      p24 p25five selection

/-- Necessary sixth histories for the first original A earlier-prefix branch. -/
theorem caps_phase31_ten_nine_thirteen_A_first_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,1,1]) :
    7≤width ∧ highCarry (b+25) (rows.getD (b+25) []) 6=0 ∧
    highCarry (b+26) (rows.getD (b+26) []) 5=0 ∧
    (((rows.getD (b+25) []).getD 5 0=10 ∧ (rows.getD (b+26) []).getD 5 0=0 ∧
      (rows.getD (b+27) []).getD 5 0=3 ∧ highCarry (b+27) (rows.getD (b+27) []) 6=0 ∧
      (rows.getD (b+28) []).getD 5 0=6 ∧ (rows.getD (b+29) []).getD 4 0=9) ∨
     ((rows.getD (b+25) []).getD 5 0=11 ∧ (rows.getD (b+26) []).getD 5 0=2 ∧
      (rows.getD (b+27) []).getD 5 0=5 ∧ highCarry (b+27) (rows.getD (b+27) []) 6=0 ∧
      (rows.getD (b+28) []).getD 5 0=10 ∧ (rows.getD (b+29) []).getD 4 0=4)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 5=[8,10,10,9,13] at h31
  change (Q 27).take 5=[14,13,6,4,6] at h27
  change (Q 25).take 5=[8,12,10,1,1] at h25
  change 7≤width ∧ c 25 6=0 ∧ c 26 5=0 ∧
    ((a 25 5=10 ∧ a 26 5=0 ∧
      a 27 5=3 ∧ c 27 6=0 ∧
      a 28 5=6 ∧ a 29 4=9) ∨
     (a 25 5=11 ∧ a 26 5=2 ∧
      a 27 5=5 ∧ c 27 6=0 ∧
      a 28 5=10 ∧ a 29 4=4))
  have forward := Terminal31TenNineThirteenAForwardSixth.caps_phase31_ten_nine_thirteen_A_forward_sixth
    width rows hc b hb h31 h27
  have p25four : (Q 25).take 4=[8,12,10,1] := by
    have obs := congrArg (fun P : List Nat => P.take 4) h25
    simpa [List.take_take] using obs
  have fifth25 : a 25 4=1 := getD_from_take_five _ _ h25 4 (by decide)
  have bounds := caps_A_low_sixth_bounds width rows hc b hb forward.1 p25four
    (Or.inl fifth25)
  have xbound : a 25 5≤11 := by
    rcases bounds with low | high
    · exact low.2
    · have bad := high.1
      omega
  have history := Terminal31TenNineThirteenAEarlier.caps_phase31_ten_nine_thirteen_A_earlier_five
    width rows hc b hb h31 h27
  have paired : (Q 26).take 5=[17,5,1,3,3] ∧ c 25 5=1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at history
    rcases history with first | second | third | fourth
    · exact ⟨congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.2.2.2.2.1) first,
        congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.2.2.2.1) first⟩
    · have bad : [8,12,10,1,6]=[8,12,10,1,1] :=
        (congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.1) second).symm.trans h25
      simp at bad
    · have bad : [8,12,10,5,11]=[8,12,10,1,1] :=
        (congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.1) third).symm.trans h25
      simp at bad
    · have bad : [8,12,14,11,5]=[8,12,10,1,1] :=
        (congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.1) fourth).symm.trans h25
      simp at bad
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p25six : (Q 25).take 6=[8,12,10,1,1,a 25 5] := by
    rw [take_succ_getD (Q 25) 5 (by have := hlen 25 (by decide); have := forward.1; omega),
      h25] <;> rfl
  have p26six : (Q 26).take 6=[17,5,1,3,3,a 26 5] := by
    rw [take_succ_getD (Q 26) 5 (by have := hlen 26 (by decide); have := forward.1; omega),
      paired.1] <;> rfl
  have e25 := caps_window_partial_edge width rows hc b hb
    25 (by decide) 6 (by decide) (by have := forward.1; omega)
  change partialEdgeB 25 ((Q 25).take 6) ((Q 26).take 6) (c 25 6)=true at e25
  rw [p25six,p26six] at e25
  have g25 := partial_bounds _ _ _ _ e25
  have out := stationary_output 25 _ _ _ (by decide) e25
  have last := congrArg (fun P : List Nat => P.getD 5 0) out
  change (a 25 5)%10+(a 25 5+c 25 6)%10=a 26 5 at last
  have step := high_carry_step (b+25) (Q 25) 5
    (by have := hlen 25 (by decide); have := forward.1; omega)
  change c 25 5=(a 25 5+c 25 6)/10 at step
  have relation : (a 25 5+c 25 6)/10=1 := step.symm.trans paired.2
  have domain : a 26 5=0 ∨ a 26 5=2 ∨ a 26 5=11 ∨ a 26 5=4 ∨ a 26 5=13 := by
    rcases forward.2 with first | second | third
    · rcases first.1 with zero | wrapped
      · exact Or.inl zero
      · have fifth26 : a 26 4=3 := getD_from_take_five _ _ paired.1 4 (by decide)
        have bad := wrapped.1
        omega
    · rcases second.1 with low | high
      · exact Or.inr (Or.inl low)
      · exact Or.inr (Or.inr (Or.inl high))
    · rcases third.1 with low | high
      · exact Or.inr (Or.inr (Or.inr (Or.inl low)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (high))))
  have alternatives := phase25_A_first_sixth_profile
    (a 25 5) (c 25 6) (a 26 5) xbound g25.2 relation domain last
  have e26 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 6 (by decide) (by have := forward.1; omega)
  change partialEdgeB 26 ((Q 26).take 6) ((Q 27).take 6) (c 26 6)=true at e26
  have g26 := partial_bounds _ _ _ _ e26
  have step26 := high_carry_step (b+26) (Q 26) 5
    (by have := hlen 26 (by decide); have := forward.1; omega)
  change c 26 5=(a 26 5+c 26 6)/10 at step26
  have carry26 : c 26 5=0 := by
    have bit := g26.2
    rcases alternatives.2 with low | high
    · have value := low.2
      omega
    · have value := high.2
      omega
  refine ⟨forward.1,alternatives.1,carry26,?_⟩
  rcases alternatives.2 with low | high
  · have value : a 26 5=0 := low.2
    rcases forward.2 with first | second | third
    · exact Or.inl ⟨low.1,low.2,first.2⟩
    · rcases second.1 with wrong | wrong <;> omega
    · rcases third.1 with wrong | wrong <;> omega
  · have value : a 26 5=2 := high.2
    rcases forward.2 with first | second | third
    · rcases first.1 with zero | wrapped
      · omega
      · have wrong := wrapped.2.1
        omega
    · exact Or.inr ⟨high.1,high.2,second.2⟩
    · rcases third.1 with wrong | wrong <;> omega

/-- Necessary sixth histories for the second original A earlier-prefix branch. -/
theorem caps_phase31_ten_nine_thirteen_A_second_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,1,6]) :
    7≤width ∧ highCarry (b+25) (rows.getD (b+25) []) 6=1 ∧
    highCarry (b+26) (rows.getD (b+26) []) 5=1 ∧
    (((rows.getD (b+25) []).getD 5 0=5 ∧ (rows.getD (b+26) []).getD 5 0=11 ∧
      (rows.getD (b+27) []).getD 5 0=5 ∧ highCarry (b+27) (rows.getD (b+27) []) 6=0 ∧
      (rows.getD (b+28) []).getD 5 0=10 ∧ (rows.getD (b+29) []).getD 4 0=4) ∨
     ((rows.getD (b+25) []).getD 5 0=6 ∧ (rows.getD (b+26) []).getD 5 0=13 ∧
      (rows.getD (b+27) []).getD 5 0=7 ∧ highCarry (b+27) (rows.getD (b+27) []) 6=1 ∧
      (rows.getD (b+28) []).getD 5 0=15 ∧ (rows.getD (b+29) []).getD 4 0=9)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 5=[8,10,10,9,13] at h31
  change (Q 27).take 5=[14,13,6,4,6] at h27
  change (Q 25).take 5=[8,12,10,1,6] at h25
  change 7≤width ∧ c 25 6=1 ∧ c 26 5=1 ∧
    ((a 25 5=5 ∧ a 26 5=11 ∧
      a 27 5=5 ∧ c 27 6=0 ∧
      a 28 5=10 ∧ a 29 4=4) ∨
     (a 25 5=6 ∧ a 26 5=13 ∧
      a 27 5=7 ∧ c 27 6=1 ∧
      a 28 5=15 ∧ a 29 4=9))
  have forward := Terminal31TenNineThirteenAForwardSixth.caps_phase31_ten_nine_thirteen_A_forward_sixth
    width rows hc b hb h31 h27
  have p25four : (Q 25).take 4=[8,12,10,1] := by
    have obs := congrArg (fun P : List Nat => P.take 4) h25
    simpa [List.take_take] using obs
  have fifth25 : a 25 4=6 := getD_from_take_five _ _ h25 4 (by decide)
  have bounds := caps_A_low_sixth_bounds width rows hc b hb forward.1 p25four
    (Or.inr fifth25)
  have xbound : 5≤a 25 5 := by
    rcases bounds with low | high
    · have bad := low.1
      omega
    · exact high.2
  have history := Terminal31TenNineThirteenAEarlier.caps_phase31_ten_nine_thirteen_A_earlier_five
    width rows hc b hb h31 h27
  have paired : (Q 26).take 5=[17,5,1,3,12] ∧ c 25 5=0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at history
    rcases history with first | second | third | fourth
    · have bad : [8,12,10,1,1]=[8,12,10,1,6] :=
        (congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.1) first).symm.trans h25
      simp at bad
    · exact ⟨congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.2.2.2.2.1) second,
        congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.2.2.2.1) second⟩
    · have bad : [8,12,10,5,11]=[8,12,10,1,6] :=
        (congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.1) third).symm.trans h25
      simp at bad
    · have bad : [8,12,14,11,5]=[8,12,10,1,6] :=
        (congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat => R.1) fourth).symm.trans h25
      simp at bad
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p25six : (Q 25).take 6=[8,12,10,1,6,a 25 5] := by
    rw [take_succ_getD (Q 25) 5 (by have := hlen 25 (by decide); have := forward.1; omega),
      h25] <;> rfl
  have p26six : (Q 26).take 6=[17,5,1,3,12,a 26 5] := by
    rw [take_succ_getD (Q 26) 5 (by have := hlen 26 (by decide); have := forward.1; omega),
      paired.1] <;> rfl
  have e25 := caps_window_partial_edge width rows hc b hb
    25 (by decide) 6 (by decide) (by have := forward.1; omega)
  change partialEdgeB 25 ((Q 25).take 6) ((Q 26).take 6) (c 25 6)=true at e25
  rw [p25six,p26six] at e25
  have g25 := partial_bounds _ _ _ _ e25
  have out := stationary_output 25 _ _ _ (by decide) e25
  have last := congrArg (fun P : List Nat => P.getD 5 0) out
  change (a 25 5)%10+(a 25 5+c 25 6)%10=a 26 5 at last
  have step := high_carry_step (b+25) (Q 25) 5
    (by have := hlen 25 (by decide); have := forward.1; omega)
  change c 25 5=(a 25 5+c 25 6)/10 at step
  have relation : (a 25 5+c 25 6)/10=0 := step.symm.trans paired.2
  have domain : a 26 5=0 ∨ a 26 5=9 ∨ a 26 5=2 ∨ a 26 5=11 ∨ a 26 5=4 ∨ a 26 5=13 := by
    rcases forward.2 with first | second | third
    · rcases first.1 with zero | wrapped
      · exact Or.inl zero
      · exact Or.inr (Or.inl wrapped.2.1)
    · rcases second.1 with low | high
      · exact Or.inr (Or.inr (Or.inl low))
      · exact Or.inr (Or.inr (Or.inr (Or.inl high)))
    · rcases third.1 with low | high
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl low))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (high)))))
  have alternatives := phase25_A_second_sixth_profile
    (a 25 5) (c 25 6) (a 26 5) xbound g25.2 relation domain last
  have e26 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 6 (by decide) (by have := forward.1; omega)
  change partialEdgeB 26 ((Q 26).take 6) ((Q 27).take 6) (c 26 6)=true at e26
  have g26 := partial_bounds _ _ _ _ e26
  have step26 := high_carry_step (b+26) (Q 26) 5
    (by have := hlen 26 (by decide); have := forward.1; omega)
  change c 26 5=(a 26 5+c 26 6)/10 at step26
  have carry26 : c 26 5=1 := by
    have bit := g26.2
    rcases alternatives.2 with low | high
    · have value := low.2
      omega
    · have value := high.2
      omega
  refine ⟨forward.1,alternatives.1,carry26,?_⟩
  rcases alternatives.2 with low | high
  · have value : a 26 5=11 := low.2
    rcases forward.2 with first | second | third
    · rcases first.1 with zero | wrapped
      · omega
      · have wrong := wrapped.2.1
        omega
    · exact Or.inl ⟨low.1,low.2,second.2⟩
    · rcases third.1 with wrong | wrong <;> omega
  · have value : a 26 5=13 := high.2
    rcases forward.2 with first | second | third
    · rcases first.1 with zero | wrapped
      · omega
      · have wrong := wrapped.2.1
        omega
    · rcases second.1 with wrong | wrong <;> omega
    · exact Or.inr ⟨high.1,high.2,third.2⟩

#print axioms caps_phase31_ten_nine_thirteen_A_first_sixth
#print axioms caps_phase31_ten_nine_thirteen_A_second_sixth
end W20ScalarT240.Terminal31TenNineThirteenALowSixth
