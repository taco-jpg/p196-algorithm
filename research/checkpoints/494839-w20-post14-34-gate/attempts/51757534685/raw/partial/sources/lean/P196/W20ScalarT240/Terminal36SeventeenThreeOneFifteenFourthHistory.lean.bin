import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal36SeventeenThreeOneFifteenEarlier
import P196.W20ScalarT240.Terminal36SeventeenThreeOneFifteenMiddleHistory

/-! Correlated fourth-coordinate refinement of the residual original36 history.
The SAME31 and SAME32 alternatives remain paired with their actual depth4
inlets. The SAME33 fourth-coordinate alternatives retain both carry values.
Four structural helpers are exact8be2de43 copies. All research imports
remain canonical-pending; no full-family exclusion is asserted.
SOURCE ONLY: independent review, compilation and official replay pending. -/
namespace W20ScalarT240.Terminal36SeventeenThreeOneFifteenFourthHistory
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

private theorem phase33_three_two_fourth_inverse (w c A D : Nat)
    (hw : w≤18) (hc : c≤1) (hD : D=6 ∨ D=15)
    (he : partialEdgeB 33 [10,3,2,w] [1,A,4,D] c=true) :
    A=7 ∧ ((D=6 ∧ w=3 ∧ c=0) ∨ (D=15 ∧ w=7 ∧ c=1)) := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 4+(3+(2+(w+c)/10)/10)%10=A at e1
  change 2+(2+(w+c)/10)%10=4 at e2
  change w%10+(w+c)%10=D at e3
  have hk : (w+c)/10≤1 := by omega
  have innerzero : (2+(w+c)/10)/10=0 := by omega
  rw [innerzero] at e1
  have a7 : A=7 := by omega
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have highzero : (w+c)/10=0 := by
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e2
  have wsmall : w<10 := by omega
  have sumsmall : w+c<10 := by omega
  rw [Nat.mod_eq_of_lt wsmall,Nat.mod_eq_of_lt sumsmall] at e3
  refine ⟨a7,?_⟩
  rcases hD with h6 | h15
  · exact Or.inl ⟨h6,by omega,by omega⟩
  · exact Or.inr ⟨h15,by omega,by omega⟩

private theorem phase33_seven_twelve_fourth_inverse (w c A D : Nat)
    (hw : w≤18) (hc : c≤1)
    (hAD : (A=7 ∧ (D=6 ∨ D=15)) ∨ (A=16 ∧ D=15))
    (he : partialEdgeB 33 [10,7,12,w] [1,A,4,D] c=true) :
    A=16 ∧ D=15 ∧ w=7 ∧ c=0 := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 8+(7+(12+(w+c)/10)/10)%10=A at e1
  change 2+(12+(w+c)/10)%10=4 at e2
  change (w+1)%10+(w+c)%10=D at e3
  have hk : (w+c)/10≤1 := by omega
  have innerone : (12+(w+c)/10)/10=1 := by omega
  rw [innerone] at e1
  have a16 : A=16 := by omega
  have d15 : D=15 := by rcases hAD with h | h <;> omega
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have highzero : (w+c)/10=0 := by
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e2
  have sumsmall : w+c<10 := by omega
  by_cases hw9 : w=9
  · have hc0 : c=0 := by omega
    simp [hw9,hc0,d15] at e3
  · have wplus : w+1<10 := by omega
    rw [Nat.mod_eq_of_lt wplus,Nat.mod_eq_of_lt sumsmall] at e3
    exact ⟨a16,d15,by omega,by omega⟩

private theorem phase32_two_fourth_zero (r c : Nat)
    (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,1,2,r] [10,3,2] c=true) :
    r=0 := by
  have out := moving_output 32 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change r%10+(2+(r+c)/10)%10=2 at e2
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e2 <;> omega

private theorem phase32_six_fourth_domain (r c : Nat)
    (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,1,6,r] [10,7,12] c=true) :
    r=6 ∨ r=15 := by
  have out := moving_output 32 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change r%10+(6+(r+c)/10)%10=12 at e2
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases bits with bit | bit
  · simp [bit] at e2
    exact Or.inl (by omega)
  · simp [bit] at e2
    exact Or.inr (by omega)

private theorem phase31_ten_fourth_nine (w c : Nat)
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 31 [8,10,10,w] [18,1,2,0] c=true) :
    w=9 ∧ c=1 := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 1+(10+(w+c)/10)%10=2 at e2
  change (w+1)%10+(w+c)%10=0 at e3
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have highone : (w+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  by_cases hw9 : w=9
  · exact ⟨hw9,by omega⟩
  · have large : 10≤w := by omega
    have low : (w+1)%10=w-9 := by omega
    have high : (w+c)%10=w+c-10 := by omega
    rw [low,high] at e3
    omega

private theorem phase31_twelve_fourth_domain (w c T : Nat)
    (hw : w≤18) (hc : c≤1) (hT : T=6 ∨ T=15)
    (he : partialEdgeB 31 [8,10,12,w] [18,1,6,T] c=true) :
    (T=6 ∧ w=12 ∧ c=1) ∨ (T=15 ∧ w=17 ∧ c=0) := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 3+(12+(w+c)/10)%10=6 at e2
  change (w+1)%10+(w+c)%10=T at e3
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have highone : (w+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  have notnine : w≠9 := by
    intro hw9
    have hc1 : c=1 := by omega
    simp [hw9,hc1] at e3
    rcases hT with h6 | h15 <;> omega
  have large : 10≤w := by omega
  have low : (w+1)%10=w-9 := by omega
  have high : (w+c)%10=w+c-10 := by omega
  rw [low,high] at e3
  rcases hT with h6 | h15
  · exact Or.inl ⟨h6,by omega,by omega⟩
  · exact Or.inr ⟨h15,by omega,by omega⟩

/-- The residual36 profile retains the paired actual fourth coordinates
of SAME31/32, together with the genuine SAME33 depth4 carry choices. -/
theorem caps_phase36_seventeen_three_one_fifteen_fourth_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h36 : (rows.getD (b+36) []).take 5=[13,17,3,1,15]) :
    ((rows.getD (b+31) []).take 4=[8,10,10,9] ∧
      highCarry (b+31) (rows.getD (b+31) []) 4=1 ∧
      (rows.getD (b+32) []).take 4=[18,1,2,0] ∧
      (((rows.getD (b+33) []).take 4=[10,3,2,3] ∧
        highCarry (b+33) (rows.getD (b+33) []) 4=0) ∨
       ((rows.getD (b+33) []).take 4=[10,3,2,7] ∧
        highCarry (b+33) (rows.getD (b+33) []) 4=1))) ∨
    ((rows.getD (b+31) []).take 4=[8,10,12,12] ∧
      highCarry (b+31) (rows.getD (b+31) []) 4=1 ∧
      (rows.getD (b+32) []).take 4=[18,1,6,6] ∧
      (rows.getD (b+33) []).take 4=[10,7,12,7] ∧
      highCarry (b+33) (rows.getD (b+33) []) 4=0) ∨
    ((rows.getD (b+31) []).take 4=[8,10,12,17] ∧
      highCarry (b+31) (rows.getD (b+31) []) 4=0 ∧
      (rows.getD (b+32) []).take 4=[18,1,6,15] ∧
      (rows.getD (b+33) []).take 4=[10,7,12,7] ∧
      highCarry (b+33) (rows.getD (b+33) []) 4=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change ((Q 31).take 4=[8,10,10,9] ∧ c 31 4=1 ∧
      (Q 32).take 4=[18,1,2,0] ∧
      (((Q 33).take 4=[10,3,2,3] ∧ c 33 4=0) ∨
       ((Q 33).take 4=[10,3,2,7] ∧ c 33 4=1))) ∨
    ((Q 31).take 4=[8,10,12,12] ∧ c 31 4=1 ∧
      (Q 32).take 4=[18,1,6,6] ∧ (Q 33).take 4=[10,7,12,7] ∧ c 33 4=0) ∨
    ((Q 31).take 4=[8,10,12,17] ∧ c 31 4=0 ∧
      (Q 32).take 4=[18,1,6,15] ∧ (Q 33).take 4=[10,7,12,7] ∧ c 33 4=0)
  have middle :=
    Terminal36SeventeenThreeOneFifteenMiddleHistory.caps_phase36_seventeen_three_one_fifteen_middle_history
      width rows hc b hb h36
  have earlier :=
    Terminal36SeventeenThreeOneFifteenEarlier.caps_phase36_seventeen_three_one_fifteen_earlier_history
      width rows hc b hb h36
  have p34data : ∃ A D : Nat,
      ((A=7 ∧ (D=6 ∨ D=15)) ∨ (A=16 ∧ D=15)) ∧
      (Q 34).take 4=[1,A,4,D] := by
    rcases earlier.2.2 with h | h | h | h | h
    · exact ⟨7,6,Or.inl ⟨rfl,Or.inl rfl⟩,
        by simpa [List.take_take] using congrArg (List.take 4) h⟩
    · exact ⟨7,15,Or.inl ⟨rfl,Or.inr rfl⟩,
        by simpa [List.take_take] using congrArg (List.take 4) h⟩
    · exact ⟨7,15,Or.inl ⟨rfl,Or.inr rfl⟩,
        by simpa [List.take_take] using congrArg (List.take 4) h⟩
    · exact ⟨16,15,Or.inr ⟨rfl,rfl⟩,
        by simpa [List.take_take] using congrArg (List.take 4) h⟩
    · exact ⟨16,15,Or.inr ⟨rfl,rfl⟩,
        by simpa [List.take_take] using congrArg (List.take 4) h⟩
  obtain ⟨A,D,hAD,p34four⟩ := p34data
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hlen (s : Nat) (hs : s≤33) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have appendFourth (s : Nat) (hs : s≤33) :
      (Q s).take 4=(Q s).take 3++[a s 3] := by
    exact take_succ_getD (Q s) 3 (by have := hlen s hs; omega)
  have e31 := caps_window_partial_edge width rows hc b hb
    31 (by decide) 4 (by decide) hw4
  change partialEdgeB 31 ((Q 31).take 4) ((Q 32).take 4) (c 31 4)=true at e31
  have e32 := caps_window_partial_edge width rows hc b hb
    32 (by decide) 4 (by decide) hw4
  change partialEdgeB 32 ((Q 32).take 4) ((Q 33).take 3) (c 32 4)=true at e32
  have e33 := caps_window_partial_edge width rows hc b hb
    33 (by decide) 4 (by decide) hw4
  change partialEdgeB 33 ((Q 33).take 4) ((Q 34).take 4) (c 33 4)=true at e33
  rw [p34four] at e33
  rcases middle with hTen | hTwelve
  · have p31 : (Q 31).take 3=[8,10,10] := hTen.1
    have p32 : (Q 32).take 3=[18,1,2] := hTen.2.2.1
    have p33 : (Q 33).take 3=[10,3,2] := hTen.2.2.2.1
    have p31four : (Q 31).take 4=[8,10,10,a 31 3] := by
      rw [appendFourth 31 (by decide),p31] <;> rfl
    have p32four : (Q 32).take 4=[18,1,2,a 32 3] := by
      rw [appendFourth 32 (by decide),p32] <;> rfl
    have p33four : (Q 33).take 4=[10,3,2,a 33 3] := by
      rw [appendFourth 33 (by decide),p33] <;> rfl
    rw [p32four,p33] at e32
    have bounds32 := partial_bounds _ _ _ _ e32
    have rzero : a 32 3=0 :=
      phase32_two_fourth_zero _ _
        (bounds32.1 _ (by simp)) bounds32.2 e32
    rw [p31four,p32four,rzero] at e31
    have bounds31 := partial_bounds _ _ _ _ e31
    have h31 := phase31_ten_fourth_nine _ _
      (bounds31.1 _ (by simp)) bounds31.2 e31
    rw [p33four] at e33
    have bounds33 := partial_bounds _ _ _ _ e33
    have hD : D=6 ∨ D=15 := by
      rcases hAD with h | h
      · exact h.2
      · exact Or.inr h.2
    have h33 := phase33_three_two_fourth_inverse _ _ _ _
      (bounds33.1 _ (by simp)) bounds33.2 hD e33
    refine Or.inl ⟨?_,h31.2,?_,?_⟩
    · simpa only [h31.1] using p31four
    · simpa only [rzero] using p32four
    · rcases h33.2 with h | h
      · exact Or.inl ⟨by simpa only [h.2.1] using p33four,h.2.2⟩
      · exact Or.inr ⟨by simpa only [h.2.1] using p33four,h.2.2⟩
  · have p31 : (Q 31).take 3=[8,10,12] := hTwelve.1
    have p32 : (Q 32).take 3=[18,1,6] := hTwelve.2.2.1
    have p33 : (Q 33).take 3=[10,7,12] := hTwelve.2.2.2.1
    have p31four : (Q 31).take 4=[8,10,12,a 31 3] := by
      rw [appendFourth 31 (by decide),p31] <;> rfl
    have p32four : (Q 32).take 4=[18,1,6,a 32 3] := by
      rw [appendFourth 32 (by decide),p32] <;> rfl
    have p33four : (Q 33).take 4=[10,7,12,a 33 3] := by
      rw [appendFourth 33 (by decide),p33] <;> rfl
    rw [p32four,p33] at e32
    have bounds32 := partial_bounds _ _ _ _ e32
    have rdomain : a 32 3=6 ∨ a 32 3=15 :=
      phase32_six_fourth_domain _ _
        (bounds32.1 _ (by simp)) bounds32.2 e32
    rw [p31four,p32four] at e31
    have bounds31 := partial_bounds _ _ _ _ e31
    have h31 := phase31_twelve_fourth_domain _ _ _
      (bounds31.1 _ (by simp)) bounds31.2 rdomain e31
    rw [p33four] at e33
    have bounds33 := partial_bounds _ _ _ _ e33
    have h33 := phase33_seven_twelve_fourth_inverse _ _ _ _
      (bounds33.1 _ (by simp)) bounds33.2 hAD e33
    have p33seven : (Q 33).take 4=[10,7,12,7] := by
      simpa only [h33.2.2.1] using p33four
    rcases h31 with h | h
    · exact Or.inr (Or.inl
        ⟨by simpa only [h.2.1] using p31four,h.2.2,
         by simpa only [h.1] using p32four,p33seven,h33.2.2.2⟩)
    · exact Or.inr (Or.inr
        ⟨by simpa only [h.2.1] using p31four,h.2.2,
         by simpa only [h.1] using p32four,p33seven,h33.2.2.2⟩)

#print axioms caps_phase36_seventeen_three_one_fifteen_fourth_history
end W20ScalarT240.Terminal36SeventeenThreeOneFifteenFourthHistory
