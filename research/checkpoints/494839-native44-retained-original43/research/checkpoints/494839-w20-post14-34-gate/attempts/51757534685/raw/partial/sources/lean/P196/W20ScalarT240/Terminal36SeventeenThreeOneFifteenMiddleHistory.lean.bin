import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal32SecondOne
import P196.W20ScalarT240.Terminal32ThirdNineBound
import P196.W20ScalarT240.Terminal36SeventeenThreeOneFifteenEarlier

/-! The residual original36 five-prefix has two correlated original31/32/33
three-prefix histories. Every high carry remains the actual inlet at its
specified row and depth. Seven private declarations are copied from2f7b08f6;
two_prefix and phase31_one_inverse are copied from1feac959; the corrected
phase33_two_headers is copied fromca3090b9. The three public research
imports remain canonical-pending. No native acceptance is inferred.
SOURCE ONLY: independent review, compilation and official replay pending. -/
namespace W20ScalarT240.Terminal36SeventeenThreeOneFifteenMiddleHistory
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

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem small_decimal_carry (x k : Nat)
    (hx : x≤18) (hk : k≤1) : (x+k)/10≤1 := by
  omega

private theorem phase33_seven_inverse (a z c Z : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (hZ : Z=4 ∨ Z=13)
    (he : partialEdgeB 33 [10,a,z] [1,7,Z] c=true) :
    a=3 ∧ ((Z=4 ∧ z=2) ∨ (Z=13 ∧ z=6)) := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 1+(10+(a+(z+c)/10)/10)%10=1 at e0
  change (a+1)%10+(a+(z+c)/10)%10=7 at e1
  change (z+(a+1)/10)%10+(z+c)%10=Z at e2
  have zk := small_decimal_carry z c hz hc
  have ak := small_decimal_carry a ((z+c)/10) ha zk
  have azero : (a+(z+c)/10)/10=0 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0
  have asum : a+(z+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt asum] at e1
  have athree : a=3 := by omega
  subst a
  have zzero : (z+c)/10=0 := by omega
  have zsmall : z<10 := by omega
  have zsum : z+c<10 := by omega
  change z%10+(z+c)%10=Z at e2
  rw [Nat.mod_eq_of_lt zsmall,Nat.mod_eq_of_lt zsum] at e2
  exact ⟨rfl,by rcases hZ with rfl | rfl <;> omega⟩

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  rw [h2,h1] <;> rfl

private theorem phase31_one_inverse (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 31 [8,a] [18,1] c=true) :
    a=10 ∧ c=1 := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 9+(8+(a+c)/10)%10=18 at e0
  change a%10+(a+c)%10=1 at e1
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  have outer : (a+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have anine : a≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at e1
  have large : 10≤a := by omega
  have low : a%10=a-10 := by omega
  have high : (a+c)%10=a+c-10 := by omega
  rw [low,high] at e1
  exact ⟨by omega,by omega⟩

private theorem phase33_two_headers (a z c A Z : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (hmode : (A=7 ∧ Z=13) ∨ (A=16 ∧ Z=4))
    (he : partialEdgeB 33 [10,a,z] [1,A,Z] c=true) :
    (A=7 ∧ Z=13 ∧ a=3 ∧ z=6 ∧ c=1) ∨
    (A=16 ∧ Z=4 ∧ a=7 ∧ z=12 ∧ c=0) := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 1+(10+(a+(z+c)/10)/10)%10=1 at e0
  change (a+1)%10+(a+(z+c)/10)%10=A at e1
  change (z+(a+1)/10)%10+(z+c)%10=Z at e2
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have hzero : (a+(z+c)/10)/10=0 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0
  have small : a+(z+c)/10<10 := by omega
  have asmall : a<10 := by omega
  rw [Nat.mod_eq_of_lt small] at e1
  have anine : a≠9 := by
    intro h
    simp [h] at e1
    omega
  have aplus : a+1<10 := by omega
  rw [Nat.mod_eq_of_lt aplus] at e1
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hmode with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have pair : a=3 ∧ (z+c)/10=0 := by
      rcases bits with bit | bit
      · rw [bit] at e1
        exact ⟨by omega,bit⟩
      · rw [bit] at e1
        omega
    rw [pair.1] at e2
    change z%10+(z+c)%10=13 at e2
    have zsmall : z+c<10 := by omega
    rw [Nat.mod_eq_of_lt (show z<10 by omega),Nat.mod_eq_of_lt zsmall] at e2
    exact Or.inl ⟨rfl,rfl,pair.1,by omega,by omega⟩
  · have pair : a=7 ∧ (z+c)/10=1 := by
      rcases bits with bit | bit
      · rw [bit] at e1
        omega
      · rw [bit] at e1
        exact ⟨by omega,bit⟩
    rw [pair.1] at e2
    change z%10+(z+c)%10=4 at e2
    have zlarge : 10≤z := by
      by_cases h : 10≤z
      · exact h
      · have hz9 : z=9 := by omega
        have hc1 : c=1 := by omega
        rw [hz9,hc1] at e2
        omega
    have zm : z%10=z-10 := by omega
    have zcm : (z+c)%10=z+c-10 := by omega
    rw [zm,zcm] at e2
    exact Or.inr ⟨rfl,rfl,pair.1,by omega,by omega⟩

private theorem phase32_two_six_inverse (q c A : Nat)
    (hq : q≤9) (hc : c≤1) (hA : A=3 ∨ A=7)
    (he : partialEdgeB 32 [18,1,q] [10,A] c=true) :
    (A=3 ∧ q=2) ∨ (A=7 ∧ q=6) := by
  have out := moving_output 32 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change q%10+(1+(q+c)/10)%10=A at e1
  have qsmall : q<10 := by omega
  have kbound : (q+c)/10≤1 := by omega
  have highsmall : 1+(q+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt qsmall,Nat.mod_eq_of_lt highsmall] at e1
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases hA with h3 | h7
  · exact Or.inl ⟨h3,by rcases bits with bit | bit <;> omega⟩
  · exact Or.inr ⟨h7,by rcases bits with bit | bit <;> omega⟩


private theorem phase31_two_six_inverse (z c Q : Nat)
    (hz : z≤18) (hc : c≤1) (hQ : Q=2 ∨ Q=6)
    (he : partialEdgeB 31 [8,10,z] [18,1,Q] c=true) :
    (Q=2 ∧ z=10 ∧ c=1) ∨ (Q=6 ∧ z=12 ∧ c=1) := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 0+(10+(z+c)/10)%10=1 at e1
  change (z+1)%10+(z+c)%10=Q at e2
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  have high : (z+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e1
    · exact bit
  have znotnine : z≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at e2
    rcases hQ with h2 | h6 <;> omega
  have zlarge : 10≤z := by omega
  have low : (z+1)%10=z-9 := by omega
  have highdigit : (z+c)%10=z+c-10 := by omega
  rw [low,highdigit] at e2
  have linear : Q+19=2*z+c := by omega
  rcases hQ with h2 | h6
  · exact Or.inl ⟨h2,by omega,by omega⟩
  · exact Or.inr ⟨h6,by omega,by omega⟩


/-- The actual residual36 history has two correlated SAME31/32/33
first-three histories. The actual depth3 carries are retained. -/
theorem caps_phase36_seventeen_three_one_fifteen_middle_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h36 : (rows.getD (b+36) []).take 5=[13,17,3,1,15]) :
    ((rows.getD (b+31) []).take 3=[8,10,10] ∧
      highCarry (b+31) (rows.getD (b+31) []) 3=1 ∧
      (rows.getD (b+32) []).take 3=[18,1,2] ∧
      (rows.getD (b+33) []).take 3=[10,3,2] ∧
      highCarry (b+33) (rows.getD (b+33) []) 3=0) ∨
    ((rows.getD (b+31) []).take 3=[8,10,12] ∧
      highCarry (b+31) (rows.getD (b+31) []) 3=1 ∧
      (rows.getD (b+32) []).take 3=[18,1,6] ∧
      (rows.getD (b+33) []).take 3=[10,7,12] ∧
      highCarry (b+33) (rows.getD (b+33) []) 3=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change ((Q 31).take 3=[8,10,10] ∧ c 31 3=1 ∧
      (Q 32).take 3=[18,1,2] ∧ (Q 33).take 3=[10,3,2] ∧ c 33 3=0) ∨
    ((Q 31).take 3=[8,10,12] ∧ c 31 3=1 ∧
      (Q 32).take 3=[18,1,6] ∧ (Q 33).take 3=[10,7,12] ∧ c 33 3=0)
  have earlier :=
    Terminal36SeventeenThreeOneFifteenEarlier.caps_phase36_seventeen_three_one_fifteen_earlier_history
      width rows hc b hb h36
  have p34 : (Q 34).take 3=[1,7,4] ∨ (Q 34).take 3=[1,16,4] := by
    rcases earlier.2.2 with h | h | h | h | h
    · exact Or.inl (by simpa [List.take_take] using congrArg (List.take 3) h)
    · exact Or.inl (by simpa [List.take_take] using congrArg (List.take 3) h)
    · exact Or.inl (by simpa [List.take_take] using congrArg (List.take 3) h)
    · exact Or.inr (by simpa [List.take_take] using congrArg (List.take 3) h)
    · exact Or.inr (by simpa [List.take_take] using congrArg (List.take 3) h)
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw2 : 2≤width := by omega
  have hlen (s : Nat) (hs : s≤34) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 31≤s) (hs1 : s≤34) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+31)).getD (cut (b+31)%20) 0=8 ∧
      (leftRow (b+32)).getD (cut (b+32)%20) 0=18 ∧
      (leftRow (b+33)).getD (cut (b+33)%20) 0=10 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head31 := (hhead 31 (by decide) (by decide)).trans ports.1
  have head32 := (hhead 32 (by decide) (by decide)).trans ports.2.1
  have head33 := (hhead 33 (by decide) (by decide)).trans ports.2.2
  have firstThree (s : Nat) (hs : s≤34) :
      (Q s).take 3=[a s 0,a s 1,a s 2] := by
    have hh := three_prefix (Q s) (by have := hlen s hs; omega)
    change (Q s).take 3=[a s 0,a s 1,a s 2] at hh
    exact hh
  have p33raw : (Q 33).take 3=[10,a 33 1,a 33 2] := by
    simpa only [head33] using firstThree 33 (by decide)
  have e33 := caps_window_partial_edge width rows hc b hb
    33 (by decide) 3 (by decide) hw3
  change partialEdgeB 33 ((Q 33).take 3) ((Q 34).take 3) (c 33 3)=true at e33
  rw [p33raw] at e33
  have data33 :
      (a 33 1=3 ∧ a 33 2=2 ∧ c 33 3=0) ∨
      (a 33 1=7 ∧ a 33 2=12 ∧ c 33 3=0) := by
    rcases p34 with h7 | h16
    · rw [h7] at e33
      have g := partial_bounds 33 _ _ _ e33
      have inverse := phase33_seven_inverse (a 33 1) (a 33 2) (c 33 3) 4
        (g.1 _ (by simp)) (g.1 _ (by simp)) g.2 (Or.inl rfl) e33
      have ztwo : a 33 2=2 := by
        rcases inverse.2 with h | h
        · exact h.2
        · omega
      have last := congrArg (fun P : List Nat => P.getD 2 0)
        (stationary_output 33 _ _ _ (by decide) e33)
      change (a 33 2+(a 33 1+1)/10)%10+(a 33 2+c 33 3)%10=4 at last
      rw [inverse.1,ztwo] at last
      change 2+(2+c 33 3)%10=4 at last
      have small : 2+c 33 3<10 := by omega
      rw [Nat.mod_eq_of_lt small] at last
      exact Or.inl ⟨inverse.1,ztwo,by omega⟩
    · rw [h16] at e33
      have g := partial_bounds 33 _ _ _ e33
      have inverse := phase33_two_headers (a 33 1) (a 33 2) (c 33 3) 16 4
        (g.1 _ (by simp)) (g.1 _ (by simp)) g.2 (Or.inr ⟨rfl,rfl⟩) e33
      rcases inverse with impossible | good
      · omega
      · exact Or.inr ⟨good.2.2.1,good.2.2.2.1,good.2.2.2.2⟩
  have second32 := Terminal32SecondOne.caps_phase32_second_eq_one width rows hc b hb
  change a 32 1=1 at second32
  have third32bound := Terminal32ThirdNineBound.caps_phase32_third_le_nine width rows hc b hb
  change a 32 2≤9 at third32bound
  have p32raw : (Q 32).take 3=[18,1,a 32 2] := by
    simpa only [head32,second32] using firstThree 32 (by decide)
  have p33two : (Q 33).take 2=[10,a 33 1] := by
    have hh := two_prefix (Q 33) (by have := hlen 33 (by decide); omega)
    change (Q 33).take 2=[a 33 0,a 33 1] at hh
    simpa only [head33] using hh
  have e32 := caps_window_partial_edge width rows hc b hb
    32 (by decide) 3 (by decide) hw3
  change partialEdgeB 32 ((Q 32).take 3) ((Q 33).take 2) (c 32 3)=true at e32
  rw [p32raw,p33two] at e32
  have g32 := partial_bounds 32 _ _ _ e32
  have third32domain := phase32_two_six_inverse (a 32 2) (c 32 3) (a 33 1)
    third32bound g32.2 (by
      rcases data33 with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1) e32
  have p32two : (Q 32).take 2=[18,1] := by
    have hh := two_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 2=[a 32 0,a 32 1] at hh
    simpa only [head32,second32] using hh
  have p31two : (Q 31).take 2=[8,a 31 1] := by
    have hh := two_prefix (Q 31) (by have := hlen 31 (by decide); omega)
    change (Q 31).take 2=[a 31 0,a 31 1] at hh
    simpa only [head31] using hh
  have e31two := caps_window_partial_edge width rows hc b hb
    31 (by decide) 2 (by decide) hw2
  change partialEdgeB 31 ((Q 31).take 2) ((Q 32).take 2) (c 31 2)=true at e31two
  rw [p31two,p32two] at e31two
  have g31two := partial_bounds 31 _ _ _ e31two
  have second31 := phase31_one_inverse (a 31 1) (c 31 2)
    (g31two.1 _ (by simp)) g31two.2 e31two
  have p31raw : (Q 31).take 3=[8,10,a 31 2] := by
    simpa only [head31,second31.1] using firstThree 31 (by decide)
  have e31three := caps_window_partial_edge width rows hc b hb
    31 (by decide) 3 (by decide) hw3
  change partialEdgeB 31 ((Q 31).take 3) ((Q 32).take 3) (c 31 3)=true at e31three
  rw [p31raw,p32raw] at e31three
  have g31three := partial_bounds 31 _ _ _ e31three
  have data31 := phase31_two_six_inverse (a 31 2) (c 31 3) (a 32 2)
    (g31three.1 _ (by simp)) g31three.2 (by
      rcases third32domain with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2) e31three
  rcases data31 with hLeft | hRight
  · have header : a 33 1=3 := by
      rcases third32domain with h | h
      · exact h.1
      · omega
    have tail : a 33 2=2 ∧ c 33 3=0 := by
      rcases data33 with h | h
      · exact h.2
      · omega
    exact Or.inl ⟨by simpa only [hLeft.2.1] using p31raw,
      hLeft.2.2,by simpa only [hLeft.1] using p32raw,
      by simpa only [header,tail.1] using p33raw,tail.2⟩
  · have header : a 33 1=7 := by
      rcases third32domain with h | h
      · omega
      · exact h.1
    have tail : a 33 2=12 ∧ c 33 3=0 := by
      rcases data33 with h | h
      · omega
      · exact h.2
    exact Or.inr ⟨by simpa only [hRight.2.1] using p31raw,
      hRight.2.2,by simpa only [hRight.1] using p32raw,
      by simpa only [header,tail.1] using p33raw,tail.2⟩

#print axioms caps_phase36_seventeen_three_one_fifteen_middle_history
end W20ScalarT240.Terminal36SeventeenThreeOneFifteenMiddleHistory
