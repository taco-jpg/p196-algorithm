import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFive

/-! Original head45=9 implies second43=12, second44=6 and actual H43(2)=1.
Only accepted foundations are imported. SOURCE ONLY; compilation/replay pending. -/
namespace W20ScalarT240.Head45EarlierSeconds
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t ≠ 1) (he : partialEdgeB t Q Z c = true) :
    partialRaw t Q c = Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t = 1) (he : partialEdgeB t Q Z c = true) :
    (partialRaw t Q c).drop 1 = Z := by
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

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  rw [take_succ_getD Q 1 (by omega),take_succ_getD Q 0 (by omega)] <;> rfl

private theorem phase42_second_bound (a c : Nat) (dst : List Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a] dst c=true) :
    dst.getD 1 0≤14 := by
  have hout := stationary_output 42 [4,a] dst c (by decide) he
  rw [←hout]
  change a%10+(4+(a+c)/10)%10≤14
  have hbit : (a+c)/10≤1 := by omega
  have hlo : a%10<10 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (show 4+(a+c)/10<10 by omega)]
  omega

private theorem phase44_second_choices (y c : Nat)
    (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,y] [9] c=true) :
    y=6 ∨ y=15 := by
  have hout := moving_output 44 [3,y] [9] c (by decide) he
  have h := congrArg (fun A : List Nat => A.getD 0 0) hout
  change y%10+(3+(y+c)/10)%10=9 at h
  have hbit : (y+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 3+(y+c)/10<10 by omega)] at h
  have hnonnegative : 0≤(y+c)/10 := Nat.zero_le _
  have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  rcases bits with hz | ho
  · rw [hz] at h
    have hy10 : y<10 := by omega
    rw [Nat.mod_eq_of_lt hy10] at h
    exact Or.inl (by omega)
  · rw [ho] at h
    have hy10 : 10≤y := by
      by_cases hsmall : y<10
      · rw [Nat.mod_eq_of_lt hsmall] at h
        omega
      · omega
    have hquot : y/10=1 := by omega
    have hrem : y%10+10=y := by omega
    exact Or.inr (by omega)

private theorem phase43_second_predecessor (a c y : Nat)
    (ha : a≤14) (hc : c≤1) (hy : y=6 ∨ y=15)
    (he : partialEdgeB 43 [11,a] [3,y] c=true) :
    a=12 ∧ c=1 ∧ y=6 := by
  have hout := stationary_output 43 [11,a] [3,y] c (by decide) he
  have h0 := congrArg (fun A : List Nat => A.getD 0 0) hout
  have h1 := congrArg (fun A : List Nat => A.getD 1 0) hout
  change 1+(11+(a+c)/10)%10=3 at h0
  change (a+1)%10+(a+c)%10=y at h1
  have hbit : (a+c)/10≤1 := by omega
  have hone : (a+c)/10=1 := by omega
  rcases hy with rfl | rfl
  · exact ⟨by omega,by omega,rfl⟩
  · omega

/-- The exceptional head9 branch forces exact earlier second cells and
the actual omitted-suffix carry at43. The three original laps are independent. -/
theorem caps_head45_nine_forces_earlier_seconds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h45 : (rows.getD (b+45) []).getD 0 0=9) :
    (rows.getD (b+43) []).getD 1 0=12 ∧
    (rows.getD (b+44) []).getD 1 0=6 ∧
    highCarry (b+43) (rows.getD (b+43) []) 2=1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s : Nat) := highCarry (b+s) (Q s) 2
  have hw5 := caps_width_five width rows hc
  have hlen (s : Nat) (hs : s≤45) : 2≤(Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length=width at hl
    omega
  have hhead (s : Nat) (hs0 : 42≤s) (hs1 : s≤44) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+42)).getD (cut (b+42)%20) 0=4 ∧
      (leftRow (b+43)).getD (cut (b+43)%20) 0=11 ∧
      (leftRow (b+44)).getD (cut (b+44)%20) 0=3 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have h42 : a 42 0=4 := (hhead 42 (by decide) (by decide)).trans ports.1
  have h43 : a 43 0=11 := (hhead 43 (by decide) (by decide)).trans ports.2.1
  have h44 : a 44 0=3 := (hhead 44 (by decide) (by decide)).trans ports.2.2
  have p42 : (Q 42).take 2=[4,a 42 1] := by
    have hp := two_prefix (Q 42) (hlen 42 (by decide))
    change (Q 42).take 2=[a 42 0,a 42 1] at hp
    rw [h42] at hp
    exact hp
  have p43 : (Q 43).take 2=[11,a 43 1] := by
    have hp := two_prefix (Q 43) (hlen 43 (by decide))
    change (Q 43).take 2=[a 43 0,a 43 1] at hp
    rw [h43] at hp
    exact hp
  have p44 : (Q 44).take 2=[3,a 44 1] := by
    have hp := two_prefix (Q 44) (hlen 44 (by decide))
    change (Q 44).take 2=[a 44 0,a 44 1] at hp
    rw [h44] at hp
    exact hp
  have p45 : (Q 45).take 1=[9] := by
    have hp := take_succ_getD (Q 45) 0 (by have := hlen 45 (by decide); omega)
    change (Q 45).getD 0 0=9 at h45
    simpa only [List.take_zero,List.nil_append,h45] using hp
  have e42 := caps_window_partial_edge width rows hc b hb
    42 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 42 ((Q 42).take 2) ((Q 43).take 2) (c 42)=true at e42
  rw [p42,p43] at e42
  have b42 := partial_bounds 42 _ _ _ e42
  have bound43 : a 43 1≤14 := by
    have h := phase42_second_bound (a 42 1) (c 42) [11,a 43 1]
      (b42.1 _ (by simp)) b42.2 e42
    exact h
  have e44 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 44 ((Q 44).take 2) ((Q 45).take 1) (c 44)=true at e44
  rw [p44,p45] at e44
  have b44 := partial_bounds 44 _ _ _ e44
  have choices44 := phase44_second_choices (a 44 1) (c 44)
    (b44.1 _ (by simp)) b44.2 e44
  have e43 := caps_window_partial_edge width rows hc b hb
    43 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 43 ((Q 43).take 2) ((Q 44).take 2) (c 43)=true at e43
  rw [p43,p44] at e43
  have b43 := partial_bounds 43 _ _ _ e43
  have h := phase43_second_predecessor (a 43 1) (c 43) (a 44 1)
    bound43 b43.2 choices44 e43
  exact ⟨h.1,h.2.2,h.2.1⟩

#print axioms caps_head45_nine_forces_earlier_seconds
end W20ScalarT240.Head45EarlierSeconds
