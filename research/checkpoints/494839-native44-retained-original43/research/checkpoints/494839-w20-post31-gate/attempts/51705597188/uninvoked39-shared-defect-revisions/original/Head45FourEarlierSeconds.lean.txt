import P196.W20ScalarT240.Terminal40ZeroThird
import P196.W20ScalarT240.StationaryNineTail
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFive

/-! Generic original head4 restriction using the SAME40..44 rows. Physical/list adapters are credited to Head45EarlierSeconds1b1f and Terminal40ZeroThird86137. SOURCE ONLY: all new proof obligations require canonical verification. -/
namespace W20ScalarT240.Head45FourEarlierSeconds
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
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
  omega

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j<Q.length) :
    Q.getD j 0=Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j<Q.length) :
    highCarry t Q j=(Q.getD j 0+highCarry t Q (j+1))/10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj,List.reverse_cons,norm_append_eq,getD_at Q j hj]
  rfl

private theorem phase44_second_choices (y c : Nat)
    (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,y] [4] c=true) :
    y=1 ∨ y=10 := by
  have hout := moving_output 44 [3,y] [4] c (by decide) he
  have h := congrArg (fun A : List Nat => A.getD 0 0) hout
  change y%10+(3+(y+c)/10)%10=4 at h
  have hbit : (y+c)/10≤1 := by omega
  omega

private theorem phase43_second_predecessor (a c y : Nat)
    (ha : a≤14) (hc : c≤1) (hy : y=1 ∨ y=10)
    (he : partialEdgeB 43 [11,a] [3,y] c=true) :
    (a=10 ∧ c=0 ∧ y=1) ∨ (a=14 ∧ c=1 ∧ y=10) := by
  have hout := stationary_output 43 [11,a] [3,y] c (by decide) he
  have h0 := congrArg (fun A : List Nat => A.getD 0 0) hout
  have h1 := congrArg (fun A : List Nat => A.getD 1 0) hout
  change 1+(11+(a+c)/10)%10=3 at h0
  change (a+1)%10+(a+c)%10=y at h1
  have hbit : (a+c)/10≤1 := by omega
  have hone : (a+c)/10=1 := by omega
  rcases hy with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem caps_head45_four_alternatives
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h45 : (rows.getD (b+45) []).getD 0 0=4) :
    ((rows.getD (b+43) []).getD 1 0=10 ∧
      (rows.getD (b+44) []).getD 1 0=1 ∧
      highCarry (b+43) (rows.getD (b+43) []) 2=0) ∨
    ((rows.getD (b+43) []).getD 1 0=14 ∧
      (rows.getD (b+44) []).getD 1 0=10 ∧
      highCarry (b+43) (rows.getD (b+43) []) 2=1) := by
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
  have p45 : (Q 45).take 1=[4] := by
    have hp := take_succ_getD (Q 45) 0 (by have := hlen 45 (by decide); omega)
    change (Q 45).getD 0 0=4 at h45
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
  rcases h with h | h
  · exact Or.inl ⟨h.1,h.2.2,h.2.1⟩
  · exact Or.inr ⟨h.1,h.2.2,h.2.1⟩

private theorem phase42_fourteen_second (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a] [11,14] c=true) :
    a=9 ∧ c=1 := by
  have h := congrArg (fun P : List Nat => P.getD 1 0)
    (stationary_output 42 [4,a] [11,14] c (by decide) he)
  change a%10+(4+(a+c)/10)%10=14 at h
  have hbit : (a+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 4+(a+c)/10<10 by omega)] at h
  have ha9 : a=9 := by omega
  exact ⟨ha9,by omega⟩

private theorem phase41_nine_second (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 41 [2,a] [4,9] c=true) :
    a=4 ∧ c=1 := by
  have hout := stationary_output 41 [2,a] [4,9] c (by decide) he
  have h0 := congrArg (fun P : List Nat => P.getD 0 0) hout
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  change 2+(2+(a+c)/10)%10=4 at h0
  change a%10+(a+c)%10=9 at h1
  have hbit : (a+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 2+(a+c)/10<10 by omega)] at h0
  have hsmall : a+c<10 := by omega
  rw [Nat.mod_eq_of_lt (show a<10 by omega),Nat.mod_eq_of_lt hsmall] at h1
  exact ⟨by omega,by omega⟩

private theorem phase40_second_four (a z c : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,a,z] [2,4] c=true) :
    a=0 ∧ (z=4 ∨ z=13) := by
  have hout := moving_output 40 [2,a,z] [2,4] c (by decide) he
  have h0 := congrArg (fun P : List Nat => P.getD 0 0) hout
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  change a%10+(2+(a+(z+c)/10)/10)%10=2 at h0
  change (z+a/10)%10+(a+(z+c)/10)%10=4 at h1
  have h2 : (z+c)/10≤1 := by omega
  have h1bit : (a+(z+c)/10)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 2+(a+(z+c)/10)/10<10 by omega)] at h0
  have h10 : (a+(z+c)/10)/10=0 := by omega
  have ha9 : a<10 := by omega
  rw [Nat.mod_eq_of_lt ha9] at h0
  have ha0 : a=0 := by omega
  rw [ha0] at h1
  change z%10+((z+c)/10)%10=4 at h1
  rw [Nat.mod_eq_of_lt (show (z+c)/10<10 by omega)] at h1
  exact ⟨ha0,by omega⟩

private theorem phase40_third_bound (d c target : Nat)
    (hd : d≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,4,d] [2,4,target] c=true) :
    target≤14 := by
  have h := congrArg (fun P : List Nat => P.getD 2 0)
    (moving_output 40 [2,0,4,d] [2,4,target] c (by decide) he)
  change d%10+(4+(d+c)/10)%10=target at h
  have hbit : (d+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 4+(d+c)/10<10 by omega)] at h
  have hl : d%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem phase41_third_bound (z c target : Nat)
    (hz : z≤14) (hc : c≤1) (hhigh : (z+c)/10=1)
    (he : partialEdgeB 41 [2,4,z] [4,9,target] c=true) :
    target≤9 := by
  have h := congrArg (fun P : List Nat => P.getD 2 0)
    (stationary_output 41 [2,4,z] [4,9,target] c (by decide) he)
  change z%10+(z+c)%10=target at h
  by_cases hz9 : z=9
  · have hc1 : c=1 := by omega
    rw [hz9,hc1] at h
    change 9=target at h
    omega
  · have hz10 : 10≤z := by omega
    have hzq : z/10=1 := by omega
    omega

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  have hh := hc
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem caps_second43_fourteen_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (ha43 : (rows.getD (b+43) []).getD 1 0=14)
    (hh43 : highCarry (b+43) (rows.getD (b+43) []) 2=1) : False := by
  let Q (j : Nat) := rows.getD (b+j) []
  let a (j : Nat) := (Q j).getD 1 0
  let z (j : Nat) := (Q j).getD 2 0
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  change a 43=14 at ha43
  change c 43 2=1 at hh43
  have hw5 := caps_width_five width rows hc
  have hw2 : 2≤width := by omega
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have hlen (j : Nat) (hj : j≤44) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have hhead (j : Nat) (hj0 : 40≤j) (hj1 : j≤43) :
      (Q j).getD 0 0=(leftRow (b+j)).getD (cut (b+j)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+j)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+40)).getD (cut (b+40)%20) 0=2 ∧
      (leftRow (b+41)).getD (cut (b+41)%20) 0=2 ∧
      (leftRow (b+42)).getD (cut (b+42)%20) 0=4 ∧
      (leftRow (b+43)).getD (cut (b+43)%20) 0=11 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have h40 := (hhead 40 (by decide) (by decide)).trans ports.1
  have h41 := (hhead 41 (by decide) (by decide)).trans ports.2.1
  have h42 := (hhead 42 (by decide) (by decide)).trans ports.2.2.1
  have h43 := (hhead 43 (by decide) (by decide)).trans ports.2.2.2
  have p2 (j h : Nat) (hj : j≤44) (hh : (Q j).getD 0 0=h) :
      (Q j).take 2=[h,a j] := by
    have hp := two_prefix (Q j) (by have := hlen j hj; omega)
    change (Q j).take 2=[(Q j).getD 0 0,a j] at hp
    rw [hh] at hp
    exact hp
  have p3 (j h : Nat) (hj : j≤44) (hh : (Q j).getD 0 0=h) :
      (Q j).take 3=[h,a j,z j] := by
    have hp := three_prefix (Q j) (by have := hlen j hj; omega)
    change (Q j).take 3=[(Q j).getD 0 0,a j,z j] at hp
    rw [hh] at hp
    exact hp

  have e42two := caps_window_partial_edge width rows hc b hb
    42 (by decide) 2 (by decide) hw2
  change partialEdgeB 42 ((Q 42).take 2) ((Q 43).take 2) (c 42 2)=true at e42two
  rw [p2 42 4 (by decide) h42,p2 43 11 (by decide) h43,ha43] at e42two
  have g42two := partial_bounds 42 _ _ _ e42two
  obtain ⟨ha429,hc422⟩ := phase42_fourteen_second (a 42) (c 42 2)
    (g42two.1 _ (by simp)) g42two.2 e42two
  have e41two := caps_window_partial_edge width rows hc b hb
    41 (by decide) 2 (by decide) hw2
  change partialEdgeB 41 ((Q 41).take 2) ((Q 42).take 2) (c 41 2)=true at e41two
  rw [p2 41 2 (by decide) h41,p2 42 4 (by decide) h42,ha429] at e41two
  have g41two := partial_bounds 41 _ _ _ e41two
  obtain ⟨ha414,hc412⟩ := phase41_nine_second (a 41) (c 41 2)
    (g41two.1 _ (by simp)) g41two.2 e41two
  have e40three := caps_window_partial_edge width rows hc b hb
    40 (by decide) 3 (by decide) hw3
  change partialEdgeB 40 ((Q 40).take 3) ((Q 41).take 2) (c 40 3)=true at e40three
  rw [p3 40 2 (by decide) h40,p2 41 2 (by decide) h41,ha414] at e40three
  have g40three := partial_bounds 40 _ _ _ e40three
  obtain ⟨ha400,hz40cases⟩ := phase40_second_four (a 40) (z 40) (c 40 3)
    (g40three.1 _ (by simp)) (g40three.1 _ (by simp)) g40three.2 e40three
  have small40 := Terminal40ZeroThird.caps_phase40_second_zero_third_le_seven
    width rows hc b hb ha400
  change z 40≤7 at small40
  have hz404 : z 40=4 := by omega

  let d40 := (Q 40).getD 3 0
  have p40four : (Q 40).take 4=[2,0,4,d40] := by
    rw [take_succ_getD (Q 40) 3 (by have := hlen 40 (by decide); omega),
      p3 40 2 (by decide) h40,ha400,hz404] <;> rfl
  have p41three : (Q 41).take 3=[2,4,z 41] := by
    simpa only [ha414] using p3 41 2 (by decide) h41
  have p42three : (Q 42).take 3=[4,9,z 42] := by
    simpa only [ha429] using p3 42 4 (by decide) h42
  have p43three : (Q 43).take 3=[11,14,z 43] := by
    simpa only [ha43] using p3 43 11 (by decide) h43
  have e40four := caps_window_partial_edge width rows hc b hb
    40 (by decide) 4 (by decide) hw4
  change partialEdgeB 40 ((Q 40).take 4) ((Q 41).take 3) (c 40 4)=true at e40four
  rw [p40four,p41three] at e40four
  have g40four := partial_bounds 40 _ _ _ e40four
  have small41 := phase40_third_bound d40 (c 40 4) (z 41)
    (g40four.1 _ (by simp)) g40four.2 e40four
  have e41three := caps_window_partial_edge width rows hc b hb
    41 (by decide) 3 (by decide) hw3
  change partialEdgeB 41 ((Q 41).take 3) ((Q 42).take 3) (c 41 3)=true at e41three
  rw [p41three,p42three] at e41three
  have g41three := partial_bounds 41 _ _ _ e41three
  have step41 := high_carry_step (b+41) (Q 41) 2
    (by have := hlen 41 (by decide); omega)
  change c 41 2=(z 41+c 41 3)/10 at step41
  rw [hc412] at step41
  have small42 := phase41_third_bound (z 41) (c 41 3) (z 42)
    small41 g41three.2 step41.symm e41three
  have e42three := caps_window_partial_edge width rows hc b hb
    42 (by decide) 3 (by decide) hw3
  change partialEdgeB 42 ((Q 42).take 3) ((Q 43).take 3) (c 42 3)=true at e42three
  rw [p42three,p43three] at e42three
  have g42three := partial_bounds 42 _ _ _ e42three
  have step42 := high_carry_step (b+42) (Q 42) 2
    (by have := hlen 42 (by decide); omega)
  change c 42 2=(z 42+c 42 3)/10 at step42
  rw [hc422] at step42
  have hz429 : z 42=9 := by have := g42three.2; omega
  have hc423 : c 42 3=1 := by have := g42three.2; omega

  rw [hz429,hc423] at e42three
  have out42 := stationary_output 42 [4,9,9] [11,14,z 43] 1 (by decide) e42three
  have third43 := congrArg (fun P : List Nat => P.getD 2 0) out42
  change 9=z 43 at third43
  have hz439 : z 43=9 := third43.symm
  have e43three := caps_window_partial_edge width rows hc b hb
    43 (by decide) 3 (by decide) hw3
  change partialEdgeB 43 ((Q 43).take 3) ((Q 44).take 3) (c 43 3)=true at e43three
  have g43three := partial_bounds 43 _ _ _ e43three
  have step43 := high_carry_step (b+43) (Q 43) 2
    (by have := hlen 43 (by decide); omega)
  change c 43 2=(z 43+c 43 3)/10 at step43
  rw [hh43,hz439] at step43
  have hc433 : c 43 3=1 := by have := g43three.2; omega
  have exact42 : (Q 42).take 3=[4,9,9] := by
    simpa only [hz429] using p42three
  have ports42 : clock (b+42)=1 ∧ advance (b+42)=0 ∧
      leftLow (b+42) (cut (b+42))=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low42 : lowCarry (b+42) (Q 42) 3=0 := by
    unfold lowCarry
    rw [exact42,ports42.2.2] <;> rfl
  have full := caps_edge_at width rows hc (b+42) (by omega)
  have hindex : (b+42+1)%240=b+43 := by omega
  rw [hindex] at full
  change edgeB width (b+42) (Q 42) (Q 43)=true at full
  exact StationaryNineTail.stationary_nine_tail_dual_impossible
    width (b+42) (b+43) (Q 42) (Q 43) 3 full ports42.1 ports42.2.1
    (by decide) hw3 hz429 low42 hc423 hc433

/-- On the original physical rows, head45=4 forces the smaller second-cell branch. -/
theorem caps_head45_four_earlier_seconds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h45 : (rows.getD (b+45) []).getD 0 0=4) :
    (rows.getD (b+43) []).getD 1 0=10 ∧
    (rows.getD (b+44) []).getD 1 0=1 ∧
    highCarry (b+43) (rows.getD (b+43) []) 2=0 := by
  rcases caps_head45_four_alternatives width rows hc b hb h45 with hgood | hbad
  · exact hgood
  · exact False.elim
      (caps_second43_fourteen_high_excluded width rows hc b hb hbad.1 hbad.2.2)

#print axioms caps_head45_four_earlier_seconds
end W20ScalarT240.Head45FourEarlierSeconds
