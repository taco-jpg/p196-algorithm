import P196.W20ScalarT240.Terminal48B14Back
import P196.W20ScalarT240.StationaryNineTail
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.PrefixWindowCaps

/-!
The B2 original43 prefix and actual H43(5)=1 retain one exact same-row
sixth-cell history. The alternative43 sixth17/H6=1 forces a forbidden
stationary dual nine tail on its SAME original42 predecessor.
Private coordinate/list/carry helpers are credited copies from
Terminal43SixCut and Terminal43B1Sixth; no prefix census or induction repeats.
SOURCE ONLY: compilation, official replay and axiom audit pending.
Separate from frozen23/later31 and checkpoint22.
-/
namespace W20ScalarT240.Terminal43B2Sixth
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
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

private theorem coordinates42 (a b d e c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,b,d,e] dst c=true) :
    dst.getD 1 0=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 ∧
    dst.getD 4 0=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 := by
  have h := stationary_output 42 [4,a,b,d,e] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase42_b2_fifth_family (a b d e c : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (he : e≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e] [11,12,14,10,11] c=true) :
    e=7 ∨ e=16 := by
  have h4 : (e+c)/10≤1 := by omega
  have h3 : (d+(e+c)/10)/10≤1 := by omega
  have h2 : (b+(d+(e+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(b+(d+(e+c)/10)/10)/10)/10≤1 := by omega
  have hb4 : (e+c)/10=0 ∨ (e+c)/10=1 := by omega
  have hb3 : (d+(e+c)/10)/10=0 ∨ (d+(e+c)/10)/10=1 := by omega
  have hb2 : (b+(d+(e+c)/10)/10)/10=0 ∨
      (b+(d+(e+c)/10)/10)/10=1 := by omega
  have hb1 : (a+(b+(d+(e+c)/10)/10)/10)/10=0 ∨
      (a+(b+(d+(e+c)/10)/10)/10)/10=1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates42 a b d e c [11,12,14,10,11] hedge
  change 12=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 at e1
  change 14=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 at e2
  change 10=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 at e3
  change 11=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 at e4
  have ha' : a=8 ∨ a=17 := by
    rcases hb2 with hn | hn <;> rcases hb1 with hm | hm <;> rw [hm] at e1
    all_goals rw [hn] at hm
    all_goals omega
  have hb' : b=6 ∨ b=15 := by
    rcases ha' with rfl | rfl <;> rcases hb3 with hn | hn <;>
      rcases hb2 with hm | hm <;> simp [hm] at e2
    all_goals rw [hn] at hm
    all_goals omega
  have hd' : d=4 ∨ d=13 := by
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases hb4 with hn | hn <;> rcases hb3 with hm | hm <;> simp [hm] at e3
    all_goals rw [hn] at hm
    all_goals omega
  have hlo2 : a/10≤1 := by omega
  have hlo3 : (b+a/10)/10≤1 := by omega
  rcases hd' with rfl | rfl
  · have hlo4 : (4+(b+a/10)/10)/10=0 := by omega
    rw [hlo4] at e4
    rcases hb4 with hn | hn <;> simp only [hn] at e4 <;> omega
  · have hlo4 : (13+(b+a/10)/10)/10=1 := by omega
    rw [hlo4] at e4
    rcases hb4 with hn | hn <;> simp only [hn] at e4 <;> omega

private theorem phase42_b2_sixth_upper
    (a b d e v c : Nat) (dst : List Nat)
    (he : e=7 ∨ e=16) (hv : v≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e,v] dst c=true) :
    dst.getD 5 0≤17 := by
  have h := stationary_output 42 [4,a,b,d,e,v] dst c (by decide) hedge
  have coord : dst.getD 5 0 =
      (v+(e+(d+(b+a/10)/10)/10)/10)%10+(e+(v+c)/10)%10 := by
    rw [←h] <;> rfl
  have hin : (v+c)/10≤1 := by omega
  have high : (e+(v+c)/10)%10≤8 := by
    rcases he with rfl | rfl <;> omega
  have low : (v+(e+(d+(b+a/10)/10)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  omega

private theorem phase42_seventeen_forces_nine
    (a b d e v c : Nat) (dst : List Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18)
    (he : e=7 ∨ e=16) (hv : v≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e,v] dst c=true)
    (ht : dst.getD 5 0=17) : e=7 ∧ v=9 ∧ c=1 := by
  have h := stationary_output 42 [4,a,b,d,e,v] dst c (by decide) hedge
  have coord : dst.getD 5 0 =
      (v+(e+(d+(b+a/10)/10)/10)/10)%10+(e+(v+c)/10)%10 := by
    rw [←h] <;> rfl
  have hlo2 : a/10≤1 := by omega
  have hlo3 : (b+a/10)/10≤1 := by omega
  have hlo4 : (d+(b+a/10)/10)/10≤1 := by omega
  have hin : (v+c)/10≤1 := by omega
  rw [ht] at coord
  rcases he with rfl | rfl
  · have hlo5 : (7+(d+(b+a/10)/10)/10)/10=0 := by omega
    rw [hlo5] at coord
    have hbit : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
    rcases hbit with hn | hn <;> simp only [hn] at coord <;> omega
  · have hlo5 : (16+(d+(b+a/10)/10)/10)/10=1 := by omega
    rw [hlo5] at coord
    have high : (16+(v+c)/10)%10≤7 := by omega
    have low : (v+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

private theorem phase43_b2_prefix (dst : List Nat)
    (he : partialEdgeB 43 [11,12,14,10,11] dst 1=true) :
    dst=[3,6,10,2,4] := by
  have h := stationary_output 43 [11,12,14,10,11] dst 1 (by decide) he
  change [3,6,10,2,4]=dst at h
  exact h.symm

private theorem phase43_b2_sixth (s q : Nat) (dst : List Nat)
    (he : partialEdgeB 43 [11,12,14,10,11,s] dst q=true) :
    dst.getD 5 0=(s+1)%10+(s+q)%10 := by
  have h := stationary_output 43 [11,12,14,10,11,s] dst q (by decide) he
  rw [←h] <;> rfl

private theorem phase44_b2_prefix (dst : List Nat) (c : Nat)
    (hc : c≤1) (he : partialEdgeB 44 [3,6,10,2,4] dst c=true) :
    dst=[9,7,3,6] := by
  have h := moving_output 44 [3,6,10,2,4] dst c (by decide) he
  have hbit : c=0 ∨ c=1 := by omega
  rcases hbit with rfl | rfl
  all_goals
    change [9,7,3,6]=dst at h
    exact h.symm

private theorem phase44_b2_fifth (u d : Nat) (dst : List Nat)
    (he : partialEdgeB 44 [3,6,10,2,4,u] dst d=true) :
    dst.getD 4 0=u%10+(4+(u+d)/10)%10 := by
  have h := moving_output 44 [3,6,10,2,4,u] dst d (by decide) he
  rw [←h] <;> rfl

private theorem phase45_eleven_zero_prefix (dst : List Nat)
    (he : partialEdgeB 45 [9,7,3,6,11] dst 0=true) :
    dst=[9,15,6,13,2] := by
  have h := stationary_output 45 [9,7,3,6,11] dst 0 (by decide) he
  change [9,15,6,13,2]=dst at h
  exact h.symm

private theorem phase45_six_coordinates (v c : Nat) (dst : List Nat)
    (he : partialEdgeB 45 [9,7,3,6,v] dst c=true) :
    dst.getD 3 0=6+(6+(v+c)/10)%10 ∧
      dst.getD 4 0=v%10+(v+c)%10 := by
  have h := stationary_output 45 [9,7,3,6,v] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl⟩

private theorem phase45_fourth_forces_inlet
    (v r t : Nat) (hv : v≤18) (hr : r≤1)
    (ht : t=4 ∨ t=13)
    (he : t=6+(6+(v+r)/10)%10) :
    (v+r)/10=1 := by
  have hbit : (v+r)/10=0 ∨ (v+r)/10=1 := by omega
  rcases hbit with h | h
  · rw [h] at he
    omega
  · exact h

private theorem b2_sixth_equations
    (s q u k d v r : Nat)
    (hs : s≤17) (hu : u≤18) (hv : v≤18)
    (hq : q≤1) (hd : d≤1) (hr : r≤1)
    (hsource : (s+q)/10=1)
    (h43 : u=(s+1)%10+(s+q)%10)
    (h44carry : k=(u+d)/10)
    (h44 : v=u%10+(4+k)%10)
    (h45carry : (v+r)/10=1)
    (hnext : v%10+(v+r)%10=2 ∨ v%10+(v+r)%10=11) :
    (s=13 ∧ q=0 ∧ u=7 ∧ k=0 ∧ v=11 ∧ r=0) ∨
    (s=17 ∧ q=1 ∧ u=16 ∧ k=1 ∧ v=11 ∧ r=0) := by
  have hk : k≤1 := by omega
  have hhigh : (4+k)%10=4+k := Nat.mod_eq_of_lt (by omega)
  rw [hhigh] at h44
  have humod : u%10<10 := Nat.mod_lt _ (by decide)
  have hv14 : v≤14 := by omega
  have hv10 : 10≤v := by
    by_contra hn
    have hv9 : v=9 := by omega
    have hr1 : r=1 := by omega
    rw [hv9,hr1] at hnext
    omega
  have final : v=11 ∧ r=0 := by
    rcases hnext with hn | hn <;> omega
  have hus : (u=7 ∧ k=0) ∨ (u=16 ∧ k=1) := by
    have hbit : k=0 ∨ k=1 := by omega
    rcases hbit with hk0 | hk1
    · rw [hk0] at h44
      have hu9 : u≤9 := by omega
      exact Or.inl ⟨by omega,hk0⟩
    · rw [hk1] at h44
      have hu10 : 10≤u := by
        by_contra hn
        have hu9 : u=9 := by omega
        rw [hu9] at h44
        omega
      exact Or.inr ⟨by omega,hk1⟩
  have hs9 : 9≤s := by omega
  rcases hus with ⟨hu7,hk0⟩ | ⟨hu16,hk1⟩
  · have hs10 : 10≤s := by
      by_contra hn
      have hs9' : s=9 := by omega
      have hq1 : q=1 := by omega
      rw [hs9',hq1] at h43
      omega
    have start : s=13 ∧ q=0 := by omega
    exact Or.inl ⟨start.1,start.2,hu7,hk0,final.1,final.2⟩
  · have hs10 : 10≤s := by
      by_contra hn
      have hs9' : s=9 := by omega
      have hq1 : q=1 := by omega
      rw [hs9',hq1] at h43
      omega
    have start : s=17 ∧ q=1 := by omega
    exact Or.inr ⟨start.1,start.2,hu16,hk1,final.1,final.2⟩

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  have h4 := take_succ_getD Q 3 (by omega)
  have h5 := take_succ_getD Q 4 (by omega)
  rw [h5,h4,h3,h2,h1] <;> rfl

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j<Q.length) :
    Q.getD j 0=Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j<Q.length) :
    highCarry t Q j=(Q.getD j 0+highCarry t Q (j+1))/10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj,List.reverse_cons,norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  have hh := hc
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

/-- One necessary shared B2 sixth history. No realization is asserted. -/
theorem caps_phase43_b2_sixth_restricted
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (hw6 : 6≤width) (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,12,14,10,11])
    (h43one : highCarry (b+43) (rows.getD (b+43) []) 5=1)
    (h46fourth : (rows.getD (b+46) []).getD 3 0=4 ∨
      (rows.getD (b+46) []).getD 3 0=13)
    (h46fifth : (rows.getD (b+46) []).getD 4 0=2 ∨
      (rows.getD (b+46) []).getD 4 0=11) :
    let Q (j : Nat) := rows.getD (b+j) []
    (Q 43).getD 5 0=13 ∧ highCarry (b+43) (Q 43) 6=0 ∧
      (Q 44).take 6=[3,6,10,2,4,7] ∧ highCarry (b+44) (Q 44) 5=0 ∧
      (Q 45).take 5=[9,7,3,6,11] ∧ highCarry (b+45) (Q 45) 5=0 ∧
      (Q 46).take 5=[9,15,6,13,2] := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let a := (Q 42).getD 1 0
  let z := (Q 42).getD 2 0
  let d := (Q 42).getD 3 0
  let e := (Q 42).getD 4 0
  let r := (Q 42).getD 5 0
  let s := (Q 43).getD 5 0
  let u := (Q 44).getD 5 0
  let v := (Q 45).getD 4 0
  change s=13 ∧ c 43 6=0 ∧ (Q 44).take 6=[3,6,10,2,4,7] ∧
    c 44 5=0 ∧ (Q 45).take 5=[9,7,3,6,11] ∧ c 45 5=0 ∧
    (Q 46).take 5=[9,15,6,13,2]
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤46) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  change (Q 43).take 5=[11,12,14,10,11] at h43
  change c 43 5=1 at h43one
  change (Q 46).getD 3 0=4 ∨ (Q 46).getD 3 0=13 at h46fourth
  change (Q 46).getD 4 0=2 ∨ (Q 46).getD 4 0=11 at h46fifth
  have head := caps_head_bulk_except45 width rows hc (b+42) (by omega) (by omega)
  have hp : (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head
  rw [hp] at head
  change (Q 42).getD 0 0=4 at head
  have p42five : (Q 42).take 5=[4,a,z,d,e] := by
    have p := five_prefix (Q 42) (by have := hlen 42 (by decide); omega)
    change (Q 42).take 5=[(Q 42).getD 0 0,a,z,d,e] at p
    rw [head] at p
    exact p
  have edge42five := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) hw5
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42 5)=true
    at edge42five
  rw [p42five,h43] at edge42five
  have g42 := partial_bounds 42 _ _ _ edge42five
  have ha : a≤18 := g42.1 _ (by simp)
  have hz : z≤18 := g42.1 _ (by simp)
  have hd : d≤18 := g42.1 _ (by simp)
  have he : e≤18 := g42.1 _ (by simp)
  have small := phase42_b2_fifth_family a z d e (c 42 5) ha hz hd he g42.2 edge42five
  have p42six : (Q 42).take 6=[4,a,z,d,e,r] := by
    rw [take_succ_getD (Q 42) 5 (by have := hlen 42 (by decide); omega),p42five] <;> rfl
  have edge42six := caps_window_partial_edge width rows hc b hb
    42 (by decide) 6 (by decide) hw6
  change partialEdgeB 42 ((Q 42).take 6) ((Q 43).take 6) (c 42 6)=true
    at edge42six
  rw [p42six] at edge42six
  have g42six := partial_bounds 42 _ _ _ edge42six
  have hr : r≤18 := g42six.1 _ (by simp)
  have hs : s≤17 := by
    have h := phase42_b2_sixth_upper a z d e r (c 42 6)
      ((Q 43).take 6) small hr g42six.2 edge42six
    simpa only [getD_take_lt (Q 43) 6 5 (by decide)] using h
  have edge43five := caps_window_partial_edge width rows hc b hb
    43 (by decide) 5 (by decide) hw5
  change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43 5)=true
    at edge43five
  rw [h43,h43one] at edge43five
  have p44five : (Q 44).take 5=[3,6,10,2,4] :=
    phase43_b2_prefix _ edge43five
  have p43six : (Q 43).take 6=[11,12,14,10,11,s] := by
    rw [take_succ_getD (Q 43) 5 (by have := hlen 43 (by decide); omega),h43] <;> rfl
  have edge43six := caps_window_partial_edge width rows hc b hb
    43 (by decide) 6 (by decide) hw6
  change partialEdgeB 43 ((Q 43).take 6) ((Q 44).take 6) (c 43 6)=true
    at edge43six
  rw [p43six] at edge43six
  have g43six := partial_bounds 43 _ _ _ edge43six
  have output43 : u=(s+1)%10+(s+c 43 6)%10 := by
    have h := phase43_b2_sixth s (c 43 6) ((Q 44).take 6) edge43six
    simpa only [getD_take_lt (Q 44) 6 5 (by decide)] using h
  have step43 := high_carry_step (b+43) (Q 43) 5
    (by have := hlen 43 (by decide); omega)
  change c 43 5=(s+c 43 6)/10 at step43
  rw [h43one] at step43
  have edge44five := caps_window_partial_edge width rows hc b hb
    44 (by decide) 5 (by decide) hw5
  change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) (c 44 5)=true
    at edge44five
  rw [p44five] at edge44five
  have g44five := partial_bounds 44 _ _ _ edge44five
  have p45four : (Q 45).take 4=[9,7,3,6] :=
    phase44_b2_prefix _ (c 44 5) g44five.2 edge44five
  have p44six : (Q 44).take 6=[3,6,10,2,4,u] := by
    rw [take_succ_getD (Q 44) 5 (by have := hlen 44 (by decide); omega),p44five] <;> rfl
  have edge44six := caps_window_partial_edge width rows hc b hb
    44 (by decide) 6 (by decide) hw6
  change partialEdgeB 44 ((Q 44).take 6) ((Q 45).take 5) (c 44 6)=true
    at edge44six
  rw [p44six] at edge44six
  have g44six := partial_bounds 44 _ _ _ edge44six
  have step44 := high_carry_step (b+44) (Q 44) 5
    (by have := hlen 44 (by decide); omega)
  change c 44 5=(u+c 44 6)/10 at step44
  have output44 : v=u%10+(4+c 44 5)%10 := by
    have h := phase44_b2_fifth u (c 44 6) ((Q 45).take 5) edge44six
    rw [getD_take_lt (Q 45) 5 4 (by decide)] at h
    change v=u%10+(4+(u+c 44 6)/10)%10 at h
    rw [←step44] at h
    exact h
  have p45five : (Q 45).take 5=[9,7,3,6,v] := by
    rw [take_succ_getD (Q 45) 4 (by have := hlen 45 (by decide); omega),p45four] <;> rfl
  have edge45five := caps_window_partial_edge width rows hc b hb
    45 (by decide) 5 (by decide) hw5
  change partialEdgeB 45 ((Q 45).take 5) ((Q 46).take 5) (c 45 5)=true
    at edge45five
  rw [p45five] at edge45five
  have g45 := partial_bounds 45 _ _ _ edge45five
  have coords45 := phase45_six_coordinates v (c 45 5) ((Q 46).take 5) edge45five
  have fourth45 : (Q 46).getD 3 0=6+(6+(v+c 45 5)/10)%10 := by
    simpa only [getD_take_lt (Q 46) 5 3 (by decide)] using coords45.1
  have fifth45 : (Q 46).getD 4 0=v%10+(v+c 45 5)%10 := by
    simpa only [getD_take_lt (Q 46) 5 4 (by decide)] using coords45.2
  have inlet45 := phase45_fourth_forces_inlet v (c 45 5) ((Q 46).getD 3 0)
    (g45.1 _ (by simp)) g45.2 h46fourth fourth45
  have nextVals : v%10+(v+c 45 5)%10=2 ∨ v%10+(v+c 45 5)%10=11 := by
    rw [←fifth45]
    exact h46fifth
  have hu : u≤18 := g44six.1 _ (by simp)
  have hv : v≤18 := g45.1 _ (by simp)
  have casesB2 := b2_sixth_equations
    s (c 43 6) u (c 44 5) (c 44 6) v (c 45 5)
    hs hu hv g43six.2 g44six.2 g45.2
    step43.symm output43 step44 output44 inlet45 nextVals
  rcases casesB2 with ⟨hs13,hq0,hu7,hk0,hv11,hr0⟩ |
    ⟨hs17,hq1,hu16,hk1,hv11,hr0⟩
  · have exact44 : (Q 44).take 6=[3,6,10,2,4,7] := by
      simpa only [hu7] using p44six
    have exact45 : (Q 45).take 5=[9,7,3,6,11] := by
      simpa only [hv11] using p45five
    have fixed45 : partialEdgeB 45 [9,7,3,6,11] ((Q 46).take 5) 0=true := by
      simpa only [hv11,hr0] using edge45five
    have exact46 : (Q 46).take 5=[9,15,6,13,2] :=
      phase45_eleven_zero_prefix _ fixed45
    exact ⟨hs13,hq0,exact44,hk0,exact45,hr0,exact46⟩
  · exfalso
    have target17 : ((Q 43).take 6).getD 5 0=17 := by
      simpa only [getD_take_lt (Q 43) 6 5 (by decide)] using hs17
    obtain ⟨he7,hr9,hc421⟩ := phase42_seventeen_forces_nine
      a z d e r (c 42 6) ((Q 43).take 6)
      ha hz hd small hr g42six.2 edge42six target17
    have ports : clock (b+42)=1 ∧ advance (b+42)=0 ∧
        leftLow (b+42) (cut (b+42))=0 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    have low : lowCarry (b+42) (Q 42) 6=0 := by
      unfold lowCarry
      rw [p42six,ports.2.2,he7,hr9]
      change (9+(7+(d+(z+a/10)/10)/10)/10)/10=0
      have hlo2 : a/10≤1 := by omega
      have hlo3 : (z+a/10)/10≤1 := by omega
      have hlo4 : (d+(z+a/10)/10)/10≤1 := by omega
      have hlo5 : (7+(d+(z+a/10)/10)/10)/10=0 := by omega
      rw [hlo5] <;> rfl
    have full := caps_edge_at width rows hc (b+42) (by omega)
    have hindex : (b+42+1)%240=b+43 := by omega
    rw [hindex] at full
    change edgeB width (b+42) (Q 42) (Q 43)=true at full
    exact StationaryNineTail.stationary_nine_tail_dual_impossible
      width (b+42) (b+43) (Q 42) (Q 43) 6 full ports.1 ports.2.1
      (by decide) hw6 hr9 low hc421 hq1

/-- B14 supplies width and actual46 restrictions for the B2 sixth profile. -/
theorem caps_phase48_b_fourteen_b2_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14])
    (h43 : (rows.getD (b+43) []).take 5=[11,12,14,10,11])
    (h43one : highCarry (b+43) (rows.getD (b+43) []) 5=1) :
    let Q (j : Nat) := rows.getD (b+j) []
    (Q 43).getD 5 0=13 ∧ highCarry (b+43) (Q 43) 6=0 ∧
      (Q 44).take 6=[3,6,10,2,4,7] ∧ highCarry (b+44) (Q 44) 5=0 ∧
      (Q 45).take 5=[9,7,3,6,11] ∧ highCarry (b+45) (Q 45) 5=0 ∧
      (Q 46).take 5=[9,15,6,13,2] := by
  obtain ⟨hw6,h47,h47carry,h46second,h46third,h46fourth,h46fifth,h47sixth⟩ :=
    Terminal48B14Back.caps_phase48_b_fourteen_history width rows hc b hb h48
  exact caps_phase43_b2_sixth_restricted width rows hc hw6 b hb
    h43 h43one h46fourth h46fifth

#print axioms caps_phase43_b2_sixth_restricted
#print axioms caps_phase48_b_fourteen_b2_sixth
end W20ScalarT240.Terminal43B2Sixth
