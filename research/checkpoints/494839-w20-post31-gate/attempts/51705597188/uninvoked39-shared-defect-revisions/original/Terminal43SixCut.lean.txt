import P196.W20ScalarT240.Terminal48B14Back
import P196.W20ScalarT240.StationaryNineTail
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.PrefixWindowCaps

/-!
The A3 original43 prefix/H5 case is excluded by the SAME42..46 history.
Original42 bounds the actual43 sixth coefficient by13. Actual43,44,45
equations and the existing actual46 fourth/fifth restrictions force sixth13
and H43(6)=1. The same42 edge then has source sixth9 with L42(6)=0,H42(6)=1,
contradicting the existing stationary dual nine-tail theorem at depth6.

Private physical/list helpers are attributed copies from Terminal43FourCut,
Terminal42FifthBounds, Terminal43NineCut and accepted JointPhysical.
No prefix census or generic nine-tail induction is repeated.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal43SixCut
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

private theorem phase42_six_fifth (a b d e c : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (he : e≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e] [11,12,10,5,6] c=true) :
    e=3 ∨ e=12 := by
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
  obtain ⟨e1,e2,e3,e4⟩ := coordinates42 a b d e c [11,12,10,5,6] hedge
  change 12=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 at e1
  change 10=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 at e2
  change 5=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 at e3
  change 6=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 at e4
  have ha' : a=8 ∨ a=17 := by
    rcases hb2 with hn | hn <;> rcases hb1 with hm | hm <;> rw [hm] at e1
    all_goals rw [hn] at hm
    all_goals omega
  have hb' : b=2 ∨ b=11 := by
    rcases ha' with rfl | rfl <;> rcases hb3 with hn | hn <;>
      rcases hb2 with hm | hm <;> simp [hm] at e2
    all_goals rw [hn] at hm
    all_goals omega
  have hd' : d=3 ∨ d=12 := by
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases hb4 with hn | hn <;> rcases hb3 with hm | hm <;> simp [hm] at e3
    all_goals rw [hn] at hm
    all_goals omega
  have hlo2 : a/10≤1 := by omega
  have hlo3 : (b+a/10)/10≤1 := by omega
  rcases hd' with rfl | rfl
  · have hlo4 : (3+(b+a/10)/10)/10=0 := by omega
    rw [hlo4] at e4
    rcases hb4 with hn | hn <;> simp only [hn] at e4 <;> omega
  · have hlo4 : (12+(b+a/10)/10)/10=1 := by omega
    rw [hlo4] at e4
    rcases hb4 with hn | hn <;> simp only [hn] at e4 <;> omega

private theorem phase42_three_twelve_sixth_bound
    (a b d e v c : Nat) (dst : List Nat)
    (he : e=3 ∨ e=12) (hv : v≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e,v] dst c=true) :
    dst.getD 5 0≤13 := by
  have h := stationary_output 42 [4,a,b,d,e,v] dst c (by decide) hedge
  have coord : dst.getD 5 0 =
      (v+(e+(d+(b+a/10)/10)/10)/10)%10+(e+(v+c)/10)%10 := by
    rw [←h] <;> rfl
  have hin : (v+c)/10≤1 := by omega
  have high : (e+(v+c)/10)%10≤4 := by
    rcases he with rfl | rfl <;> omega
  have low : (v+(e+(d+(b+a/10)/10)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  omega

private theorem phase42_thirteen_forces_nine
    (a b d e v c : Nat) (dst : List Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18)
    (he : e=3 ∨ e=12) (hv : v≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e,v] dst c=true)
    (ht : dst.getD 5 0=13) : e=3 ∧ v=9 ∧ c=1 := by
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
  · have hlo5 : (3+(d+(b+a/10)/10)/10)/10=0 := by omega
    rw [hlo5] at coord
    have hbit : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
    rcases hbit with hn | hn <;> simp only [hn] at coord <;> omega
  · have hlo5 : (12+(d+(b+a/10)/10)/10)/10=1 := by omega
    rw [hlo5] at coord
    have high : (12+(v+c)/10)%10≤3 := by omega
    have low : (v+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

private theorem phase43_six_one_prefix (dst : List Nat)
    (he : partialEdgeB 43 [11,12,10,5,6] dst 1=true) :
    dst=[3,6,1,11,13] := by
  have h := stationary_output 43 [11,12,10,5,6] dst 1 (by decide) he
  change [3,6,1,11,13]=dst at h
  exact h.symm

private theorem phase43_sixth_output (v c : Nat) (dst : List Nat)
    (he : partialEdgeB 43 [11,12,10,5,6,v] dst c=true) :
    dst.getD 5 0=v%10+(v+c)%10 := by
  have h := stationary_output 43 [11,12,10,5,6,v] dst c (by decide) he
  rw [←h] <;> rfl

private theorem phase44_thirteen_prefix (dst : List Nat) (c : Nat)
    (hc : c≤1) (he : partialEdgeB 44 [3,6,1,11,13] dst c=true) :
    dst=[9,7,3,6] := by
  have h := moving_output 44 [3,6,1,11,13] dst c (by decide) he
  have hbit : c=0 ∨ c=1 := by omega
  rcases hbit with rfl | rfl
  all_goals
    change [9,7,3,6]=dst at h
    exact h.symm

private theorem phase44_sixth_output (u c : Nat) (dst : List Nat)
    (he : partialEdgeB 44 [3,6,1,11,13,u] dst c=true) :
    dst.getD 4 0=(u+1)%10+(13+(u+c)/10)%10 := by
  have h := moving_output 44 [3,6,1,11,13,u] dst c (by decide) he
  rw [←h] <;> rfl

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

private theorem coupled_sixth_thirteen
    (s q u k d v r : Nat)
    (hs : s≤13) (hq : q≤1) (hd : d≤1) (hr : r≤1)
    (hsource : (s+q)/10=1)
    (h43 : u=s%10+(s+q)%10)
    (h44carry : k=(u+d)/10)
    (h44 : v=(u+1)%10+(13+k)%10)
    (h45carry : (v+r)/10=1)
    (hnext : v%10+(v+r)%10=2 ∨ v%10+(v+r)%10=11) :
    s=13 ∧ q=1 ∧ u=7 ∧ k=0 ∧ v=11 ∧ r=0 := by
  have hs9 : 9≤s := by omega
  have hucases : u=9 ∨ u≤7 := by
    by_cases h : s=9
    · have hq1 : q=1 := by omega
      rw [h,hq1] at h43
      left
      simpa using h43
    · have hs10 : 10≤s := by omega
      right
      omega
  have hu : u≤9 := by omega
  have hk : k≤1 := by omega
  have hk0 : k=0 := by
    by_contra hn
    have hk1 : k=1 := by omega
    have hu9 : u=9 := by omega
    rw [hk1,hu9] at h44
    omega
  rw [hk0] at h44
  have hu7 : u≤7 := by
    rcases hucases with h | h
    · rw [h] at h44
      omega
    · exact h
  have hv : 9≤v ∧ v≤11 := by omega
  have hv_cases : v=9 ∨ v=10 ∨ v=11 := by omega
  have final : v=11 ∧ r=0 := by
    rcases hv_cases with h | h | h
    · rw [h] at h45carry hnext
      omega
    · rw [h] at h45carry hnext
      omega
    · rw [h] at h45carry hnext
      exact ⟨h,by omega⟩
  have hu_eq : u=7 := by omega
  have initial : s=13 ∧ q=1 := by
    by_cases h : s<10
    · omega
    · omega
  exact ⟨initial.1,initial.2,hu_eq,hk0,final.1,final.2⟩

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

/-- With original43 prefix [11,12,10,5,6] and actual H43(5)=1,
the actual46 fourth4/13 and fifth2/11 are incompatible with the same42 edge. -/
theorem caps_phase43_ten_five_six_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (hw6 : 6≤width) (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,12,10,5,6])
    (h43one : highCarry (b+43) (rows.getD (b+43) []) 5=1)
    (h46fourth : (rows.getD (b+46) []).getD 3 0=4 ∨
      (rows.getD (b+46) []).getD 3 0=13)
    (h46fifth : (rows.getD (b+46) []).getD 4 0=2 ∨
      (rows.getD (b+46) []).getD 4 0=11) : False := by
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
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤46) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  change (Q 43).take 5=[11,12,10,5,6] at h43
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
  have small := phase42_six_fifth a z d e (c 42 5) ha hz hd he g42.2 edge42five
  have p42six : (Q 42).take 6=[4,a,z,d,e,r] := by
    rw [take_succ_getD (Q 42) 5 (by have := hlen 42 (by decide); omega),p42five] <;> rfl
  have edge42six := caps_window_partial_edge width rows hc b hb
    42 (by decide) 6 (by decide) hw6
  change partialEdgeB 42 ((Q 42).take 6) ((Q 43).take 6) (c 42 6)=true
    at edge42six
  rw [p42six] at edge42six
  have g42six := partial_bounds 42 _ _ _ edge42six
  have hr : r≤18 := g42six.1 _ (by simp)
  have hs : s≤13 := by
    have h := phase42_three_twelve_sixth_bound a z d e r (c 42 6)
      ((Q 43).take 6) small hr g42six.2 edge42six
    simpa only [getD_take_lt (Q 43) 6 5 (by decide)] using h
  have edge43five := caps_window_partial_edge width rows hc b hb
    43 (by decide) 5 (by decide) hw5
  change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43 5)=true
    at edge43five
  rw [h43,h43one] at edge43five
  have p44five : (Q 44).take 5=[3,6,1,11,13] :=
    phase43_six_one_prefix _ edge43five
  have p43six : (Q 43).take 6=[11,12,10,5,6,s] := by
    rw [take_succ_getD (Q 43) 5 (by have := hlen 43 (by decide); omega),h43] <;> rfl
  have edge43six := caps_window_partial_edge width rows hc b hb
    43 (by decide) 6 (by decide) hw6
  change partialEdgeB 43 ((Q 43).take 6) ((Q 44).take 6) (c 43 6)=true
    at edge43six
  rw [p43six] at edge43six
  have g43six := partial_bounds 43 _ _ _ edge43six
  have output43 : u=s%10+(s+c 43 6)%10 := by
    have h := phase43_sixth_output s (c 43 6) ((Q 44).take 6) edge43six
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
    phase44_thirteen_prefix _ (c 44 5) g44five.2 edge44five
  have p44six : (Q 44).take 6=[3,6,1,11,13,u] := by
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
  have output44 : v=(u+1)%10+(13+c 44 5)%10 := by
    have h := phase44_sixth_output u (c 44 6) ((Q 45).take 5) edge44six
    rw [getD_take_lt (Q 45) 5 4 (by decide)] at h
    change v=(u+1)%10+(13+(u+c 44 6)/10)%10 at h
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
  obtain ⟨hs13,hq1,hu7,hk0,hv11,hr0⟩ :=
    coupled_sixth_thirteen s (c 43 6) u (c 44 5) (c 44 6) v (c 45 5)
      hs g43six.2 g44six.2 g45.2 step43.symm output43 step44 output44 inlet45 nextVals
  have target13 : ((Q 43).take 6).getD 5 0=13 := by
    simpa only [getD_take_lt (Q 43) 6 5 (by decide)] using hs13
  obtain ⟨he3,hr9,hc421⟩ := phase42_thirteen_forces_nine
    a z d e r (c 42 6) ((Q 43).take 6)
    ha hz hd small hr g42six.2 edge42six target13
  have ports : clock (b+42)=1 ∧ advance (b+42)=0 ∧
      leftLow (b+42) (cut (b+42))=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low : lowCarry (b+42) (Q 42) 6=0 := by
    unfold lowCarry
    rw [p42six,ports.2.2,he3,hr9]
    change (9+(3+(d+(z+a/10)/10)/10)/10)/10=0
    have hlo2 : a/10≤1 := by omega
    have hlo3 : (z+a/10)/10≤1 := by omega
    have hlo4 : (d+(z+a/10)/10)/10≤1 := by omega
    have hlo5 : (3+(d+(z+a/10)/10)/10)/10=0 := by omega
    rw [hlo5]
  have full := caps_edge_at width rows hc (b+42) (by omega)
  have hindex : (b+42+1)%240=b+43 := by omega
  rw [hindex] at full
  change edgeB width (b+42) (Q 42) (Q 43)=true at full
  exact StationaryNineTail.stationary_nine_tail_dual_impossible
    width (b+42) (b+43) (Q 42) (Q 43) 6 full ports.1 ports.2.1
    (by decide) hw6 hr9 low hc421 hq1

/-- The A3 fifth-profile alternative under B14 is impossible. Its actual45
fourth6 is already forced by the same43/44 edges, so no extra premise is needed. -/
theorem caps_phase48_b_fourteen_ten_five_six_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14])
    (h43 : (rows.getD (b+43) []).take 5=[11,12,10,5,6])
    (h43one : highCarry (b+43) (rows.getD (b+43) []) 5=1) : False := by
  obtain ⟨hw6,h47,h47carry,h46second,h46third,h46fourth,h46fifth,h47sixth⟩ :=
    Terminal48B14Back.caps_phase48_b_fourteen_history width rows hc b hb h48
  exact caps_phase43_ten_five_six_one_excluded width rows hc hw6 b hb
    h43 h43one h46fourth h46fifth

#print axioms caps_phase43_ten_five_six_one_excluded
#print axioms caps_phase48_b_fourteen_ten_five_six_one_excluded
end W20ScalarT240.Terminal43SixCut
