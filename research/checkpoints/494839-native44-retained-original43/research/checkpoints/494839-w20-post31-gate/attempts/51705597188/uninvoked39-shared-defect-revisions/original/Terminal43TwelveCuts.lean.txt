import P196.W20ScalarT240.Terminal48B14Back
import P196.W20ScalarT240.Terminal48B14HeadProfile
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail

/-! Actual fifth and sixth constraints eliminate the E/F profiles.
Structural helpers are attributed copies from Terminal43FourCut/Head9Third43Cut.
SOURCE ONLY: compilation, official replay and axiom audit remain pending.
Separate from the fixed31 cohort. -/
namespace W20ScalarT240.Terminal43TwelveCuts
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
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


private theorem phase45_twelve_fifth (v r : Nat) (dst : List Nat)
    (he : partialEdgeB 45 [9,7,7,12,v] dst r=true) :
    dst.getD 4 0=(v+1)%10+(v+r)%10 := by
  have h := stationary_output 45 [9,7,7,12,v] dst r (by decide) he
  rw [←h] <;> rfl

private theorem twelve_fifth_choices (v r y : Nat)
    (hv : v≤18) (hr : r≤1) (hcarry : (v+r)/10=0)
    (hout : y=(v+1)%10+(v+r)%10) (hy : y=2 ∨ y=11) :
    (v=0 ∧ r=1) ∨ (v=5 ∧ r=0) := by
  rcases hy with rfl | rfl <;> omega

private theorem phase43_f_prefix (dst : List Nat)
    (he : partialEdgeB 43 [11,12,14,12,12] dst 1=true) :
    dst=[3,6,10,6,6] := by
  have h := stationary_output 43 [11,12,14,12,12] dst 1 (by decide) he
  change [3,6,10,6,6]=dst at h
  exact h.symm

private theorem phase44_f_fifth_lower (u d : Nat) (dst : List Nat)
    (hu : u≤18) (hd : d≤1)
    (he : partialEdgeB 44 [3,6,10,6,6,u] dst d=true) :
    6≤dst.getD 4 0 := by
  have h := moving_output 44 [3,6,10,6,6,u] dst d (by decide) he
  have eq : dst.getD 4 0=u%10+(6+(u+d)/10)%10 := by
    rw [←h] <;> rfl
  have hk : (u+d)/10≤1 := by omega
  omega

private theorem coordinates42 (a b d e c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,b,d,e] dst c=true) :
    dst.getD 1 0=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 ∧
    dst.getD 4 0=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 := by
  have h := stationary_output 42 [4,a,b,d,e] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase42_e_fifth_family (a b d e c : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (he : e≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e] [11,12,10,7,7] c=true) :
    e=2 ∨ e=11 := by
  have h4 : (e+c)/10≤1 := by omega
  have h3 : (d+(e+c)/10)/10≤1 := by omega
  have h2 : (b+(d+(e+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(b+(d+(e+c)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates42 a b d e c [11,12,10,7,7] hedge
  change 12=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 at e1
  change 10=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 at e2
  change 7=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 at e3
  change 7=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 at e4
  have ha' : a=8 ∨ a=17 := by omega
  have hb' : b=2 ∨ b=11 := by
    have hbit : (b+(d+(e+c)/10)/10)/10=0 ∨
        (b+(d+(e+c)/10)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;>
      rcases hbit with hbit | hbit <;> simp [hbit] at e2 <;> omega
  have hd' : d=5 ∨ d=14 := by
    have hbit : (d+(e+c)/10)/10=0 ∨ (d+(e+c)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases hbit with hbit | hbit <;> simp [hbit] at e3 <;> omega
  have hlo2 : a/10≤1 := by omega
  have hlo3 : (b+a/10)/10≤1 := by omega
  have hbit : (e+c)/10=0 ∨ (e+c)/10=1 := by omega
  rcases hd' with rfl | rfl
  · have hlo4 : (5+(b+a/10)/10)/10=0 := by omega
    rw [hlo4] at e4
    rcases hbit with hbit | hbit <;> simp only [hbit] at e4 <;> omega
  · have hlo4 : (14+(b+a/10)/10)/10=1 := by omega
    rw [hlo4] at e4
    rcases hbit with hbit | hbit <;> simp only [hbit] at e4 <;> omega

private theorem phase42_e_sixth_upper (a b d e u r : Nat) (dst : List Nat)
    (he : e=2 ∨ e=11) (hu : u≤18) (hr : r≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e,u] dst r=true) :
    dst.getD 5 0≤12 := by
  have hout := stationary_output 42 [4,a,b,d,e,u] dst r (by decide) hedge
  have hs := congrArg (fun P : List Nat => P.getD 5 0) hout
  change (u+(e+(d+(b+a/10)/10)/10)/10)%10+(e+(u+r)/10)%10=
    dst.getD 5 0 at hs
  have hbit : (u+r)/10≤1 := by omega
  have hlo : (u+(e+(d+(b+a/10)/10)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  rcases he with rfl | rfl <;> omega

private theorem phase43_e_prefix (dst : List Nat)
    (he : partialEdgeB 43 [11,12,10,7,7] dst 1=true) :
    dst=[3,6,1,15,15] := by
  have h := stationary_output 43 [11,12,10,7,7] dst 1 (by decide) he
  change [3,6,1,15,15]=dst at h
  exact h.symm

private theorem phase43_e_sixth (s q : Nat) (dst : List Nat)
    (he : partialEdgeB 43 [11,12,10,7,7,s] dst q=true) :
    dst.getD 5 0=s%10+(s+q)%10 := by
  have h := stationary_output 43 [11,12,10,7,7,s] dst q (by decide) he
  rw [←h] <;> rfl

private theorem phase44_e_fifth (u d k : Nat) (dst : List Nat)
    (hstep : k=(u+d)/10)
    (he : partialEdgeB 44 [3,6,1,15,15,u] dst d=true) :
    dst.getD 4 0=(u+1)%10+(15+k)%10 := by
  have h := moving_output 44 [3,6,1,15,15,u] dst d (by decide) he
  rw [←h]
  change (u+1)%10+(15+(u+d)/10)%10=(u+1)%10+(15+k)%10
  rw [←hstep]

private theorem e_sixth_nines (s q u d k v r : Nat)
    (hs : s≤12) (hq : q≤1) (hd : d≤1) (hk : k≤1)
    (hc43 : (s+q)/10=1)
    (h43 : u=s%10+(s+q)%10)
    (hc44 : k=(u+d)/10)
    (h44 : v=(u+1)%10+(15+k)%10)
    (hchoice : (v=0 ∧ r=1) ∨ (v=5 ∧ r=0)) :
    s=9 ∧ q=1 ∧ u=9 ∧ d=0 ∧ k=0 ∧ v=5 ∧ r=0 := by
  have hs' : s=9 ∨ s=10 ∨ s=11 ∨ s=12 := by omega
  have hq' : q=0 ∨ q=1 := by omega
  have hk' : k=0 ∨ k=1 := by omega
  rcases hs' with rfl | rfl | rfl | rfl <;>
    rcases hq' with rfl | rfl <;> rcases hk' with rfl | rfl <;>
    rcases hchoice with hchoice | hchoice <;> omega

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  have hh := hc
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

/-- The actual B14 history fixes the remaining45 fifth/inlet possibilities
when the original45 fourth is12. -/
theorem caps_phase48_b_fourteen_c45_tail
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14])
    (h45twelve : (rows.getD (b+45) []).getD 3 0=12) :
    let Q := rows.getD (b+45) []
    Q.take 4=[9,7,7,12] ∧ highCarry (b+45) Q 4=0 ∧
      ((Q.getD 4 0=0 ∧ highCarry (b+45) Q 5=1) ∨
       (Q.getD 4 0=5 ∧ highCarry (b+45) Q 5=0)) := by
  let Q := rows.getD (b+45) []
  let Z := rows.getD (b+46) []
  let v := Q.getD 4 0
  let r := highCarry (b+45) Q 5
  change Q.getD 3 0=12 at h45twelve
  have profile := Terminal48B14HeadProfile.caps_phase48_b_fourteen_head_nine_profile
    width rows hc b hb h48
  have shape : Q.take 4=[9,7,7,12] ∧ highCarry (b+45) Q 4=0 := by
    rcases profile with h | h | h
    · have hh := congrArg (fun P : List Nat => P.getD 3 0) h.1
      have bad : Q.getD 3 0=2 := by
        simpa only [getD_take_lt Q 4 3 (by decide)] using hh
      omega
    · have hh := congrArg (fun P : List Nat => P.getD 3 0) h.1
      have bad : Q.getD 3 0=6 := by
        simpa only [getD_take_lt Q 4 3 (by decide)] using hh
      omega
    · exact h
  obtain ⟨hw6,h47,h47carry,h46second,h46third,h46fourth,h46fifth,h47sixth⟩ :=
    Terminal48B14Back.caps_phase48_b_fourteen_history width rows hc b hb h48
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+45) (by omega)).source_length
  have p5 : Q.take 5=[9,7,7,12,v] := by
    rw [take_succ_getD Q 4 (by omega),shape.1] <;> rfl
  have edge := caps_window_partial_edge width rows hc b hb
    45 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 45 (Q.take 5) (Z.take 5) r=true at edge
  rw [p5] at edge
  have bounds := partial_bounds 45 _ _ _ edge
  have hv : v≤18 := bounds.1 _ (by simp)
  have output : Z.getD 4 0=(v+1)%10+(v+r)%10 := by
    have h := phase45_twelve_fifth v r (Z.take 5) edge
    simpa only [getD_take_lt Z 5 4 (by decide)] using h
  have step := high_carry_step (b+45) Q 4 (by omega)
  rw [shape.2] at step
  change 0=(v+r)/10 at step
  exact ⟨shape.1,shape.2,twelve_fifth_choices v r (Z.getD 4 0)
    hv bounds.2 step.symm output h46fifth⟩

/-- The F fifth-profile alternative contradicts the same actual45 fifth. -/
theorem caps_phase48_b_fourteen_f_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14])
    (h43 : (rows.getD (b+43) []).take 5=[11,12,14,12,12])
    (h43one : highCarry (b+43) (rows.getD (b+43) []) 5=1)
    (h45twelve : (rows.getD (b+45) []).getD 3 0=12) : False := by
  let Q := rows.getD (b+43) []
  let R := rows.getD (b+44) []
  let S := rows.getD (b+45) []
  let u := R.getD 5 0
  let d := highCarry (b+44) R 6
  obtain ⟨hw6,h47,h47carry,h46second,h46third,h46fourth,h46fifth,h47sixth⟩ :=
    Terminal48B14Back.caps_phase48_b_fourteen_history width rows hc b hb h48
  have tail := caps_phase48_b_fourteen_c45_tail width rows hc b hb h48 h45twelve
  have hlenR : R.length=width :=
    (caps_head_data width rows hc (b+44) (by omega)).source_length
  have e43 := caps_window_partial_edge width rows hc b hb
    43 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 43 (Q.take 5) (R.take 5)
    (highCarry (b+43) Q 5)=true at e43
  rw [h43,h43one] at e43
  have p44five : R.take 5=[3,6,10,6,6] := phase43_f_prefix _ e43
  have p44six : R.take 6=[3,6,10,6,6,u] := by
    rw [take_succ_getD R 5 (by omega),p44five] <;> rfl
  have e44 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 6 (by decide) hw6
  change partialEdgeB 44 (R.take 6) (S.take 5) d=true at e44
  rw [p44six] at e44
  have bounds := partial_bounds 44 _ _ _ e44
  have hlow := phase44_f_fifth_lower u d (S.take 5)
    (bounds.1 _ (by simp)) bounds.2 e44
  have lower : 6≤S.getD 4 0 := by
    simpa only [getD_take_lt S 5 4 (by decide)] using hlow
  have choice := tail.2.2
  change (S.getD 4 0=0 ∧ highCarry (b+45) S 5=1) ∨
    (S.getD 4 0=5 ∧ highCarry (b+45) S 5=0) at choice
  omega

/-- E forces a forbidden moving nine tail on the SAME actual44-to45 edge. -/
theorem caps_phase48_b_fourteen_e_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14])
    (h43 : (rows.getD (b+43) []).take 5=[11,12,10,7,7])
    (h43one : highCarry (b+43) (rows.getD (b+43) []) 5=1)
    (h45twelve : (rows.getD (b+45) []).getD 3 0=12) : False := by
  obtain ⟨hw6,h47,h47carry,h46second,h46third,h46fourth,h46fifth,h47sixth⟩ :=
    Terminal48B14Back.caps_phase48_b_fourteen_history width rows hc b hb h48
  have tail := caps_phase48_b_fourteen_c45_tail width rows hc b hb h48 h45twelve
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  let a := (Q 42).getD 1 0
  let v := (Q 42).getD 2 0
  let d := (Q 42).getD 3 0
  let e := (Q 42).getD 4 0
  let r := (Q 42).getD 5 0
  let s := (Q 43).getD 5 0
  let w := (Q 44).getD 5 0
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤46) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  change (Q 43).take 5=[11,12,10,7,7] at h43
  change c 43 5=1 at h43one
  have head := caps_head_bulk_except45 width rows hc (b+42) (by omega) (by omega)
  have hp : (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head
  rw [hp] at head
  change (Q 42).getD 0 0=4 at head
  have p42five : (Q 42).take 5=[4,a,v,d,e] := by
    have p := five_prefix (Q 42) (by have := hlen 42 (by decide); omega)
    change (Q 42).take 5=[(Q 42).getD 0 0,a,v,d,e] at p
    rw [head] at p
    exact p
  have edge42five := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) hw5
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42 5)=true
    at edge42five
  rw [p42five,h43] at edge42five
  have g42 := partial_bounds 42 _ _ _ edge42five
  have small := phase42_e_fifth_family a v d e (c 42 5)
    (g42.1 _ (by simp)) (g42.1 _ (by simp))
    (g42.1 _ (by simp)) (g42.1 _ (by simp)) g42.2 edge42five
  have p42six : (Q 42).take 6=[4,a,v,d,e,r] := by
    rw [take_succ_getD (Q 42) 5 (by have := hlen 42 (by decide); omega),p42five] <;> rfl
  have edge42six := caps_window_partial_edge width rows hc b hb
    42 (by decide) 6 (by decide) hw6
  change partialEdgeB 42 ((Q 42).take 6) ((Q 43).take 6) (c 42 6)=true
    at edge42six
  rw [p42six] at edge42six
  have g42six := partial_bounds 42 _ _ _ edge42six
  have hs : s≤12 := by
    have h := phase42_e_sixth_upper a v d e r (c 42 6)
      ((Q 43).take 6) small (g42six.1 _ (by simp)) g42six.2 edge42six
    simpa only [getD_take_lt (Q 43) 6 5 (by decide)] using h
  have edge43five := caps_window_partial_edge width rows hc b hb
    43 (by decide) 5 (by decide) hw5
  change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43 5)=true
    at edge43five
  rw [h43,h43one] at edge43five
  have p44five : (Q 44).take 5=[3,6,1,15,15] :=
    phase43_e_prefix _ edge43five
  have p43six : (Q 43).take 6=[11,12,10,7,7,s] := by
    rw [take_succ_getD (Q 43) 5 (by have := hlen 43 (by decide); omega),h43] <;> rfl
  have edge43six := caps_window_partial_edge width rows hc b hb
    43 (by decide) 6 (by decide) hw6
  change partialEdgeB 43 ((Q 43).take 6) ((Q 44).take 6) (c 43 6)=true
    at edge43six
  rw [p43six] at edge43six
  have g43six := partial_bounds 43 _ _ _ edge43six
  have output43 : w=s%10+(s+c 43 6)%10 := by
    have h := phase43_e_sixth s (c 43 6) ((Q 44).take 6) edge43six
    simpa only [getD_take_lt (Q 44) 6 5 (by decide)] using h
  have step43 := high_carry_step (b+43) (Q 43) 5
    (by have := hlen 43 (by decide); omega)
  change c 43 5=(s+c 43 6)/10 at step43
  rw [h43one] at step43
  let z := (Q 45).getD 4 0
  have p44six : (Q 44).take 6=[3,6,1,15,15,w] := by
    rw [take_succ_getD (Q 44) 5 (by have := hlen 44 (by decide); omega),p44five] <;> rfl
  have edge44six := caps_window_partial_edge width rows hc b hb
    44 (by decide) 6 (by decide) hw6
  change partialEdgeB 44 ((Q 44).take 6) ((Q 45).take 5) (c 44 6)=true
    at edge44six
  rw [p44six] at edge44six
  have g44six := partial_bounds 44 _ _ _ edge44six
  have hw : w≤18 := g44six.1 _ (by simp)
  have step44 := high_carry_step (b+44) (Q 44) 5
    (by have := hlen 44 (by decide); omega)
  change c 44 5=(w+c 44 6)/10 at step44
  have hk : c 44 5≤1 := by have := g44six.2; omega
  have output44 : z=(w+1)%10+(15+c 44 5)%10 := by
    have h := phase44_e_fifth w (c 44 6) (c 44 5) ((Q 45).take 5)
      step44 edge44six
    simpa only [getD_take_lt (Q 45) 5 4 (by decide)] using h
  have choice := tail.2.2
  change (z=0 ∧ c 45 5=1) ∨ (z=5 ∧ c 45 5=0) at choice
  obtain ⟨hs9,hq1,hw9,hd0,hk0,hz5,hr0⟩ :=
    e_sixth_nines s (c 43 6) w (c 44 6) (c 44 5) z (c 45 5)
      hs g43six.2 g44six.2 hk step43.symm output43 step44 output44 choice
  have p44nine : (Q 44).take 6=[3,6,1,15,15,9] := by
    simpa only [hw9] using p44six
  have ports : clock (b+44)=1 ∧ advance (b+44)=1 ∧
      leftLow (b+44) (cut (b+44))=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low : lowCarry (b+44) (Q 44) 6=1 := by
    unfold lowCarry
    rw [p44nine,ports.2.2] <;> rfl
  have full := caps_edge_at width rows hc (b+44) (by omega)
  have index : (b+44+1)%240=b+45 := by omega
  rw [index] at full
  change edgeB width (b+44) (Q 44) (Q 45)=true at full
  exact MovingNineTail.moving_nine_tail_impossible
    width (b+44) (b+45) (Q 44) (Q 45) 6 full ports.1 ports.2.1
    (by decide) hw6 hw9 low hd0 hr0

#print axioms caps_phase48_b_fourteen_c45_tail
#print axioms caps_phase48_b_fourteen_f_excluded
#print axioms caps_phase48_b_fourteen_e_excluded
end W20ScalarT240.Terminal43TwelveCuts
